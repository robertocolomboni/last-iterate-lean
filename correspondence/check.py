"""Check the current manuscript ledger, its public proof targets and every kernel path."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / "paper/main.tex"
SOURCE_HASH = "40aa16410b4606da3a3722bdce30fa9551db095ccc380c8357b419b36a28d598"
ROLES = {"boxed", "premise", "unboxed", "proof-ingredient", "clause", "example", "construction",
         "alternative", "conditional", "external-comparison", "external-input", "open", "background"}
RELATIONS = {"premise", "ingredient", "external", "construction", "assembly", "method", "specialization"}
INACTIVE = {"background", "open"}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def json_file(p):
    return json.loads(p.read_bytes())


def read_rows(name):
    return [json.loads(line) for line in (HERE / name).read_text(encoding="utf-8").splitlines() if line]


def ranges_overlap(a, b):
    return a[0] <= b[0] <= b[1] <= a[1]


def verify(source_only=False):
    raw = SOURCE.read_bytes()
    need(sha256(raw).hexdigest() == SOURCE_HASH, "the manuscript source changed; re-review the anchors")
    lines = raw.splitlines(keepends=True)

    def span(r, detail):
        need(isinstance(r, list) and len(r) == 3, f"malformed source span: {detail}")
        a, b, digest = r
        need(type(a) == type(b) == int and 1 <= a <= b <= len(lines), f"invalid source interval: {detail}")
        fragment = b"".join(lines[a-1:b])
        need(fragment.strip() and sha256(fragment).hexdigest() == digest, f"source interval mismatch: {detail}")
        return fragment.decode("utf-8-sig")

    claims, uses = read_rows("claims.jsonl"), read_rows("uses.jsonl")
    ids = {n["id"]: n for n in claims}
    need(len(claims) == len(ids) == 410 and len(uses) == 649, "unexpected coverage or duplicate claim")
    box_index = json_file(ROOT / "paper/statements.json")["statements"]
    boxes = {n["label"]: n for n in box_index}
    need(len(boxes) == len(box_index) == 45, "invalid inventory of boxed statements")
    need(set(boxes) == {k for k,n in ids.items() if n["role"] == "boxed"}, "statement inventory differs")
    targets = {}
    deps = {k: set() for k in ids}

    for k,n in ids.items():
        role = n["role"]
        need(role in ROLES and bool(n["claim"]), f"missing claim/role: {k}")
        block = span(n["statement"], k + " statement")
        span(n["argument"], k + " argument")
        for s in n.get("restatements", []):
            span(s,k + " restatement")
        for s in n.get("also_stated_at", []):
            span(s["at"], k + " additional appearance")
            need(bool(s["scope"]), f"missing scope of additional appearance for {k}")
        if k in boxes:
            b = boxes[k]
            need(n["statement"][:2] == [b["tex_start_line"], b["tex_end_line"]],
                 f"boxed source interval differs from the independent inventory: {k}")
            need(re.search(r"\\label(?:\[[^\]]+\])?\{" + re.escape(k) + r"\}", block), f"missing TeX label: {k}")
        targets[k] = set()
        evidence = n["targets"]
        need(bool(evidence) == (role not in INACTIVE), f"evidence/classification differs for {k}")
        if role in INACTIVE:
            need("review" not in n, f"background/open tagged as a proved assertion: {k}")
            continue
        review = n["review"]
        need(review["relation"] in {"equivalent","stronger-with-specialization"} and review["interpretation"],
             f"invalid correspondence review: {k}")
        note = review["note"]
        need(re.fullmatch(r"[a-z0-9-]+\.txt",note) and (HERE/"notes"/note).is_file(), f"missing local proof note: {k}")
        for ev in evidence:
            need((ev["scope"] == "boxed-result") == (role == "boxed") and
                 (ev["scope"] == "premise-contract") == (role == "premise") and
                 ev["scope"] in {"boxed-result","premise-contract","clause-evidence"}, f"invalid target scope: {k}")
            mod = ev["module"]
            need(re.fullmatch(r"LastIterate/(?:[A-Za-z][A-Za-z0-9]*/)*[A-Za-z][A-Za-z0-9]*\.lean",mod)
                 and (ROOT/mod).is_file(), f"missing/non-public module: {k} {mod}")
            need(ev["declarations"] and ev["meaning"], f"missing declarations/scope: {k}")
            for name in ev["declarations"]:
                need(name.startswith("LastIterate.") and name not in targets[k], f"bad/duplicate target: {k} {name}")
                targets[k].add(name)
    need(sum(len(n.get("restatements", [])) for n in claims) == 4, "restatement coverage changed")
    rows = None if source_only else {r["name"]: r for r in json_file(ROOT / "verification/kernel-graph.json")["declarations"]}
    if rows is not None:
        for k,n in ids.items():
            for ev in n["targets"]:
                for decl in ev["declarations"]:
                    r = rows.get(decl)
                    kinds = {"definition","inductive"} if ev["scope"] == "premise-contract" else {"theorem"}
                    need(r and r["kind"] in kinds and r["module"].replace(".","/")+".lean" == ev["module"],
                         f"compiled declaration or kind mismatch: {k}: {decl}")
    keys = set()
    for e in uses:
        a,b,t = e["supplier"],e["consumer"],e["relation"]
        need(a in ids and b in ids and a != b and t in RELATIONS, f"invalid endpoints/role: {a} -> {b}")
        need(t == "external" if ids[a]["role"] == "external-input" else t != "external", f"literature status: {a} -> {b}")
        need(ids[a]["role"] not in INACTIVE and ids[b]["role"] not in INACTIVE, f"background/open proof edge: {a} -> {b}")
        span(e["at"], f"{a} -> {b}")
        need(any(ranges_overlap(ids[b][loc],e["at"]) for loc in ("statement","argument")),
             f"use outside the consumer's claim or argument: {a} -> {b}")
        key = (a,b,t,tuple(e["at"][:2]))
        need(key not in keys and e["clause"] and e["use"], f"duplicate/empty use: {key}")
        keys.add(key)
        path = e["path"]
        need(len(path) >= 2 and path[0] in targets[a] and path[-1] in targets[b], f"wrong owned path endpoints: {a} -> {b}")
        kind = e["kind"]
        need(kind == "body" or (kind == "premise" and t == "premise" and ids[a]["role"] == "premise"), f"wrong proof kind: {key}")
        if rows is not None:
            for u,v in zip(path,path[1:]):
                need(u in rows and v in rows, f"unknown kernel vertex: {u} -> {v}")
                r = rows[v]
                need(u in r["body_prerequisites"] or (kind == "premise" and u in r["type_prerequisites"]),
                     f"missing compiled {kind} reference: {u} -> {v}")
        deps[b].add(a)
    need(len(list(TopologicalSorter(deps).static_order())) == len(claims), "cycle in paper proof graph")
    need(all(deps[k] for k in boxes), "boxed proof without an identified ingredient")
    types = Counter(e["kind"] for e in uses)
    need(types == {"body": 647, "premise": 2}, "kernel path classification changed")
    return claims,uses,boxes,{"scope": "source only; kernel not checked" if source_only else "source and exported kernel graph",
                            "claims": len(claims), "boxed": len(boxes), "uses": len(uses), "paths": dict(types)}


def slug(k):
    return k.replace(":","-")


def render(claims, uses, boxes):
    by_id = {n["id"]:n for n in claims}
    source = lambda x: f"[L{x[0]}–{x[1]}](../paper/main.tex#L{x[0]})"
    by_consumer = {k: [] for k in by_id}
    for e in uses:
        by_consumer[e["consumer"]].append(e)
    out = ["# Claim and dependency index", "", "Arrows are read from prerequisite to consumer. Each entry gives the current manuscript location, its Lean targets, and the use made of each prerequisite. The exact per-hop kernel paths are in [uses.jsonl](uses.jsonl).", "",
           "| Boxed result | PDF | Statement | Proof |", "|---|---:|---|---|"]
    for n in claims:
        if n["id"] in boxes:
            x=boxes[n["id"]]
            out.append(f"| [{x['printed_kind']} {x['number']}: {n['claim']}](#{slug(n['id'])}) | [p. {x['pdf_page']}](../paper/main.pdf#page={x['pdf_page']}) | {source(n['statement'])} | {source(n['argument'])} |")
    for n in claims:
        k=n["id"]; out += ["",f'<a id="{slug(k)}"></a>',f"### `{k}` · {n['role']}","",""+n["claim"],"",
                             f"Statement: {source(n['statement'])}. Argument or source context: {source(n['argument'])}."]
        if n.get("restatements"):
            out.append("Restated at "+", ".join(source(i) for i in n["restatements"])+".")
        for a in n.get("also_stated_at",[]): out.append(f"Also at {source(a['at'])}: {a['scope']}")
        for m in n["targets"]:
            names=', '.join(f"[`{a}`](../{m['module']})" for a in m["declarations"])
            out+=["",f"{names}. {m['meaning']}"]
        if "review" in n:
            r=n["review"]; out+=["",f"[Proof note](notes/{r['note']}). {r['interpretation']}"]
        if by_consumer[k]:
            out+=["","Proof inputs:",""]
            for e in by_consumer[k]:
                out.append(f"- [`{e['supplier']}`](#{slug(e['supplier'])}) — {e['clause']} ({e['relation']}, {source(e['at'])}): {e['use']}")
    return ("\n".join(out)+"\n").encode("utf-8")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-only",action="store_true",help="check source agreement only; do not certify kernel references")
    ap.add_argument("--render",action="store_true",help="rewrite the human-readable INDEX.md from the checked ledger")
    args = ap.parse_args()
    try:
        ns,es,bs,report = verify(args.source_only)
        index = render(ns,es,bs)
        if args.render: (HERE/"INDEX.md").write_bytes(index)
        else: need(index == (HERE/"INDEX.md").read_bytes(), "the readable claim index is stale")
        print(json.dumps(report,sort_keys=True))
    except (OSError, ValueError, KeyError, IndexError, TypeError) as exc:
        sys.exit(f"correspondence check failed: {exc}")


if __name__ == "__main__":
    main()
