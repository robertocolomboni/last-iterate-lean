"""Rebuild and audit the proofs from a checkout. Requires Python 3.10+, Git and Lake."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = "4.36.0"
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    hashes = {}
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sha, rel = row.split("  ", 1)
        p = ROOT / rel
        require(p.resolve().is_relative_to(ROOT) and rel not in hashes, f"Invalid manifest path: {rel}")
        require(p.is_file() and digest(p) == sha, f"File missing or changed: {rel}")
        hashes[rel] = sha
    modules = {p.relative_to(ROOT).as_posix() for p in (ROOT / "LastIterate").rglob("*.lean")}
    require(modules == {p for p in hashes if p.startswith("LastIterate/") and p.endswith(".lean")},
            "Unlisted or missing Lean source")
    return modules


def loadgraph(data):
    require(data["lean"] == LEAN, f"Wrong Lean version: {data['lean']}")
    rows = data["declarations"]
    graph = {r["name"]: r for r in rows}
    require(len(graph) == len(rows) and graph, "Empty graph or duplicate declaration")
    for k, r in graph.items():
        require(set(r["axioms"]) <= ALLOWED, f"Unapproved axiom in {k}")
        require(set(r["body_prerequisites"] + r["type_prerequisites"]) <= graph.keys(),
                f"Missing edges at {k}")
    return graph


def main():
    os.chdir(ROOT)
    modules = inventory()
    require((ROOT/"lean-toolchain").read_text().strip() == f"leanprover/lean4:v{LEAN}", "Toolchain pin")
    deps = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    require(next(p["rev"] for p in deps if p["name"] == "mathlib") == PIN, "Mathlib lock mismatch")
    for p in deps:
        where = ROOT/".lake/packages"/p["name"]
        require(where.is_dir(), f"Missing {p['name']}. Run 'lake exe cache get' first.")
        cp = subprocess.check_output(["git", "-C", str(where), "rev-parse", "HEAD"], text=True)
        require(cp.strip() == p["rev"], f"Wrong dependency revision: {p['name']}")
        subprocess.run(["git", "-C", str(where), "diff", "--quiet", "HEAD", "--"], check=True)
    env = dict(os.environ, LAKE_ARTIFACT_CACHE="false", LAKE_RESTORE_ARTIFACTS="false")
    subprocess.run(["lake", "--no-cache", "--wfail", "build"], check=True, env=env)
    args = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    subprocess.run([*args, "verification/AlignmentTypes.lean"], check=True, env=env)
    check = subprocess.run([*args, "verification/KernelGraph.lean"], check=True, env=env,
                           stdout=subprocess.PIPE, encoding="utf-8")
    records = [x[13:] for x in check.stdout.splitlines() if x.startswith("KERNEL_GRAPH ")]
    require(len(records) == 1, "No unique graph in kernel extraction")
    local = loadgraph(json.loads(records[0]))
    checked = loadgraph(json.loads((ROOT/"verification/kernel-graph.json").read_text(encoding="utf-8")))
    require(local == checked, "Fresh kernel graph differs from the published graph")
    require({r["module"].replace(".", "/") + ".lean" for r in local.values()} == modules,
            "Not every owned module was imported and checked")
    obligations = json.loads((ROOT/"verification/proof-paths.json").read_text(encoding="utf-8"))["paths"]
    for target, required in obligations.items():
        require(target in local, f"Missing proof: {target}")
        seen = set()
        todo = list(local[target]["body_prerequisites"])
        while todo:
            dep = todo.pop()
            if dep not in seen:
                seen.add(dep)
                todo.extend(local[dep]["body_prerequisites"])
        require(set(required) <= seen, f"Missing proof-body dependency: {target}: {set(required)-seen}")
    subprocess.run([sys.executable, "-B", "correspondence/check.py"], check=True)
    print(f"Verified {len(modules)} declaration-bearing modules and {len(local)} declarations.")


if __name__ == "__main__":
    main()
