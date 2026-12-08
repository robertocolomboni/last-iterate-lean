# Checking the paper correspondence

Start with the [claim index](INDEX.md) or the [proof companion](../PAPER-TO-LEAN.md). The index gives statement and argument intervals in [the current TeX](../paper/main.tex), numbered results' first PDF pages, links to Lean modules, and the local purpose of each proof input. Open questions and historical comparisons are explicit, isolated entries.

The two UTF-8 JSON Lines files are the source data; each line is an independently readable object:

- [claims.jsonl](claims.jsonl): semantic identifier, role, precise assertion, statement and argument spans, verified target declarations with owning modules, and the statement/proof comparison. A span `[a,b,sha256]` hashes the exact bytes of the indicated complete 1-based, inclusive TeX lines, including their original line terminators. Restatements and selected additional appearances are separate from proof dependencies.
- [uses.jsonl](uses.jsonl): supplier, consumer, relation, local consumer span, clause, mathematical use, and actual kernel path **from supplier to consumer**. In a body path, each later declaration references the preceding one in its proof. The two marked premise paths are allowed to use a type reference; they are not proofs of their assumptions.

The distinction between an ingredient, construction, assembly, specialization, external input and premise describes what the **paper** does at that location. An edge need not be a call between the two most visible top-level theorems: a more specific clause may own the actual proof used. Sharing a declaration, a word such as “tracking”, or a literature citation does not create an edge.

From the package root:

```sh
python -B correspondence/check.py
```

This checks interval hashes against the deposited TeX, all 45 theorem identifiers and statement spans against the independently made [page/statement inventory](../paper/statements.json), the review records and files, ownership of each target in the compiled graph, every intermediate path hop, acyclicity, and agreement with the readable index. The [full project check](../README.md) independently recompiles the Lean proof and regenerates the raw graph used here. Running with `--source-only` skips the compiled graph explicitly; it must not be reported as a kernel check. `--render` regenerates the index from the checked records.
