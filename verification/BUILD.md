# Independent build verification

The source-frozen distribution passed an independent clean project build and
kernel-environment audit on **8 December 2026** using Lean **4.36.0** on x86-64
Linux. The build, graph extraction and statement-type checks all exited with
code zero.

| Check | Result |
| --- | --- |
| Declaration-bearing project modules | 608 of 608 checked |
| Project constants, including private helpers | 7,824 checked |
| Theorem constants | 6,094 checked |
| Unverified project source modules | None |
| Transitive axioms observed | `Classical.choice`, `Quot.sound`, `propext` only |
| Source hashes before and after verification | Identical |
| Dependency revisions | All nine matched `lake-manifest.json`; tracked sources were clean |

The import-only `LastIterate.lean` entry point and both verification Lean files
were also included in the checked source fingerprints. The audit rejects owned
axioms, unsafe declarations, missing theorem/definition bodies, and any
transitive axiom outside the three listed above, including `sorryAx`.

## What was rebuilt

The project was copied into a new empty build directory. No existing project
`.olean`, `.ilean`, object files, traces or build directory were copied. Only
the pinned upstream dependency packages and their compiled artifacts were
reused. Lake artifact restoration and cache downloading were disabled for the
project build. This was a **clean rebuild of the project**, not a from-source
rebuild of all mathlib dependencies.

The compiler reports Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; mathlib is pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The machine-readable record includes
the runtime executable hashes, every checked source hash, dependency revisions,
commands, exit codes and durations.

## Commands and evidence

With the pinned toolchain on `PATH`, the independent checks were:

```sh
LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache --wfail build
lake env lean -DautoImplicit=false -DwarningAsError=true verification/KernelGraph.lean
lake env lean -DautoImplicit=false -DwarningAsError=true verification/AlignmentTypes.lean
```

The same cache-control environment was retained for all three commands.
`KernelGraph.lean` reads Lean's loaded declaration environment, records direct
type and proof-body references separately, and checks transitive axioms.
`AlignmentTypes.lean` checks selected exact statement types in both directions
and a coefficient comparison. Neither file adds premises to the project proofs.

- [Machine-readable build record](build-report.json)
- [Complete kernel declaration graph](kernel-graph.json)
- [Build output](build.log)
- [Graph-check diagnostics](kernel-graph.log) and [type-check diagnostics](alignment-types.log)

Empty diagnostic files indicate that those successful checks emitted no
diagnostics; the graph payload is stored separately in `kernel-graph.json`.

## Reproduce the distribution checks

Use a fresh checkout or extraction with no compiled project objects. Install
the pinned toolchain, populate its upstream dependency cache, and run the public
verifier from the project root:

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
python3 -B verify.py
```

The public verifier checks the distribution hashes and dependency revisions,
rebuilds the project with warnings treated as errors, repeats both Lean checks,
compares the newly emitted graph with the deposited graph, and runs the
manuscript-correspondence checks. Do not run `lake update`: the lockfile is part
of the checked distribution.

Kernel acceptance establishes the validity of the formal statements relative
to the stated Lean axioms. The separate correspondence guide and checker address
which manuscript statements and proof steps those formal statements represent;
the build record alone is not a manuscript-fidelity certificate.
