# Optimal Last-Iterate Learning Rates for Stochastic Subgradient and Proximal Point Methods with Constant Stepsizes

Lean 4 formalization accompanying the [paper](paper/main.pdf) by **Tommaso Cesari and Roberto Colomboni**. The results concern last and averaged iterates for convex Lipschitz sample losses. In particular, the last-iterate theorem applies to adapted trajectories satisfying the paper's simultaneous one-step inequality; it does not assume that an arbitrary stochastic oracle comes from such losses.

## Read a proof

Start with the [paper-to-Lean guide](PAPER-TO-LEAN.md) and the [proof index](correspondence/INDEX.md). The [statement list](paper/statements.json) gives the PDF page of each numbered result. For the main last-iterate upper bounds, open [MainModels.lean](LastIterate/MainModels.lean) and find `last_iterate_complete`. For sharpness of the expectation and confidence bounds for every constant stepsize, see [NonnegativeSharp.lean](LastIterate/Manuscript/NonnegativeSharp.lean). The [project entry point](LastIterate.lean) imports the complete library; not every supporting lemma is a separately stated result of the paper.

The reference is the **74-page PDF** in this repository (SHA-256 `0222115b404b4d877a79f6bfbb5fc33ccfb6178f200f1b8210e42d6083f473d8`). The [typesetting notes](paper/README.md) explain the accompanying TeX, bibliography and PDF comparison. The correspondence guide identifies the statements, intermediate claims and actual proof dependencies. Background citations and open questions are distinguished from the authors' proved results.

## Verify from a fresh checkout

Install Git, Python 3.10+ and [elan](https://github.com/leanprover/elan). With `lake` on your PATH, run from the root of a fresh checkout without any compiled project objects:

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
python3 -B verify.py
```

On Windows, use `py -3 -B verify.py` for the last command. The toolchain and dependencies are pinned; do not run `lake update`. The cache supplies upstream dependencies, not proofs of this project.

The verifier checks file hashes and dependency revisions, builds the library with warnings treated as errors, checks selected exact statement types, and extracts the declaration graph from Lean. It compares that graph with the deposited graph, checks transitive proof paths and runs the manuscript correspondence checks. It rejects project axioms, unsafe declarations, missing theorem bodies and axioms outside **`propext`, `Classical.choice`, `Quot.sound`** (including `sorryAx`). The [independent clean-build record](verification/BUILD.md) gives the actual checks on this distribution. The file hashes identify the checked bytes; they are not a substitute for rebuilding the proofs.
