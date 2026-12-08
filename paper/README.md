# Reference manuscript and statement index

The publication target is [main.pdf](main.pdf), the 74-page author-supplied
PDF of *Optimal Last-Iterate Learning Rates for Stochastic Subgradient and
Proximal Point Methods with Constant Stepsizes*. Its bytes are preserved;
SHA-256: `0222115b404b4d877a79f6bfbb5fc33ccfb6178f200f1b8210e42d6083f473d8`.

[main.tex](main.tex) and [references.bib](references.bib) provide an editable
typesetting of this PDF. The available author source was brought into
correspondence with the PDF by transcribing the three paragraphs of the AI
declaration (page 2) and the sentence that names the truncated and exact
proximal updates for the hinge loss (page 18). These changes restore the
actual wording of the target. The source is not claimed to be the original
Overleaf file byte for byte.

**What was checked.** A clean pdfLaTeX/BibTeX build produced 74 pages and 61
bibliography entries, with no unresolved citations or references. Comparing
the reference and the new build as 144-dpi grayscale rasters gave 72
pixel-identical pages. On page 1 a small horizontal shift affects the
author line; on page 22 the bibliography wraps the identifier
`arXiv:2607.23980` differently. The verifier compares every pixel **outside**
these two small regions and checks the exact printed words **inside** them,
allowing only whitespace and the discretionary line-end hyphen within that
identifier. There were no other differences: all typeset mathematical
statements, displays, proofs and constants agree with the reference. This
checks PDF–source identity of content; the mathematical correspondence to
Lean is the subject of the repository's separate proof and dependency audits.

[statements.json](statements.json) records the 45 theorem-like statements,
including the 19 separately numbered auxiliary lemmas. Each record gives the
LaTeX label, printed numbering and title, inclusive line interval in
`main.tex`, first **printed** PDF page, and any later printed restatement.
It records `aux_page_at_label` separately: Lemma J.1
(`aux:envelope-drift`) starts on PDF page **74**, although TeX writes its
label on page 73, directly before the page break. The four boxed restatements
are indexed by their original labels, not counted twice.

## Reproduce the typesetting comparison

Use a LaTeX installation with the packages listed in the preamble (including
`authblk`, `thmtools`, `xurl` and `cleveref`), BibTeX, Python 3.10+ with
`pdfplumber`, and the `pdftoppm` and `pdftotext` executables. Start in
this `paper/` directory. Build in a **different directory** to avoid
overwriting the reference PDF:

```sh
paper_dir="$PWD"
build_dir="$(mktemp -d)"
cp main.tex references.bib "$build_dir/"
(cd "$build_dir" && latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex)
python "$paper_dir/verify_typesetting.py" "$build_dir/main.pdf" "$build_dir/main.aux"
```

On systems with several PDF installations, give absolute executable paths
with `--pdftoppm` and `--pdftotext`. The recorded comparison used
pdfTeX 1.40.29 (MiKTeX 26.5), BibTeX 0.99e, Poppler 26.07.0 for the rasters,
and pdfplumber 0.11.9. Changing fonts or LaTeX package versions can change
line breaking or raster positions; the verifier reports rather than silently
accepts such changes. The reference PDF's *binary* hash is not expected from
a new build (metadata, font encodings and PDF object layout may differ).
