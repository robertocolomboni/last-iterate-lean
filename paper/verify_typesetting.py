"""Recheck all printed pages and the primary manuscript statements.

Python 3.10+, pdfplumber, pdftoppm and pdftotext, and a completed LaTeX/BibTeX
build. The two executables can be supplied by absolute path. See README.md.
"""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess
import pdfplumber

PAPER = Path(__file__).resolve().parent
# Tiny engine-dependent differences were found only in these nonmathematical
# regions. The bounding boxes below are pixels at 144 dpi (two pixels per pt).
# All pixels outside these boxes MUST be identical. Inside, printed wording
# must agree with the literal expected string on BOTH PDFs.
REGIONS = {
    1: ((358, 322, 846, 390), "Tommaso Cesari1 and Roberto Colomboni2"),
    22: ((142, 780, 1074, 882),
         "[Fu et al., 2026] W. Fu, Y. Han, G. Wang, J. Yan, P. Zhang, and Z. Zhou. Sharp "
         "small-deviation inequalities for sums of independent nonnegative random variables. "
         "arXiv:2607.23980, 2026. URL https://arxiv.org/abs/2607.23980."),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(value, explanation):
    if not value:
        raise ValueError(explanation)


def rasters(pdf, cmd):
    with subprocess.Popen([cmd, "-r", "144", "-gray", str(pdf)],
                          stdout=subprocess.PIPE) as p:
        pages = []
        while magic := p.stdout.readline():
            check(magic.strip() == b"P5", "Unexpected Poppler raster format")
            line = p.stdout.readline()
            while line.startswith(b"#"):
                line = p.stdout.readline()
            width, height = map(int, line.split())
            check(p.stdout.readline().strip() == b"255", "Unexpected color depth")
            data = p.stdout.read(width * height)
            check(len(data) == width * height, "Truncated raster page")
            original = sha(data)
            if len(pages) + 1 in REGIONS:
                (x0,y0,x1,y1), _ = REGIONS[len(pages)+1]
                data = bytearray(data)
                for y in range(y0, y1):
                    data[width*y+x0:width*y+x1] = bytes(x1-x0)
            pages.append((width, height, original, sha(data)))
        check(p.wait() == 0, "Rendering failed")
        return pages


def statements(aux, pages):
    tex = (PAPER / "main.tex").read_text(encoding="utf-8-sig")
    begin = r"\\begin\{(restatable|prooflemma|lemma|proposition|corollary|theorem)\}\[([^\]]+)\]"
    labels = {k: (n, int(p)) for k, n, p in re.findall(
        r"^\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}\{(\d+)\}",
        aux.read_text(encoding="utf-8-sig"), re.M)}
    rows = []
    line = lambda position: 1 + tex.count("\n", 0, position)
    norm = lambda s: re.sub(r"[^a-zA-Z0-9]", "", s).lower()
    normalized_pages = [norm(p) for p in pages]
    for m in re.finditer(begin, tex):
        env, title = m.groups()
        ending = "\\end{" + env + "}"
        end = tex.index(ending, m.end()) + len(ending)
        piece = tex[m.end():end]
        kind = (re.match(r"\s*\{([^{}]+)\}", piece).group(1)
                if env == "restatable" else env)
        printed = "Lemma" if kind == "prooflemma" else kind.capitalize()
        label = re.search(r"\\label(?:\[[^\]]+\])?\{([^{}]+)\}", piece).group(1)
        number, page_at_label = labels[label]
        # Use the printed kind, number AND the title words up to the first
        # formula. pdftotext sometimes interleaves punctuation from a tall
        # parenthesis on the next line (apparently inside the word "Lemma").
        needle = norm(printed + number + title.split("$")[0])
        pdf_pages = [i for i, page in enumerate(normalized_pages, 1) if needle in page]
        # The J.1 label is written just before TeX's page break; its heading
        # is printed on p. 74, not p. 73. Preserve both facts in the index.
        expected_shift = 1 if label == "aux:envelope-drift" else 0
        check(pdf_pages and pdf_pages[0] == page_at_label + expected_shift,
              f"{label}: PDF heading {pdf_pages} disagrees with auxiliary page {page_at_label}")
        rows.append(dict(label=label, kind=kind, printed_kind=printed, number=number,
                         title_tex=title, tex_start_line=line(m.start()), tex_end_line=line(end-1),
                         pdf_page=pdf_pages[0], aux_page_at_label=page_at_label,
                         restated_on_pdf_pages=pdf_pages[1:]))
    check(len(rows) == len({r["label"] for r in rows}) == 45, "Incomplete statement index")
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("retypeset", type=Path, help="freshly compiled main.pdf")
    ap.add_argument("aux", type=Path, help="its main.aux")
    ap.add_argument("--pdftoppm", default="pdftoppm")
    ap.add_argument("--pdftotext", default="pdftotext")
    ap.add_argument("--generate", action="store_true", help="regenerate the statement index after all checks")
    a = ap.parse_args()
    ref = PAPER / "main.pdf"
    check(not ref.samefile(a.retypeset), "The comparison needs two distinct PDF files")
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        frozen, compiled = list(pool.map(lambda p: rasters(p, a.pdftoppm), (ref, a.retypeset)))
    check(len(frozen) == len(compiled) == 74, "Unexpected page count")
    pages_differ = [n for n, (u, v) in enumerate(zip(frozen, compiled), 1) if u != v]
    for n, (u, v) in enumerate(zip(frozen, compiled), 1):
        check((u[0], u[1], u[3]) == (v[0], v[1], v[3]),
              f"Unexpected rendering difference on page {n}")
    for pdf in (ref, a.retypeset):
        with pdfplumber.open(pdf) as doc:
            for page, (box, expected) in REGIONS.items():
                cropped = doc.pages[page-1].crop(tuple(v/2 for v in box)).extract_text()
                cropped = re.sub(r"arX-\s*iv:", "arXiv:", cropped)
                check(" ".join(cropped.split()) == expected,
                      f"Typography region on page {page} has different text: {cropped!r}")
    text = subprocess.check_output([a.pdftotext, "-enc", "UTF-8", "-layout", str(ref), "-"]).decode("utf8")
    pages = text.split("\f")
    if pages and not pages[-1].strip():
        pages.pop()
    check(len(pages) == len(frozen), "Text and raster page counts differ")
    rows = statements(a.aux, pages)
    report = dict(schema="last-iterate-paper-statements/v1",
                  inputs={name: sha((PAPER / name).read_bytes())
                          for name in ("main.pdf", "main.tex", "references.bib")},
                  page_count=len(frozen), statement_count=len(rows), statements=rows)
    target = PAPER / "statements.json"
    if a.generate:
        target.write_bytes((json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode("utf8"))
    else:
        check(json.loads(target.read_bytes()) == report, "Statement index or source hashes differ")
    print(f"{len(frozen)-len(pages_differ)} identical full-page rasters at 144 dpi; "
          f"pages {pages_differ} differ only inside verified typography regions. "
          f"{len(rows)} statement headings verified.")


if __name__ == "__main__":
    main()
