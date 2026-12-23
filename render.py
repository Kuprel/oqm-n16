"""Typeset paper.md as output/pdf/N16.pdf.

Run `python3 render.py COMMIT` in the project root. It needs only the standard library and
Tectonic. Links to files of the repository are pinned to COMMIT.
"""

import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

REPO = "https://github.com/Kuprel/oqm-n16/blob/"

PREAMBLE = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[letterpaper,margin=1in]{geometry}
\usepackage{amsmath,amssymb,xcolor,booktabs,longtable,array,graphicx,hyperref}
\definecolor{ink}{HTML}{152938}
\definecolor{accent}{HTML}{006A68}
\definecolor{shade}{HTML}{E5F3F0}
\hypersetup{colorlinks=true,urlcolor=accent,linkcolor=accent,
  pdfauthor={Brett Kuprel},pdftitle={@TITLE@}}
\linespread{1.05}
\setlength{\parindent}{0pt}
\setlength{\parskip}{5pt plus 1pt minus 1pt}
\setlength{\emergencystretch}{2em}
\makeatletter
\renewcommand\section{\@startsection{section}{1}{0pt}{-14pt plus -3pt}{5pt}%
  {\large\sffamily\bfseries\color{accent}}}
\makeatother
\newcommand{\slab}[1]{\par\smallskip\begingroup\setlength{\fboxsep}{9pt}%
  \colorbox{shade}{\parbox{\dimexpr\linewidth-18pt}{#1}}\endgroup\par\smallskip}
% a formula, scaled down slightly if it is wider than the first argument
\newcommand{\fit}[2]{\sbox0{$\displaystyle#2$}%
  \ifdim\wd0>\dimexpr#1\relax\resizebox{\dimexpr#1\relax}{!}{\usebox0}\else\usebox0\fi}
\newcommand{\lt}{<}
\newcommand{\gt}{>}
\newcolumntype{L}[1]{>{\raggedright\arraybackslash}p{#1}}
\begin{document}
\color{ink}
"""


def text(s):
    """Escape plain text."""
    for a, b in [("\\", r"\textbackslash "), ("&", r"\&"), ("%", r"\%"), ("#", r"\#"),
                 ("_", r"\_"), ("$", r"\$")]:
        s = s.replace(a, b)
    return re.sub(r'"([^"]*)"', r"``\1''", s)


def code(s):
    s = text(s).replace(r"\_", r"\_\allowbreak ").replace(".", r".\allowbreak ")
    for i, c in enumerate("₀₁₂₃₄₅₆₇₈₉"):
        s = s.replace(c, f"$_{i}$")
    return r"\texttt{" + s + "}"


def inline(s, commit):
    """Convert one paragraph. Maths, code and links are set aside before the text is escaped."""
    kept = []

    def keep(tex):
        kept.append(tex)
        return f"\x00{len(kept) - 1}\x00"

    def link(m):
        url = m[2] if m[2].startswith("http") else REPO + commit + "/" + m[2]
        if m[2] == "N16":
            url = url.replace("/blob/", "/tree/")
        return keep(r"\href{" + url.replace("%", r"\%").replace("#", r"\#") + "}{") + m[1] + keep("}")

    s = re.sub(r"\$`(.+?)`\$", lambda m: keep("$" + m[1] + "$"), s)
    s = re.sub(r"`([^`]+)`", lambda m: keep(code(m[1])), s)
    s = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", link, s)
    s = text(s)
    s = re.sub(r"\*\*(.+?)\*\*", r"\\textbf{\1}", s)
    s = re.sub(r"\*(.+?)\*", r"\\emph{\1}", s)
    while "\x00" in s:
        s = re.sub("\x00(\\d+)\x00", lambda m: kept[int(m[1])], s)
    return s


def table(rows, commit):
    cells = [[inline(c.strip(), commit) for c in re.split(r"(?<!\\)\|", r.strip()[1:-1])] for r in rows]
    head, body = cells[0], cells[2:]
    if len(head) == 3:
        spec, size = r"@{}L{.27\linewidth}L{.36\linewidth}L{.31\linewidth}@{}", r"\small"
    else:
        spec, size = "l" * len(head), ""
    line = r" \\" + "\n"
    return (r"{" + size + r"\begin{longtable}{" + spec + "}\n\\toprule\n"
            + " & ".join(r"\textbf{" + c + "}" for c in head) + line + "\\midrule\n\\endhead\n"
            + "".join(" & ".join(r) + line for r in body) + "\\bottomrule\n\\end{longtable}}\n")


def convert(md, commit):
    out, lines, i = [], md.split("\n"), 0
    while i < len(lines):
        s = lines[i]
        if s.startswith("```math"):
            j = lines.index("```", i)
            formula = "\n".join(lines[i + 1:j])
            # paper.md numbers formulas in plain text, because GitHub does not display \tag properly
            number = re.search(r"\\qquad\((\d+)\)$", formula)
            if number:
                formula = (r"\fit{\linewidth-2.5em}{" + formula[:number.start()] + r"}\tag{"
                           + number[1] + "}")
            else:
                formula = r"\fit{\linewidth}{" + formula + "}"
            out.append("\\[\n" + formula + "\n\\]")
            i = j + 1
            # no paragraph break when the sentence continues after the formula
            continue
        if s.startswith("|"):
            j = i
            while lines[j].startswith("|"):
                j += 1
            out.append(table(lines[i:j], commit))
            i = j
            continue
        if s.startswith("- "):
            out.append(r"\begin{itemize}\setlength{\itemsep}{2pt}")
            while lines[i].startswith("- "):
                out.append(r"\item " + inline(lines[i][2:], commit))
                i += 1
            out.append(r"\end{itemize}")
            continue
        if s.startswith("# "):
            out.append(r"{\sffamily\bfseries\fontsize{19}{23}\selectfont\raggedright " + inline(s[2:], commit) + r"\par}")
        elif s.startswith("## "):
            title = inline(s[3:], commit)
            out.append(r"\pdfbookmark[1]{" + title + "}{s" + str(i) + "}\n\\section*{" + title + "}")
        elif s.startswith("> "):
            out.append(r"\slab{" + inline(s[2:], commit) + "}")
        elif s == "":
            if not (out and out[-1].startswith("\\[") or i + 1 < len(lines) and lines[i + 1].startswith("```math")):
                out.append("")
        else:
            out.append(inline(s, commit))
            if s.startswith("Brett Kuprel, "):
                out[-1] = r"{\sffamily\color{accent}" + out[-1] + r"\par}"
        i += 1
    title = md.split("\n")[0][2:]
    return PREAMBLE.replace("@TITLE@", title) + "\n".join(out) + "\n\\end{document}\n"


def main():
    commit = sys.argv[1]
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        sys.exit("The argument must be a full commit hash.")
    pdf = Path("output/pdf/N16.pdf")
    pdf.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as work:
        tex = Path(work) / "N16.tex"
        tex.write_text(convert(Path("paper.md").read_text(), commit))
        run = subprocess.run(["tectonic", str(tex), "--outdir", work, "--keep-logs"],
                             capture_output=True, text=True)
        if run.returncode:
            sys.exit(run.stdout + run.stderr)
        log = (Path(work) / "N16.log").read_text(errors="replace")
        for m in re.findall(r"^(?:Overfull .*|Missing character.*|LaTeX Warning.*)$", log, re.M):
            print(m)
        pdf.write_bytes((Path(work) / "N16.pdf").read_bytes())


if __name__ == "__main__":
    main()
