# Bilingual manuscripts

Both manuscripts are compiled directly from the LaTeX sources using XeLaTeX. The layout follows the companion Path UAM research preprint style.

- `CLS35_Chinese_Paper.pdf` / `.tex`: Chinese paper.
- `CLS35_English_Paper.pdf` / `.tex`: English paper.
- `figures/`: language-specific vector PDF figures.

Build from this directory with `xelatex CLS35_English_Paper.tex` or `xelatex CLS35_Chinese_Paper.tex` twice. The Chinese source requires Noto Serif CJK SC, Noto Sans CJK SC, and Noto Sans Mono CJK SC.

Both sources were compiled twice with no undefined references or overfull boxes. The Laurent polynomial coefficient tables were independently compared with the Lean source and the exact residual was checked by symbolic expansion. The Lean code is unchanged.
