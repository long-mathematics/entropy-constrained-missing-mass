# Repository instructions

This repository contains a mathematical research preprint.

## Primary document

The primary source is `missing_mass_extremizers.tex`.

Compile with:

```sh
latexmk -pdf missing_mass_extremizers.tex
```

If `missing_mass_extremizers.pdf` is present, it is the compiled preprint and is intentionally tracked.

## Mathematical integrity

- Do not alter theorem, proposition, lemma, corollary, or conjecture statements unless explicitly instructed.
- Do not silently weaken or strengthen hypotheses or conclusions.
- Do not silently repair a suspected mathematical error. Flag it and explain the issue first.
- Preserve mathematical notation unless a task explicitly concerns notation.
- When changing a proof, inspect downstream results that depend on the changed argument.
- Distinguish substantive mathematical changes from editorial, typographical, and repository changes.

## LaTeX conventions

- Preserve notation. Apply Hexagon style to papers prepared for Hexagon. Otherwise preserve the existing document style.
- Do not introduce unnecessary packages or macros.
- Keep existing labels stable whenever possible.
- Resolve broken references and citations caused by edits.
- The bibliography is contained directly in the TeX source; there is currently no external `.bib` file.

## Hexagon style

Use **Hexagon style** for all new and revised papers prepared for Hexagon. This is the Frankl manuscript style with **one-inch margins on all four sides**.

```latex
\documentclass[11pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage{upquote,lmodern,amsmath,amssymb,amsthm,booktabs,microtype}
\usepackage[margin=1in]{geometry}
\usepackage{xcolor}
\usepackage[colorlinks=true,allcolors=blue!50!black]{hyperref}
\setlength{\emergencystretch}{2em}
\raggedbottom
```

- Use the standard centered title, author names and a date in day–month–year order with the month spelled out. Follow `\maketitle` with the abstract. Match PDF metadata to the title and authors.
- Use numbered sections. Share one consecutive counter across theorems, propositions, lemmas and corollaries. Number equations separately and continuously throughout the paper.
- Use numbered citations and a compact `\small\raggedright` bibliography with verified links.
- Preserve authorship, manuscript dates, mathematical content and citation keys during formatting. Compile to completion, check references, citations and overfull boxes, and inspect the rendered pages.

## Verification

The manuscript contains certified numerical examples checked by
`scripts/missing_mass_extremizers_certificates.py`. Run it with:

```sh
python3 scripts/missing_mass_extremizers_certificates.py
```

The script uses exact rational arithmetic and the Python standard library only.

Before completing a task that changes the manuscript:

1. Compile the paper with `latexmk -pdf missing_mass_extremizers.tex`.
2. Check the final LaTeX log for undefined references or citations.
3. Run `python3 scripts/missing_mass_extremizers_certificates.py` when changes touch the certified examples or their supporting classification.
4. Review the complete diff.
5. Report substantive mathematical changes separately from editorial or mechanical changes.

## Generated files

Do not commit LaTeX auxiliary files. The final compiled PDF is the exception and may remain tracked.
