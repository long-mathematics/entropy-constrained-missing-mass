# Sharp second-order minimax risk for missing-mass estimation

Christopher D. Long · 21 December 2026 · [Hexagon 2612.05534](https://hexagonmath.org/2612.05534) · CC BY 4.0

[Manuscript](main.pdf) · [Submitted TeX](main.tex) · [Audit and priority notes](audit.md) · [Checks](check.py) · [Output](checks.txt)

Hexagon received the paper on 21 December 2026. The submitted source compiled successfully and entered moderator review. The linked PDF was built locally. The source SHA-256 is `dd721ecf9eeeb8aaa99ad7aa6b41925b60e5bdd455bc4d6acf6f7194fc0f347e`.

## Result

For a fixed sample of size $n$ from an arbitrary countable law, let $R_n$ be the minimax mean squared error for the realized missing mass, and $G_n$ the worst-case risk of Good–Turing. Write $b=W(2)/2$, $K=b+b^2$, $c=b(3b-1)$, and let $a_1$ be the rightmost Airy zero. The paper proves

$$
R_n=K/n-|a_1|(4c^2)^{1/3}n^{-4/3}+D_n n^{-3/2},
\qquad 0<c/\sqrt K\le\liminf D_n\le\limsup D_n<\infty.
$$

Thus $n^{4/3}(G_n-R_n)$ tends to $0.897437313468\ldots$. The correction uses only the counts of singletons and doubletons. Its upper bound is uniform over laws. The lower bound hides a diffuse component among the singletons of an otherwise uniform population.

This paper leaves convergence of $D_n$ and the sharp third coefficient open. The [Paper II research draft](../third-order/) gives a proposed proof of convergence and a variational formula for the limit. The [entropy-constrained paper](../minimax/) gives the earlier uniform bound over entropy budgets.

## Reproduction

Run from this directory with pdfLaTeX, Latin Modern, the packages listed in the preamble, Python 3 and mpmath.

```sh
latexmk -pdf -halt-on-error main.tex
python3 -m pip install mpmath==1.3.0
python3 check.py
```

The code uses rational enumeration for finite identities and high-precision arithmetic for constants. The proof is self-contained apart from the standard facts cited in the manuscript.
