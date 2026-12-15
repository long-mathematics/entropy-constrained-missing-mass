# Minimax estimation of the missing mass under an entropy constraint

Submitted to [Hexagon 2612.02316](https://hexagonmath.org/2612.02316) on December 15, 2026.

[Paper](entropy-risk.pdf) · [LaTeX source](entropy-risk.tex) · [Risk checks](check_entropy_risk.py) · [Additional checks](recheck.py)

The proof is in the manuscript. The Lean build and certificate ledger cover the [original expected-mass paper](https://hexagonmath.org/2611.00732v1) only.

## What changes when the entropy budget grows?

After $n$ independent draws from an unknown discrete law $p$, the missing mass $M$ is the conditional probability that the next draw reveals a new species. Write $R_n(h)$ for the minimax mean squared error of estimating $M$ over $H(p)\le h$ in nats. Let $G_n(h)$ be the worst-case risk on the same class of the Good–Turing estimator $F_1/n$, where $F_1$ counts species seen exactly once.

If $h_n/\log n\to\alpha$ and $a=\min\{\alpha,1\}$, Theorem 1 gives

$$
\lim_{n\to\infty} n R_n(h_n)
=\lim_{n\to\infty} n G_n(h_n)
=\frac{W(2a)}{2}+\frac{W(2a)^2}{4}.
$$

Here $W$ is the principal Lambert function. At $a=1$ the expression recovers the unrestricted constant $0.6080367865\ldots$ of [Yi and You, Theorem 2.1](https://arxiv.org/abs/2612.09184). For fixed $h>0$, the leading risk is $h/(n\log n)$. Section 5 gives the next terms and the transition for $h$ of order $\sqrt{\log n}$.

Theorem 2 bounds the difference $G_n(h)-R_n(h)$ uniformly by $n^{-4/3+o(1)}$. This is an asymptotic upper bound. The sharp exponent and the exact finite-sample minimax rule remain undetermined here.

## Reproduce the paper and checks

Run from the repository root with pdfLaTeX, latexmk and Python 3.

```sh
latexmk -cd -pdf -halt-on-error minimax/entropy-risk.tex
python3 -m pip install mpmath==1.3.0 sympy==1.14.0
python3 minimax/check_entropy_risk.py
python3 minimax/recheck.py
```

The manuscript was submitted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The repository source is identical to the submitted `main.tex`. The PDF here was built locally from that source. Hexagon compiles its own PDF.

- [Risk checks and output](checks.txt) cover 45 exact multinomial risks, 926 rational checks of the gamma–Poisson factorization and error decomposition, and 176 high-precision projected score identities. The numerical table compares asymptotic expansions to solutions of scalar stationarity equations.
- [Additional results](additional-checks.txt) cover the symbolic fixed-budget expansion, 7,200 exact rounding checks and 20 score integrals along a nonconstant probability path. The score tests use a four-node grid and a small interval to maintain positivity.

These calculations check selected identities and examples. The proofs of the uniform bounds are analytic.

For the related Poissonized risk problem, see [Missing-mass extremizers and canonical Good–Turing risk](https://github.com/long-mathematics/missing-mass-good-turing).
