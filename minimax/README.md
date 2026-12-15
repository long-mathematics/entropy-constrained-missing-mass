# The minimax risk of missing-mass estimation under an entropy constraint

[Read the paper](entropy-risk.pdf) · [LaTeX source](entropy-risk.tex) · [Verification script](check_entropy_risk.py) · [Recorded output](checks.txt)

**Research draft · December 15, 2026.** Independent review is pending. The proof is in the manuscript. The repository's Lean build and certificate ledger cover the [original expected-mass paper](https://hexagonmath.org/2611.00732v1) only.

## What changes when the entropy budget grows?

After $n$ independent draws from an unknown discrete law $p$, the missing mass $M$ is the conditional probability that the next draw reveals a new species. Write $R_n(h)$ for the minimax mean squared error of estimating $M$ over $H(p)\le h$ in nats. Let $G_n(h)$ be the worst-case risk on the same class of the Good–Turing estimator $F_1/n$, where $F_1$ counts species seen exactly once.

If $h_n/\log n\to\alpha$ and $a=\min\{\alpha,1\}$, Theorem 1 gives

$$
\lim_{n\to\infty} n R_n(h_n)
=\lim_{n\to\infty} n G_n(h_n)
=\frac{W(2a)}{2}+\frac{W(2a)^2}{4}.
$$

Here $W$ is the principal Lambert function. At $a=1$ the expression recovers the unrestricted constant $0.6080367865\ldots$ of [Yi and You, Theorem 2.1](https://arxiv.org/abs/2612.09184). For fixed $h>0$, the leading risk is $h/(n\log n)$. Section 8 gives the next terms and the transition for $h$ of order $\sqrt{\log n}$.

Theorem 2 bounds the difference $G_n(h)-R_n(h)$ uniformly by $n^{-4/3+o(1)}$. This is an asymptotic upper bound. The sharp exponent and the exact finite-sample minimax rule remain undetermined here.

## Reproduce the checks

Run these commands from the repository root with Python 3, mpmath 1.3.0, and Tectonic available.

```sh
python3 -m pip install mpmath==1.3.0
python3 minimax/check_entropy_risk.py
tectonic minimax/entropy-risk.tex
```

The script checks 45 multinomial risks against exact enumeration, 926 gamma–Poisson factorizations and error decompositions with rational arithmetic, and 176 projected score identities at high precision. It also compares three asymptotic expansions with numerical solutions of the scalar stationarity equations. The numerical table concerns the scalar approximation. It does not compute the finite-sample minimax risk or verify the proof's uniform error estimates.

For the related Poissonized risk problem, see [Missing-mass extremizers and canonical Good–Turing risk](https://github.com/long-mathematics/missing-mass-good-turing).
