# Third-order minimax risk for missing mass and a Gaussian boundary problem

Christopher D. Long · December 21, 2026 · Research draft awaiting external review

[Revised manuscript](paper-II-revised.pdf) · [TeX](paper-II-revised.tex) · [Internal proof audit](paper-II-adversarial-audit.pdf) · [Audit source](review.tex) · [Reproduction instructions](REPRODUCE.md)

## Result and status

[Paper I](../second-order/) establishes the Airy correction to the unrestricted minimax squared risk $R_n$ and bounds the remainder at order $n^{-3/2}$. With its notation, define

$$
D_n=n^{3/2}\left(R_n-K/n+C(c)n^{-4/3}\right).
$$

Paper II gives a proposed proof of $D_n\to D$. Theorem 3 characterizes $D$ both as a maximum over Gaussian occupancy profiles and as a supremum over finite contamination models. The draft argues that $\sigma_-\beta < D < \sigma_+\beta$, where $\beta$ is the scalar Gaussian boundary constant.

The [revision](changes.diff) corrects the sign in the translated Gaussian kernel in Section 6 and expands several proof steps. The internal audit found no remaining gap after that correction. The convergence argument still needs external review, particularly the approximation of infinite profiles in Section 6 and the likelihood comparison in Section 7.

## Numerical bounds

The audit sharpens the standalone bounds in Section 9 of the manuscript. The estimates for the lower and upper limits use separate arguments, so they do not require convergence.

$$
3.34229 < \beta < 3.34783,\qquad
2.038677 < \liminf D_n \le \limsup D_n < 2.11608.
$$

- The [scalar upper check](dual-cert.py) bounds a Gaussian convolution between grid points. The [lower check](trial-cert.py) evaluates a feasible trial with eleven atoms and three tails. The audit supplies the analytic error bounds and derives $\liminf D_n-\sigma_-\beta>0.02309$.
- The best [restricted numerical trial](recheck-log) reached approximately 2.038840816. Its digits describe a particular fit using one contamination rate. The error from restricting the optimization is unknown.

## Open question

Can an upper bound that uses the ancillary occupancy counts approach the best feasible lower bound? A matching bound would help determine $D$ to high precision. The fitted arrays and [recheck script](recheck.py) preserve the current numerical starting point.
