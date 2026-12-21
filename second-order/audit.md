# Proof and priority audit

21 December 2026 · Sharp second-order minimax risk for missing-mass estimation

This is an internal AI-assisted reconstruction and review. No outside referee report or machine-checked proof is claimed.

## Proof checks

* **Experiment.** The sample size is fixed, the alphabet is countable with no known size, and the estimand is the realized missing mass. The supremum allows laws depending on sample size. The claim concerns worst-case improvement, not pointwise domination.
* **Risk.** The ordered-pair calculation retains the fixed-count negative square. Its error is uniform since the pair expansion is weighted by products of probabilities, and the missing diagonal of the product is of order $1/n$. Rounding the support to the nearest integer costs only order $1/n^2$ in normalized leading risk by stationarity.
* **Removal identity.** Reconstructed the cross term independently by conditioning on the last observation in a sample of size $n$. In equation (8) the positive term with factor $p_i$ inside the bracket restores the excluded label. The two random averages have variance of order $1/n$ by resampling and the small-count cutoff. This yields a uniform error for the moving family of estimators.
* **Airy correction.** The shifted pole is cut off on the negative side. The positive inverse cube supplies negative fourth-power slack to absorb the square of the derivative. The far cutoff contributes $O(\delta^2/T^2)=O(n^{-1/2})$. Choose the derivative penalty first, then the inverse-cube coefficient, then the shift. No parameter depends on the law.
* **Lower experiment.** Random permutation hides the extra labels. At each fixed $n$, first send the number of extra labels to infinity. Consecutive conditional weights give an exact score identity even when the smallest feasible fresh count is positive, since the number of empty bulk cells then vanishes.
* **Remainder.** The score integration has zero boundary terms. The difference in squared norms is $O(n^{-2/3})$ in normalized units. A weighted test uses the observed information only on compact subintervals of the positive half-line. The order of limits is fixed test, sample limit, then endpoint approximation. The test establishes a lower bound, without identifying the limiting third coefficient.

## Independent computations

The verification script enumerates 10,722 profile identities, 156 uniform models and 56 further finite models with five test functions each. The latter include degenerate laws, zero coordinates, skewed probabilities and intermediate proportions. They check both the risk and the one-draw identity directly from multinomial probabilities. Separate calculations check the Airy normalization and auxiliary differential equation. All ran successfully. These finite checks cannot establish asymptotic uniformity.

## Priority and citations

Searches on 21 December 2026 covered the live Hexagon catalog, arXiv metadata and full-text search, OpenAlex, general web searches, publisher records and the research-radar repository. Terms included missing mass, Good–Turing, minimax, second order, Airy, the numerical coefficient, and the names of the first-order authors. No earlier match for the unrestricted coefficient or the positive order of the remainder was located. Indexing gaps and unpublished work remain possible.

* [Rajaraman, Thangaraj and Suresh](https://arxiv.org/abs/1705.05006), [Acharya et al.](https://doi.org/10.1109/ISIT.2018.8437620), [Skorski](https://arxiv.org/abs/2104.07029) and [Painsky](https://doi.org/10.1080/01621459.2021.2020658) give the earlier risk bounds, worst-case calculation and alternative estimators.
* [Yi and You, Theorem 2.1](https://arxiv.org/abs/2612.09184v1) establishes the unrestricted first-order result. [Long, Theorem 2](https://hexagonmath.org/2612.02316v1) gives the uniform excess-risk upper bound with exponent $-4/3+o(1)$. Neither result is claimed here as new.
* [Berkhin and Levit](https://www.mathnet.ru/eng/ppi1451) provide spectral antecedents. [Sudijono, Dobriban and Tchetgen Tchetgen](https://arxiv.org/abs/2608.13822) already use an Airy correction at the same power in another decision problem. The originality claim is specific to the fixed-sample missing-mass problem.
* Bibliographic details and links for the remaining background references were checked against publisher, index or NIST records. All 13 entries are cited. Local pdfLaTeX compilation produced nine pages, with no unresolved citations, references or overfull boxes. Hexagon compiled the submitted source successfully.
