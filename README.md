# Explicit Formulas and Spectral Measure for Maxwell's Flanged Circular Pipe

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25678326](https://doi.org/10.5281/zenodo.25678326)

[Read the paper (PDF)](paper/maxwell.pdf) · [LaTeX source](paper/maxwell.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In articles 306 to 309 of *A Treatise on Electricity and Magnetism* (1873), James Clerk Maxwell enclosed the end correction $n$ of a circular conducting wire entering a massive electrode between $\pi/4$ and $8/(3\pi)$. Answering all three parts of Question 11 of *Forgotten Open Questions* for every resistivity contrast $s = \rho'/\rho > 0$ (including the single-metal flanged pipe $n(1)$):

1. **Positive convergent series and root-free integrals:** Setting $\theta = s/(1+s)$ and $U = 8/(3\pi)$, we prove $n(s) = U - \sum_{j=0}^\infty \theta^{j+1} m_j$ with strictly positive moments $m_j \le 2^{-j} m_0$ summing to $\kappa = 8/(3\pi) - \pi/4$, explicit Bessel-zero-free multiple integrals for every $m_j$ in terms of $I_\nu, K_\nu$, and quantitative truncation bounds.
2. **Closed-form relative Fredholm determinant:** We construct an explicit pair of scalar integral kernels on $\mathbb{R}$ whose Fredholm determinant quotient $\Phi(p) = \mathcal{D}(A_p + F \otimes h_p)/\mathcal{D}(A_p)$ yields $n(s) = U - \theta(m_0 + 1 - \Phi(\beta))$ with $\beta = \pi^{-1}\arccos(-1/(1+s))$ (and $n(1) = U - \frac{1}{2}(m_0 + 1 - \Phi(2/3))$).
3. **Exact spectral measure and real-analytic density:** The unique positive representing measure $\mu$ in $n(s) = \frac{\pi}{4} + \int d\mu(t)/(t+s)$ has support **exactly** $[1, 2]$, is purely absolutely continuous with no atoms or embedded eigenvalues (proved via incompatible planar dilation identities), and has strictly positive real-analytic density $\rho(t) = \operatorname{Im}\Phi((i/\pi)\operatorname{arcosh}(1/(t-1))) / (\pi(1 - 1/t))$ on $(1, 2)$ (together with explicit Bernstein approximations).

## Formal Verification (Stock Lean 4.33.1)

The Hilbert-space energy framework, convergent series recovery, rational truncation bounds, Bernstein weak convergence, and Stieltjes uniqueness (`Maxwell.exists_unique_field`, `Maxwell.convergent_formula`, `Maxwell.rational_increment`, `Maxwell.tendsto_bernsteinEstimate`, and `Maxwell.measure_eq_of_stieltjes`) are formally verified in unmodified stock Lean `4.33.1` across `lean/src/` (`MaxwellEnergy.lean` and 14 submodules) plus `lean/Audit.lean`, using only `propext`, `Classical.choice`, and `Quot.sound`.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, computational verification, drafting, and Lean 4 formalization. The formal declarations listed above were independently checked with the unmodified Lean 4.33.1 kernel using only `propext`, `Classical.choice`, and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization.
