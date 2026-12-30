# An energy series and measure recovery for Maxwell's flanged pipe

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper](https://doi.org/10.5281/zenodo.25678326) · [Lean 4.33.1 release](https://github.com/AlexxRussell/maxwell-1873-flanged-pipe/tree/v1.0.0)

Maxwell estimated how much a massive electrode adds to the effective length of a circular wire that opens into it. This repository formalizes a Hilbert-space model of that junction and a method for recovering a measure from its transform. [Challenge.lean](Challenge.lean) contains the five statements.

## Energy series

The coordinates $u=1/(1+r^2)$ and $t=|z|/(1+|z|)$ map the electrode and the wire to two boxes. Trial fields are weighted gradients of the polynomials $u^{a+2}(1-t^2)t^b$ on these boxes, and $s$ is the resistivity contrast.

- `exists_unique_field` proves that exactly one field in the closed span of the trial fields has the prescribed pairings with them.
- `convergent_formula` proves for $s>0$ that symmetric elimination produces nonnegative terms whose sum, called `correction s`, is the squared norm of that field.
- `rational_increment` proves that each term is rational when $s$ is rational.

## Recovering a measure

Let $\nu$ be a finite measure on $[0,1]$ and $F(s)=\int(1+sx)^{-1}\,d\nu(x)$ for $s>0$. Iterated limits of $F$ at zero give the moments of $\nu$. `tendsto_bernsteinEstimate` turns them into weighted sums that converge to $\int f\,d\nu$ for every continuous $f$. `measure_eq_of_stieltjes` concludes that $F$ determines $\nu$.

## Scope

The Lean library does not derive the model from the differential equations of the pipe, and it does not prove that `correction s` determines the end correction $n(s)$ of the paper. The Bessel integral formulas, the Fredholm determinant and the density and support of the spectral measure are proved in the paper only.

The [Existence](PipeProofs/Maxwell/Existence.lean) module assembles the series results, and [Moments](PipeProofs/Maxwell/Moments.lean) contains the measure results. [Statement](PipeProofs/Statement.lean) holds the definitions used in the Challenge.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](PipeProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.
