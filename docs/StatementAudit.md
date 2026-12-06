# Statement audit

This document compares the public Lean statements with the current manuscript, *Exponentially mixing SRB measures satisfy the weak invariance principle: a renormalisation approach*.

| Manuscript label | Lean declaration |
| --- | --- |
| `thm:A` | `RenormalisationCLT.Theorem_A` |
| `cor:B` | `RenormalisationCLT.Theorem_B` |
| `thm:C` | `RenormalisationCLT.Theorem_C` |

All three declarations are in [MainResults.lean](../RenormalisationCLT/MainResults.lean). [Audit.lean](../Audit.lean) contains their `#print axioms` checks.

## Shared definitions

| Manuscript | Lean | Correspondence |
| --- | --- | --- |
| Standing setting (`sec:standing`) | `[I.Boundaryless]`, `[Nontrivial E]`, `[CompactSpace M]`, `[ConnectedSpace M]` and the smooth Riemannian manifold instances | The model is boundaryless, has positive dimension, and carries the Riemannian metric. Connectedness and positive dimension are standing assumptions in the manuscript. |
| Invariant Borel probability | `[BorelSpace M]`, `[IsProbabilityMeasure μ]`, `MeasurePreserving T μ μ` | The invariant measure is the law of the initial point. |
| (EM) (`eq:EM`) | `ExponentiallyMixing I α T μ` | The norm at order `α` is represented on a finite chart cover, which is quantified inside the mixing predicate. Below one the definition uses the Riemannian Hölder norm as in (N1). `CompactChartCover.expMixingReal_iff_holder` proves the change of regularity order. |
| Positive real regularity | `IsContMDiffReal`, `IsRealRegularObservable` | The natural part of the order gives the continuous derivatives. A positive fractional part imposes Hölder regularity on the last derivative. |
| SRB (`def:srb`) | `Pesin.IsSRB` | A positive Lyapunov exponent and absolute continuity of the conditional measures on a partition subordinate to unstable leaves. The unstable leaf regularity used in the definition is read at `min 1 β`. |
| Green–Kubo variance | `greenKubo T μ f` | The variance is the time-zero correlation plus twice the sum over positive lags. |
| Polygonal process (`eq:polygonal`) | `polygonalZeroStart T f n` | Continuous, piecewise linear paths in `ZeroStartPath = {w : C([0,1], ℝ) // w 0 = 0}`, with values `Sₖ f / √n` at times `k/n`. |
| Brownian limit | `SatisfiesWIP T μ f`, `IsBrownianLawZeroStart` | Weak convergence to the law with the finite-dimensional distributions of Mathlib's Brownian motion scaled by `√(greenKubo T μ f)`. The law is a probability on the zero-start space. |
| Scalar Gaussian limit | `SatisfiesCLT T μ f` | Weak convergence of the laws of `Sₙ f / √n` to the centred Gaussian with Green–Kubo variance, including the point mass when the variance is zero. |

## Theorem A (`thm:A`)

### Hypotheses

- `T` is a bundled `C¹` diffeomorphism. `hT` and `hInv` specify order `1 + β` for the map and its inverse, with `β > 0`.
- `μ` is an invariant probability with the SRB property and satisfies (EM) for some specified `α > 0`.
- `f` has order `α` and integral zero.

### Conclusions

| Article | Lean |
| --- | --- |
| (i) CLT with the Green–Kubo variance | Absolute summability of the correlations, nonnegativity of `greenKubo T μ f`, and `SatisfiesCLT T μ f`. |
| (ii) WIP | `SatisfiesWIP T μ f`. |
| (iii) Degeneracy and nondegeneracy | Variance zero iff `f = g − g ∘ T` almost everywhere for some `g ∈ L²(μ)`, and existence of a centred smooth `f₀` of positive variance. |

## Corollary B (`cor:B`)

### Hypotheses

The positive-dimensional Riemannian setting, map regularity, invariance and mixing are as in A. The measure hypothesis is `μ ≪ Manifold.riemannianVolume I`. Lean uses the Hausdorff measure in the dimension of the manifold for this volume. Absolute continuity is invariant under a change of positive normalizing constant.

### Conclusions

- `Pesin.IsSRB` for the invariant probability.
- `SatisfiesCLT` and `SatisfiesWIP` for every centred `IsHolder b f`, with `0 < b ≤ 1`. The mixing order `α` and the observable exponent `b` are independent.
- A centred smooth observable of positive Green–Kubo variance.

## Theorem C (`thm:C`)

### Hypotheses

The manifold is compact, connected and boundaryless. `T` is a `C¹` diffeomorphism, `μ` is an invariant probability satisfying (EM) for order `α > 0`, and `f` has order `α` and integral zero.

### Conclusions

| Article | Lean |
| --- | --- |
| (i) Asymptotic independence (`eq:asymptotic-independence`) | `AsymptoticallyIndependent I T μ f` compares the law of `(Wᵐ ∘ T⁻ᵐ, Wᵐ)` with `ℙₘ ⊗ ℙₘ` on the product of the two zero-start path spaces. |
| (ii) WIP | `SatisfiesWIP T μ f`, equivalent to (i). |
| Either condition implies the CLT | `AsymptoticallyIndependent I T μ f → SatisfiesCLT T μ f`. Implication from (ii) follows using the equivalence. |

The public statement uses the sum metric on pairs of paths and bounds `‖F‖∞` and `Lip(F)` separately by 1, as in the manuscript. The proof uses the equivalent distance with the single bound `‖F‖∞ + Lip(F) ≤ 1`. The two distances differ by at most a factor of two.

## Supporting results

The table uses the labels in the current TeX source. Some Lean names retain the numbering of the proof development.

| Manuscript label | Lean declaration | Module |
| --- | --- | --- |
| `lem:holdermix` | `Manifold.CompactChartCover.expMixingReal_iff_holder` | `Manifold/HigherOrderMixing.lean` |
| `lem:variance` | `Lemma_2_6` | `Section2EM.lean` |
| `prop:coboundary` | `Proposition_2_8` | `Section2EM.lean` |
| `prop:moments`, `cor:moments` | `Lemma_3_2`, `Corollary_3_3` | `Section3.lean` |
| `lem:concat`, `lem:odd` | `Lemma_6_1`, `Lemma_6_2` | `Paths.lean` |
| `lem:increments`, `cor:tight` | `Lemma_6_3`, `Corollary_6_5` | `Section6Tight.lean` |
| `prop:fixedpoint` | `Proposition_6_6_of_asymptoticIndependence` | `Section6Fixed.lean` |
| `lem:endpoints`, `lem:increments-dyadic` | `Lemma_6_8`, `Lemma_6_9` | `Section6Ident.lean` |
| `thm:oseledets`, `thm:pesin` | `Pesin.oseledets_lyapunov_nonergodic`, `Pesin.pesin_unstable_of_contMDiffReal` | `Pesin/Oseledets/ManifoldNonergodic.lean`, `Pesin/Unstable/PesinUnstableReal.lean` |
| `thm:maldonado` | `Pesin.Maldonado.maldonado_lemma52_effective_whole_any_epsilon` | `Pesin/Maldonado/Lemma52AnyEpsilon.lean` |
| `prop:pieces`, `prop:coupling` | `Pesin.Maldonado.exists_connected_pieces_and_couplings` | `Pesin/Maldonado/WholePiecesCouplings.lean` |
| `prop:independence` | `Proposition_5_1_prodSum` | `Section5ProdSum.lean` |
| `lem:bump`, `lem:smallballs`, `prop:positive` | `Lemma_7_1`, `Lemma_7_2`, `Proposition_7_3` | `Section7.lean` |
| `thm:dkrh` | `hasPositiveExponent_of_higherOrder_mixing` | `MainTheoremsHigherOrder.lean` |

## Cited results

| Manuscript label | Source | Lean declaration and scope |
| --- | --- | --- |
| `thm:dudley` | Dudley | `Theorem_2_1_dBL` gives the equivalence of weak convergence and convergence in bounded Lipschitz distance. |
| `lem:determining` | Billingsley, Example 1.3 | `Lemma_2_3` uses the joint laws of dyadic evaluations to determine the path law. |
| `thm:ddkn` | DDKN, Proposition 9.1 | `Theorem_2_7` gives the `L²` coboundary from uniform `L²` bounds on the sums. |
| `thm:maximal` | Billingsley, Theorem 10.2 | `CitedProofs.Theorem_3_1` is stated with variable nonnegative weights. |
| `thm:tightness` | Billingsley (1968), Theorem 12.3 | `CitedProofs.Theorem_6_4` handles continuous nondecreasing time changes and tight initial laws. |
| `thm:billingsley-moments` | Billingsley, Theorems 3.4–3.5 | `Billingsley_Theorem_3_4` and `Billingsley_Theorem_3_5`. The latter is used under bounded fourth moments. |
