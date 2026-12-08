# Statement audit

This document compares the Lean declarations with the current manuscript, *Exponentially mixing SRB measures satisfy the weak invariance principle: a renormalisation approach*.

| Manuscript label | Lean declaration |
| --- | --- |
| `thm:A` | `RenormalisationCLT.Theorem_A` |
| `cor:B` | `RenormalisationCLT.Theorem_B` |
| `thm:C` | `RenormalisationCLT.Theorem_C` |
| `rem:clt-criterion` | `RenormalisationCLT.Remark_4_13` |
| `rem:theorem-c-without-mixing` | `RenormalisationCLT.Remark_4_14` |

These declarations are in [MainResults.lean](../RenormalisationCLT/MainResults.lean). The numbering below comes from compiling the current manuscript.

## Shared definitions

| Manuscript | Lean | Correspondence |
| --- | --- | --- |
| Standing setting (`sec:standing`) | `[I.Boundaryless]`, `[Nontrivial E]`, `[CompactSpace M]`, `[ConnectedSpace M]` and the smooth Riemannian manifold instances | The model is boundaryless, has positive dimension, and carries the Riemannian metric. Connectedness and positive dimension are standing assumptions in the manuscript. |
| Invariant Borel probability | `[BorelSpace M]`, `[IsProbabilityMeasure μ]`, `MeasurePreserving T μ μ` | The invariant measure is the law of the initial point. |
| (EM) (`eq:EM`) | `ExponentiallyMixing I α T μ` | The norm at order `α` is represented on a finite chart cover, which is quantified inside the mixing predicate. Below one the definition uses the Riemannian Hölder norm as in (N1). `CompactChartCover.expMixingReal_iff_holder` proves the change of regularity order. |
| Positive real regularity | `IsContMDiffReal`, `IsRealRegularObservable` | The natural part of the order gives the continuous derivatives. A positive fractional part imposes Hölder regularity on the last derivative. |
| SRB (Definition 1.2, `def:srb`) | `Pesin.IsSRB` | A positive Lyapunov exponent and absolute continuity of the conditional measures on a partition subordinate to unstable leaves. The unstable leaf regularity used in the definition is read at `min 1 β`. |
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
| (i) Asymptotic independence (`C:indep`) | `AsymptoticallyIndependent I T μ f` compares the law of `(Wᵐ ∘ T⁻ᵐ, Wᵐ)` with `ℙₘ ⊗ ℙₘ` on the product of the two zero-start path spaces. |
| (ii) WIP | `SatisfiesWIP T μ f`, equivalent to (i). |
| Either condition implies the CLT | `AsymptoticallyIndependent I T μ f → SatisfiesCLT T μ f`. Implication from (ii) follows using the equivalence. |

The public statement uses the sum metric on pairs of paths and bounds `‖F‖∞` and `Lip(F)` separately by 1, as in the manuscript. The proof uses the equivalent distance with the single bound `‖F‖∞ + Lip(F) ≤ 1`. The two distances differ by at most a factor of two.

## Remark 4.13 (`rem:clt-criterion`)

Under the hypotheses of Theorem C, `Remark_4_13` gives the equivalence between the Green–Kubo CLT and convergence to zero of the bounded Lipschitz distance between the true law at length `2m` and the scalar renormalisation of the law at length `m`. It also gives the finite-length upper bound by the bounded Lipschitz distance of the joint endpoint law from the product law, using the sum metric, and the resulting sufficient condition for the CLT. The [proof of the scalar criterion](../RenormalisationCLT/Remark413.lean) applies the Gaussian contraction to the endpoint limit laws, with centering and variance secured by the moment bounds.

## Remark 4.14 (`rem:theorem-c-without-mixing`)

[`Remark_4_14`](../RenormalisationCLT/TheoremCWithoutMixing.lean) takes a homeomorphism of a compact metric space, an invariant Borel probability, and a centered continuous observable. It assumes a uniform bound on `∫ |Sₙ f / √n|³` and convergence of `∫ (Sₙ f / √n)²` to `v`. It gives the equivalence of asymptotic independence in the manuscript's bounded Lipschitz distance and weak convergence to Brownian motion with variance parameter `v` on the space of continuous paths starting at zero.

## Consequences in the introduction

Question 1.1 (`q:dolgopyat`) states the quantitative multiple-mixing question and the CLT question. Theorem A and Corollary B give the WIP and the CLT in the settings described above, which address item (2) for smooth invariant measures and for SRB measures.

In Section 1.4.2, estimate (E3) displays independence of two scalar endpoints. The WIP implication of Theorem C assumes independence of the two whole paths. Proposition 6.1 proves the path statement, which also gives the endpoint statement by continuous evaluation at time one. Remark 4.13 gives the CLT from the scalar statement. Both proofs of the WIP in Theorem A use the path statement.

The running-maximum example follows from [`SatisfiesWIP.tendsto_law_running_max`](../RenormalisationCLT/MainResults.lean). The norm of a polygonal path is the largest absolute normalized partial sum at the interpolation times. The continuous mapping theorem sends the WIP to convergence in law of this norm, with limit the uniform norm of the scaled Brownian path.

## Numbered results in the manuscript

The table records the corresponding statement or set of declarations. The scope column records how the Lean hypotheses and conclusions correspond to each result.

| Result and TeX label | Lean declarations | Scope |
| --- | --- | --- |
| Theorem 2.1, Dudley (`thm:dudley`) | [`Theorem_2_1`, `Theorem_2_1_dBL`](../RenormalisationCLT/Section2BL.lean) and [`Theorem_2_1_dBLNormOne`, `dBLNormOne_triangle`, `dBLNormOne_eq_zero_iff`](../RenormalisationCLT/Section2NormOne.lean) | Weak convergence, convergence against bounded Lipschitz functions, and convergence in the bounded Lipschitz distance. The norm conventions are compared by explicit inequalities. |
| Lemma 2.2 (`lem:BL`) | [`Lemma_2_2_a` through `Lemma_2_2_e`](../RenormalisationCLT/Section2BL.lean) | Restriction, the bound by the expected distance of coupled variables, continuity of products, and preservation of weak limits under vanishing distance. The product estimate uses the bounded Lipschitz norm and product metric of the internal development. |
| Lemma 2.3 (`lem:determining`) | [`eq_of_zeroStart_dyadicIncrements`](../RenormalisationCLT/ZeroStartPaths.lean) and [`Lemma_2_3`](../RenormalisationCLT/Cited.lean) | Equality of probabilities on the zero-start space from equality of all dyadic increment laws. The proof reconstructs the dyadic evaluations by partial sums and applies the ambient-space uniqueness theorem. |
| Lemma 2.4 (`lem:derivative`) | [`Lemma_2_4`, `EMSystem.holder_iterate`](../RenormalisationCLT/Section2EM.lean) and [`Manifold.exists_lipschitzWith_of_contMDiff_self`](../RenormalisationCLT/Manifold/RiemannianModel.lean) | Composition and Birkhoff sum estimates in terms of a bundled Lipschitz bound. The displayed constants in the article use the derivative norm of $T$. |
| Lemma 2.5, interpolation (`lem:holdermix`) | [`Manifold.CompactChartCover.expMixingReal_iff_holder`](../RenormalisationCLT/Manifold/HigherOrderMixing.lean), [`ExpMixing.holder_interpolate`](../RenormalisationCLT/Section2Interpolation.lean), and [`EMBound.lipschitz`](../RenormalisationCLT/Section2EM.lean) | Change of positive order via a finite chart cover and preservation of the decay rate when passing from metric Hölder to Lipschitz tests. |
| Lemma 2.6 (`lem:variance`) | [`Lemma_2_6`](../RenormalisationCLT/Section2EM.lean) | Summability over nonnegative times, with $V_f$ written using symmetry as the time-zero term plus twice the positive-time absolute sum. Includes the variance bound and limit. |
| Theorem 2.7, DDKN (`thm:ddkn`) | [`Theorem_2_7`](../RenormalisationCLT/Cited.lean) | $L^2$ coboundary from bounded $L^2$ Birkhoff sums for a measure-preserving measurable equivalence. |
| Proposition 2.8 (`prop:coboundary`) | [`Proposition_2_8`](../RenormalisationCLT/Section2EM.lean) | The Green–Kubo variance vanishes exactly for $L^2$ coboundaries, with equality almost everywhere. |
| Lemma 3.1 (`prop:moments`) | [`Lemma_3_2`](../RenormalisationCLT/Section3.lean) | Includes both stated bounds. The Lean proof derives a tail bound for the sum and then applies a maximal inequality. The manuscript uses a block induction for the maximum. |
| Corollary 3.2 (`cor:moments`) | [`Corollary_3_3`](../RenormalisationCLT/Section3.lean) | Uniform integrability and a uniform upper bound on the normalized fourth moments. |
| Lemmas 4.1 and 4.2 (`lem:concat`, `lem:odd`) | [`Lemma_4_1`, `Lemma_4_1_law`, `Lemma_4_2`](../RenormalisationCLT/Paths.lean) | Concatenation at equal lengths and the odd-length comparison. The Lean signatures package the system and observable as `Standing`. |
| Lemma 4.3 (`lem:increments`) | [`Lemma_4_3`](../RenormalisationCLT/Section6Tight.lean) | Fourth-moment increment bound on the whole time interval. |
| Theorem 4.4, Billingsley (`thm:tightness`) | [`CitedProofs.Theorem_4_4`](../RenormalisationCLT/CitedProofs/TightnessGeneral.lean) | Tight initial laws and a continuous nondecreasing time change. The signature uses the path laws directly. |
| Corollary 4.5 (`cor:tight`) | [`Corollary_4_5`, `Standing.isCompact_closure_range_P`](../RenormalisationCLT/Section6Tight.lean) | Tightness and extraction of subsequences via Mathlib's Prokhorov theorem. |
| Proposition 4.6 (`prop:fixedpoint`) | [`Proposition_4_6`](../RenormalisationCLT/Section6Fixed.lean) | Assumes asymptotic independence. It gives one subsequence for all dyadic levels and the recurrence for the limit laws. |
| Lemma 4.9 (`lem:contraction`) | [`Lemma_4_9_a` through `Lemma_4_9_d`](../RenormalisationCLT/Section6Fourier.lean) | Finiteness and bound for $d_3$, contraction, separation of laws, and the Gaussian fixed point. |
| Theorem 4.10, Billingsley (`thm:billingsley-moments`) | [`Billingsley_Theorem_3_4`, `Billingsley_Theorem_3_5`](../RenormalisationCLT/Cited.lean) | Part (a) has a nonnegative-moment version. For (b), the development proves the first- and second-moment convergence needed in Lemma 4.11 using a uniform fourth-moment bound. The article states (b) using general uniform integrability. |
| Lemma 4.11 (`lem:endpoints`) | [`Lemma_4_11`](../RenormalisationCLT/Section6Ident.lean) | Centering, variance, fourth-moment bound, recursion, and Gaussian identification of the endpoint laws. |
| Lemma 4.12 (`lem:increments-dyadic`) | [`Lemma_4_12`](../RenormalisationCLT/Section6Ident.lean) | Product law of the rescaled dyadic increments at every scale. The internal laws on the ambient path space are required to start at zero almost surely. |
| Remark 4.13 (`rem:clt-criterion`) | [`Remark_4_13`](../RenormalisationCLT/MainResults.lean) | Scalar doubling criterion for the CLT, the adjacent endpoint comparison, and its limiting implication. |
| Remark 4.14 (`rem:theorem-c-without-mixing`) | [`Remark_4_14`](../RenormalisationCLT/TheoremCWithoutMixing.lean) | Path asymptotic independence and the WIP under a uniform third absolute moment bound and a limiting variance. |
| Theorem 5.1, Oseledets (`thm:oseledets`) | [`Pesin.oseledets_lyapunov_nonergodic`](../RenormalisationCLT/Pesin/Oseledets/ManifoldNonergodic.lean) | The measurable spectrum applies to any invariant probability. Invariance of the measurable spectrum is stated almost everywhere in Lean. |
| Theorem 5.4, Pesin (`thm:pesin`) | [`Pesin.pesin_unstable_of_contMDiffReal`](../RenormalisationCLT/Pesin/Unstable/PesinUnstableReal.lean) | Injectively immersed global leaves of real order $1+\beta$, compact nested blocks and the stated backward contraction. In (ii), [`IsEmbeddedDisc`](../RenormalisationCLT/Pesin/Defs/Unstable.lean) asserts compactness of the closed intrinsic ball and that its restricted parametrization is a topological embedding. An identification of this ball with a Euclidean disc is absent from the predicate. |
| Theorem 5.6, effective Maldonado (`thm:maldonado`) | [`Pesin.Maldonado.maldonado_effective_exponential_pieces`](../RenormalisationCLT/Pesin/Maldonado/WholePiecesCouplings.lean) and [`Lemma52Data`](../RenormalisationCLT/Pesin/Maldonado/Lemma52Data.lean) | The input is Lipschitz mixing. For any admissible $a$, the result specializes to the exponential width $e^{-ak}$. It provides an exact measurable partition for $n>n_0$, connected subordinate plaques, and a common constant for the intrinsic diameter and orbit diameter estimates. The (B1) inequalities in Lean use the stronger error $\varepsilon$ and factor $1+\varepsilon$. |
| Proposition 5.7 (`prop:coupling`) | [`Pesin.Maldonado.couple_effective_pieces_same_time`](../RenormalisationCLT/Pesin/Maldonado/WholePiecesCouplings.lean) | Every pair of labels in the partition at time $n$ has a coupling with the prescribed conditional marginals and mass at least $1-224\sqrt{\varepsilon}$ on the event in (34), over $\lfloor\varepsilon n\rfloor\le i\le n$. The ambient product formulation uses marginals carried by their respective plaques. |
| Proposition 6.1 (`prop:independence`) | [`Proposition_6_1`](../RenormalisationCLT/Section5.lean), [`Proposition_6_1_prodSum`](../RenormalisationCLT/Section5ProdSum.lean), and [`Pesin.Maldonado.piecesData_at_effective_time`](../RenormalisationCLT/Pesin/Maldonado/Bridge.lean) | The SRB bridge supplies the geometric input at the same time $m$, with the coupling starting at $\lfloor\varepsilon m\rfloor$. It uses the stronger failure bound $3\varepsilon$. [`Standing.asymptoticallyIndependent_iff_prodSum`](../RenormalisationCLT/MainTheoremC.lean) gives the equivalence with the public product distance. |
| Lemma 7.2, smooth bump functions (`lem:bump`) | [`Lemma_7_2`](../RenormalisationCLT/Section7.lean) and [`Manifold.exists_bump_radius`](../RenormalisationCLT/Manifold/RiemannianModel.lean) | On the manifold, Lean obtains a uniform small radius from charts. The abstract lemma then gives the bump function and the same Hölder bound. |
| Lemma 7.3 (`lem:smallballs`) | [`Lemma_7_3`](../RenormalisationCLT/Section7.lean) | A quantitative bound for the supremum of small-ball masses implies the logarithmic decay asserted in the article. |
| Proposition 7.4 (`prop:positive`) | [`Proposition_7_4`](../RenormalisationCLT/Section7.lean) and [`Manifold.riemannianManifoldModel`](../RenormalisationCLT/Manifold/RiemannianModel.lean) | Existence of a centered smooth observable of positive Green–Kubo variance under mixing and non-atomicity. The Lean proof uses a small-ball argument at one center. |
| Theorem 7.5, DKRH (`thm:dkrh`) | [`hasPositiveExponent_of_expMixing`](../RenormalisationCLT/Section7PositiveExponent.lean) and [`hasPositiveExponent_of_higherOrder_mixing`](../RenormalisationCLT/MainTheoremsHigherOrder.lean) | Positive Lyapunov exponent for non-atomic invariant probabilities. The real differentiability norm is handled by interpolation, and the Lean theorem applies to $C^1$ dynamics. |
| Lemma A.4, Maldonado (`lem:charts`) | [`Pesin.Maldonado.exists_lyapunovCharts`](../RenormalisationCLT/Pesin/Maldonado/Preliminaries.lean) and [the local chart construction](../RenormalisationCLT/Pesin/Maldonado/Proofs/LocalCharts.lean) | Adapted coordinates and chart bounds are obtained using a smooth atlas and a tempered radius. These are the chart estimates used by the formal construction. |
| Lemma A.7 (`lem:app-scales`) | [`Pesin.Maldonado.lemma52_scaleData_of_rate_gaps`, `exists_lemma52_scaleData`](../RenormalisationCLT/Pesin/Maldonado/Proofs/Lemma52Scales.lean) and [`eventually_effective_leaf_width`](../RenormalisationCLT/Pesin/Maldonado/Proofs/Lemma52EffectiveBounds.lean) | The small-order relations are bundled as admissible scale data. The effective width estimate is a separate declaration with the floor time. |

The appendix uses [`LocalLyapunovCharts`, `LyapunovCharts`, `LyapunovCharts.pesinSet` and `boxSet`](../RenormalisationCLT/Pesin/Maldonado/Basic.lean) for the data of Definitions A.1, A.3, A.5 and A.6. The adapted norm of Definition A.2 is represented by [`PesinCharts.lyapNorm`](../RenormalisationCLT/Pesin/Charts/LyapunovNorm.lean). Definitions 5.2 and 5.3 correspond to [the Lyapunov predicates](../RenormalisationCLT/Pesin/Defs/Lyapunov.lean) and [the unstable relation and intrinsic leaf distance](../RenormalisationCLT/Pesin/Defs/Unstable.lean). Definition 5.5 is represented by [`Pesin.IsSubordinate` and `Pesin.MeasurablePartition.condMeasure`](../RenormalisationCLT/Pesin/Defs/SRB.lean). The role of backward contraction and the coupling error described in Remark 6.2 is audited through Proposition 6.1. The ingredients listed in Remark A.8 are indexed below.

## Other cited ingredients used in the proofs

This inventory covers cited ingredients of the formal proofs. Citations in the introduction about related results, counterexamples, and the history of the CLT describe the literature.

| Cited ingredient | Lean declaration and scope |
| --- | --- |
| Birkhoff's ergodic theorem | [`ErgodicTheory.tendsto_birkhoffAverage_ae_integral`](../ErgodicTheory/Ergodic/Birkhoff.lean). The finite-measure conditional-expectation form is also in that module. |
| Billingsley, Theorems 2.6–2.8 and 5.1 | The subsequence criterion and the continuous mapping theorem enter [the limit-law proof](../RenormalisationCLT/Section6Ident.lean). Convergence under products is used in [Proposition 4.6](../RenormalisationCLT/Section6Fixed.lean). Prokhorov's theorem enters [`Standing.isCompact_closure_range_P`](../RenormalisationCLT/Section6Tight.lean). The underlying weak-convergence results are imported from Mathlib. |
| Donsker's principle in the introduction | The contraction and Gaussian fixed-point calculation are proved in [Lemma 4.9](../RenormalisationCLT/Section6Fourier.lean). The i.i.d. illustration in the introduction is a separate setting from Theorems A and C. |
| Brownian finite-dimensional laws, scaling and independence | [`IsBrownianLaw`](../RenormalisationCLT/Basic.lean), [`IsBrownianLaw.unique`](../RenormalisationCLT/Section6Ident.lean), and [the proof of Theorem C](../RenormalisationCLT/MainTheoremC.lean) use Mathlib's Brownian projective laws. |
| Taylor estimate, characteristic-function uniqueness, and Gaussian stability used in Lemma 4.9 | [`Lemma_4_9_a`, `Lemma_4_9_c`, `Lemma_4_9_d`](../RenormalisationCLT/Section6Fourier.lean). The contraction estimate used from Ott is part (b). The contraction identifies fixed points among centered laws with a finite third moment. |
| Rokhlin disintegration | [`Pesin.MeasurablePartition.condMeasure`](../RenormalisationCLT/Pesin/Defs/SRB.lean) uses Mathlib's conditional kernel. The project proves reconstruction by integration and support on the partition atom almost everywhere. |
| Ledrappier–Young, SRB conditional densities and passage between subordinate partitions | [`Pesin.Maldonado.srb_ledrappierYoung_reference`](../RenormalisationCLT/Pesin/Maldonado/Proofs/SRBDensity.lean), [the subordinate partition transfer results](../RenormalisationCLT/Pesin/Maldonado/Proofs/SRBDensitySubordinateTransfer.lean), and [`srb_condMeasure_approx`](../RenormalisationCLT/Pesin/Maldonado/Proofs/SRBDensityJuHol.lean). The transfer results state compatibility under their positive-dimensional leaf and intrinsic-neighbourhood hypotheses. |
| Pesin absolute continuity used in Corollary B | [`Pesin.isSRB_of_absolutelyContinuous_restrict_reference`](../RenormalisationCLT/Pesin/VolumeConditionals.lean) and [the subordinate partition and reference-volume construction in the proof of Corollary B](../RenormalisationCLT/MainTheoremsCorollaryB.lean). The conclusion used here is absolute continuity of the unstable conditionals for the volume-absolutely-continuous invariant probability. |
| Maldonado, Theorem 2.7 and Lemma 2.8 | [`tendsto_measure_pesinSet`, `unstable_manifold_theorem`, `unstable_contraction`](../RenormalisationCLT/Pesin/Maldonado/ChartLemmas.lean) and [`exists_lyapunovCharts`](../RenormalisationCLT/Pesin/Maldonado/Preliminaries.lean). These establish the regular-set, local graph and contraction estimates used in the appendix. |
| Maldonado, Lemma 3.1 | [`exists_goodBoxes`](../RenormalisationCLT/Pesin/Maldonado/GoodBoxes.lean), [`exists_srbGoodBoxes`](../RenormalisationCLT/Pesin/Maldonado/Proofs/GoodBoxesSRB.lean), and [`goodBoxes_mixing`](../RenormalisationCLT/Pesin/Maldonado/Proofs/GoodBoxesMixing.lean). The formal construction uses admissible widths and compatible charts, and provides the plaque data and estimates used in the appendix. |
| Maldonado, Proposition 4.1 | [`exists_fakeCSFoliation`](../RenormalisationCLT/Pesin/Maldonado/FakeCS.lean) and [the selected foliation construction](../RenormalisationCLT/Pesin/Maldonado/Proofs/FakeCSSelectedFoliation.lean). These prove the selection, holonomy and finite-time orbit estimates for the supplied box data. |
| Maldonado, Lemma 5.1 | [`maldonado_lemma51`](../RenormalisationCLT/Pesin/Maldonado/Lemma52.lean). It takes the good-box disintegrations, compatible charts and scale conditions, and gives the unstable pieces and conditional mass comparison. |
| Maldonado, Lemma 5.2 and the mass comparisons (5.25)–(5.35) | [The small equal-mass refinements](../RenormalisationCLT/Pesin/Maldonado/Proofs/Lemma52Refinement.lean), [the mass comparison](../RenormalisationCLT/Pesin/Maldonado/Proofs/Lemma52B1.lean), [the exponential orbit estimates](../RenormalisationCLT/Pesin/Maldonado/Proofs/Lemma52EffectiveBounds.lean), and [the effective assembly](../RenormalisationCLT/Pesin/Maldonado/Lemma52Subordinate.lean). |
| DKRH, Lemma 3.1 and the derivative-growth argument behind Proposition 1.3 | [`exists_macroscopic_ball_image`](../RenormalisationCLT/Section7Expansion.lean) and [`mean_block_growth_lower`](../RenormalisationCLT/Section7BlockGrowth.lean), combined in Theorem 7.5. |

## Kernel axiom audit

Run `lake --wfail lean Audit.lean` from the project root. [Audit.lean](../Audit.lean) prints the axiom dependencies for the main results and principal supporting declarations. Its final command visits the imported declarations of both local libraries, `RenormalisationCLT` and `ErgodicTheory`, and verifies that every Lean source module in those directories is loaded. This includes cited results, abstract variants and auxiliary results beyond the named checks. Lean computes transitive axiom dependencies, including dependencies reached through Mathlib.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. An unexpected dependency, including `sorryAx`, causes the command to fail and reports the affected declaration. The statement comparisons above record the mathematical scope of those checked proofs.
