# Maldonado blueprint (Section 5.2 of the paper)

Formal blueprint of the part of the proof that uses

* Amadeus Maldonado, *Exponential mixing implies Bernoulli for SRB measures*, arXiv:2504.04044v2
  (the "source"; references below use the **LaTeX labels** of `EMBSRBv2.tex`, with the paper's
  numbering where the paper cites it), and
* the paper `main_new.tex`, Section 5.2: Theorem 5.6 (= source Lemma 5.2), Proposition 5.7,
  Proposition 5.8.

The build target is `RenormalisationCLT.Pesin.Maldonado.All`. The chart estimates,
the SRB density formula, the good-box construction, the fake center-stable
foliation and the effective equidistribution lemmas feed the matched couplings.
The Riemannian endpoints `Theorem_A_Riemannian` and `Corollary_B_Riemannian`
have been checked with `#print axioms`, which reports `propext`,
`Classical.choice` and `Quot.sound`.

Theorem 5.4 is proved in `Pesin/Unstable/PesinTheorem.lean`. Its stronger form supplies
uniform lifts of paths on the unstable leaves. The bridge uses these lifts and the affine
charts retained by d2 when applying the intrinsic radius bound of a13.
`Pesin/Unstable/PesinUnstableReal.lean` gives the full real regularity of the
leaf parametrizations and of the disks on the compact Pesin blocks.

## Files

| file | content |
|---|---|
| `Basic.lean` | Definitions only: `Coord`, `ApproxMul` (`∼_a`), `SmallO` (`≪`), boxes, `∂_l`, `IsC1Hol`, mostly horizontal/vertical graphs, `projJac`, `HolonomyJacClose`/`HolonomyJacBound` (F2), `CSGraphFoliation`, **`LyapunovCharts`** (+ `pesinSet`, `fwd`, `bwd`, `chartUnstable`, `localUnstable`, `fakeLeaf`) |
| `ChartLemmas.lean` | (a1)–(a11): chart-level Pesin theory, for any `C : LyapunovCharts` (`M` only a metric space) |
| `Preliminaries.lean` | (a12), (a13), and (a15), with the local-to-global unstable inclusion and the Lipschitz mixing reduction |
| `Proofs/SRBDensity.lean` | (a14), with a measurable plaque index and a saturated restriction set |
| `GoodBoxes.lean` | (b1) Lemma 3.1 `goodbox` with (P1)–(P8) (`IsGoodBoxFamily`, `BoxFamily.P8`) |
| `Proofs/GoodBoxesMixing.lean` | (b2) Mixing of good boxes, using quantitative openness of Riemannian charts |
| `FakeCS.lean` | (c1) Proposition 4.1 `fakecsconstruction` with (F1)–(F3); `deltaOf ε = ε^{100^{100}}` |
| `Lemma52.lean` | (d1) Lemma 5.1 `MainLemma`; (d2) **effective form of Maldonado’s Lemma 5.2** (`Lemma52Data`) |
| `Lemma52Connected.lean` | (d2) Whole plaques with the path connectedness in (U2) |
| `Lemma52IntrinsicWhole.lean` | Exact measurable fibers with Pesin anchors and intrinsic diameter bounds |
| `Lemma52Subordinate.lean` | Intrinsic path connectedness and neighborhoods in the whole plaques |
| `Lemma52AnyEpsilon.lean` | Maldonado’s qualitative estimate for every positive tolerance, with the exact intermediate time and whole subordinate plaques |
| `Coupling.lean` | `exists_coupling_of_matched` (**proved**), the core of the proof of Proposition 5.8 |
| `Bridge.lean` | (e) Props. 4.7/4.8 (`piecesData_of_lemma52`), `exists_srbMeasure_of_pesinData`, `Pesin.exists_srbMeasure` |
| `WholePiecesCouplings.lean` | Props. 5.7–5.8 for the same exact measurable partition, using its whole connected pieces |
| `Proofs/UnstableHolonomyGlobalPartition.lean` | Absolutely continuous conditionals on a subordinate unstable partition for an absolutely continuous ambient probability |

## Bridge to Theorem A

`MainTheoremsRiemannian.lean` imports `Maldonado.Bridge`. In that module,
`Pesin.exists_srbMeasure` uses `pesin_unstable`,
`exists_pesinData_of_compact_blocks`, and
`Maldonado.exists_srbMeasure_of_pesinData`. The latter uses d2, a13, a15, the
Lipschitz mixing reduction, and non-atomicity of the leaf conditionals.

`MainTheoremsCorollaryB.lean` derives those absolutely continuous
conditionals from ambient absolute continuity. Compact product windows
from `Proofs/UnstableHolonomyGoodBoxesExistence.lean` supply the local
disintegrations, and `Proofs/UnstableHolonomyGlobalPartition.lean` glues
them into one subordinate partition on a set of full measure.

### Parameter choices in `exists_srbMeasure_of_pesinData` (proof of Proposition 5.7)

The choices are those of the paper:

* `β₀ = c`, the (EM) rate, which is also the Lipschitz rate by `emBound_one_of_emBound`;
* `b = β₀/(4d+2)`;
* `q₀ = min(1/2, δ₁, ε₁, b/3)`, where `δ₁` comes from (a13) and `ε₁` from (d2). With this,
  `δ + 2√δ ≤ 3q < b`, using `√δ = q^N ≤ q` for `N = 100^{100}`;
* `ε = q²`, `δ = ε^N`, `a = (δ + 2√δ + b)/2`, `ξ_k = e^{-ak}`;
* `n = ⌊m/q⌋ ≥ m` and `n' = ⌊q²n⌋ ≤ ⌊qm⌋`;
* `ω(q) = 3q²`, `c_q = δ`, `C_q = C_B`;
* `r_{q,m} = (|Θ|+1)(|Λ|+1) ξ_{n'}`;
* `m₀(q)` is chosen so that `n > n₀` and `(|Λ|+1)ξ_{n'} ≤ ρ₀`.

The pieces lie in `G`, a measurable conull set on which `L x` is the unstable leaf. Then (U2) and
(a13) give `piece ⊆ W^u_{r_{q,m}}(x)`, the intrinsic ball, for every `x` in the piece.

### The coupling in Proposition 5.8

The paper uses non-atomicity to cut subsets of mass exactly `μ(B_j)/(1+ε)`.
`exists_coupling_of_matched` instead takes
`Q = ∑_j a_j · μ_W[|A_j] ⊗ μ_{W'}[|A_j] + R⁻¹ · ρ ⊗ ρ'`, where:

* `A_j = T^{-n'}B_j`;
* `a_j = μ(B_j)/(1+ε)`;
* `ρ, ρ'` are the remainders, each of mass `R = 1 - ∑ a_j`.

The estimate is the same, `Q(bad) ≤ 1 - ∑ a_j ≤ 3ε/(1+ε) ≤ ω(q)`, and **no non-atomicity is
needed**.

## Modelling conventions (read before proving)

1. **Lyapunov charts** (`LyapunovCharts`) collect the estimates needed for the
   subsequent chart arguments. The fields are Lemma `LyapCharts` (1)–(5), (L3), `(SlowExp)`,
   `‖D₀f̃‖ ≤ K` ([ExpMix] (A.1)), block-diagonality of `D₀f̃_x`, and Lemma `changecoordinates`
   (`changeCoord`). The extended maps `f̃_x` (linear outside `𝒩_{2𝔯}`) are global
   homeomorphisms (`fext`).

   The geometric producer `exists_affineLyapunovCharts_of_smallestPositiveExponent` returns
   `HasAffineCharts`, `HasFullHolderCharts` and `HasCoherentAffineCharts` for one common system.
   The a4 graph comparison consumes coherent affine charts. The a13 intrinsic radius comparison
   consumes affine charts and a parametrization with uniform path lifts. Retain the relevant chart
   witnesses when constructing the data for later applications.

   (d1), (d2) and (c1) take a chart system at precision `δ = ε^{100^{100}}`. (d2) produces its
   own chart system existentially.
2. **Jacobians** (holonomies, `UsefulJac`) are measured in the unstable coordinate
   (`HolonomyJacClose`, `projJac`, which is `|det(π^u ∘ A ∘ (id, L))|`). For slopes `≤ A` this
   differs from the induced Euclidean volume by a density in `[1, (1+A²)^{u/2}]`. So the
   source's `∼_{1+ε}` statements hold with `ε` replaced by `O(ε)`, once `A = A(ε)` is small. (F2)
   is stated in integrated form: for every measurable set of base points, the Lebesgue measure
   of its holonomy image is `∼_{1+ε}` its own.
3. `x ∼_a y` is non-strict (`x ≤ a y ∧ y ≤ a x`, on `ℝ≥0∞`). `Coord = ℝ^u × ℝ^{cs}` carries the
   max of the two Euclidean norms. `chartCube c r` uses the coordinate half-width
   `r / √(dim+1)`, so the rectangle lies in the product of the Euclidean balls of the announced radii.
4. The volume `m` in (P8), and `m^u` in (a14), are Hausdorff measures `μH[d]` and `μH[u]`.
   `ImmersedLeaf.volume` uses the same convention.
5. Some parts of the source are not recorded:
   * (U2), lower half: no statement records that a piece has size `≥ ξ/(1+ε)`, because it is
     unused;
   * (F1): the leaves are only stated to be *contained* in mostly vertical graphs;
   * (P1) and (P7): two facts left implicit in the source are recorded explicitly — the box lies
     in the chart domain, and two plaques are equal or disjoint.

## Dependency graph

```mermaid
graph TD
  a12[a12 exists_lyapunovCharts] --> d2
  a1[a1 tendsto_measure_pesinSet] --> b1
  a2[a2 unstable_manifold_theorem] --> a3[a3 unstable_contraction]
  a2 --> a4[a4 unstable_graph_in_chart]
  a5[a5 graph_change_coord] --> a4
  a2 --> a13[a13 localUnstable_subset_leafBall]
  a6[a6 graph_transform_cs] --> a7[a7 fakeLeaf_graph]
  a2 --> a9[a9 subexp_fakeLeaf]
  a7 --> a9
  a8[a8 subexp_chart] --> a9
  a6 --> a10[a10 useful_jac]
  a3 --> a14[a14 srb_condMeasure_approx]
  a4 --> b1[b1 exists_goodBoxes]
  a5 --> b1
  a14 --> b1
  b1 -. boxes .-> b2[b2 goodBoxes_mixing]
  b2 --> c1[c1 exists_fakeCSFoliation]
  a4 --> c1
  a7 --> c1
  a9 --> c1
  a10 --> c1
  b1 --> d1[d1 maldonado_lemma51]
  b2 --> d1
  a11[a11 appendix_lemma] --> d1
  a14 --> d1
  d1 --> d2[d2 maldonado_lemma52_effective]
  b1 --> d2
  c1 --> d2
  a11 --> d2
  a14 --> d2
  a2 --> d2
  d2 --> E[e exists_srbMeasure_of_pesinData PROVED]
  a13 --> E
  a15[a15 ae_dim_pos_of_unstableLeaf] --> E
  E --> B[Pesin.exists_srbMeasure]
  P[pesin_unstable] --> B
```

## Statements and dependencies

Difficulty scale:

* **E** — easy, under 100 lines;
* **M** — medium, a few hundred lines;
* **H** — hard, substantial new infrastructure;
* **VH** — very hard, a major development.

"Deps" lists the earlier blueprint statements the proof should use. Field names refer to
`LyapunovCharts`.

### (a) Pesin preliminaries — `ChartLemmas.lean` (metric-space level)

| id | Lean name | source | statement | deps | diff. |
|---|---|---|---|---|---|
| a1 | `tendsto_measure_pesinSet` | after `pesinset` | `μ(𝒫_τ) → 1` | fields `rad_pos`, `measure_reg_compl`, `measurable_rad` | E |
| a2 | `unstable_manifold_theorem` | Thm `unstable` (= [ExpMix] L. 2.8) | `W̃^u(x)` is the graph of `η^u_x`: `η(0)=0`, `Dη(0)=0`, `C^{1+α₄}`; backward contraction at rate `e^{-λn/2}` | `PesinCore.DominatedSystem.exists_unstable_graphs` (Core) on the system `n ↦ f̃_{T^n x}`; fields (4)–(5); Hölder regularity of the graph is the extra work | M–H |
| a3 | `unstable_contraction` | eq. `UnstableContraction` (paper's "(2.13)") | `d(f^{-n}x, f^{-n}y) ≤ 𝔯(x)⁻² e^{-λn/2} d(x,y)` on the inner disc | a2, `chart_fext_symm`, `le_rad_apply`, `dist_chart_le` | M |
| a4 | `unstable_graph_in_chart` | Lemma `unstablegraph` | `h_x⁻¹W^u(y)` is a graph over `𝒩^u_{τ/2}`, with Hölder dependence of the tangent planes | a2, a5, `changeCoord` | H |
| a5 | `graph_change_coord` | Cor. `graphid` | graph transform under `h_q⁻¹ ∘ h_p` | `changeCoord` | M |
| a6 | `graph_transform_cs` | Lemma `lemmaA5` ([ExpMix] A.5) | inverse graph transform of `D_zf̃_x` contracts slopes | fields `lin_*`, `holder_fderiv`, `lipschitz_pert` | M |
| a7 | `fakeLeaf_graph` | Lemma `fakecs` ([ExpMix] 2.6) | fake cs-leaves are graphs, slope `≤ 2δ/(1-e^{-λ+√δ}) + e^{(-λ+√δ)n}κ` | a6 (induction on `n`) | M |
| a8 | `subexp_chart` | Lemma `subexpchart` ([ExpMix] A.6) | `|f̃z₁-f̃z₂| ≤ 2K|Δu| + e^{2δ}|Δcs|`; `≤ e^{√δ}|Δ|` in the cs-cone | fields `lin_*`, `norm_lin_le`, `lipschitz_pert` | E |
| a9 | `subexp_fakeLeaf` | Lemma `subexpM`, eqs. `fcommute`, `subexpM2` | fake leaves stay in the chart domains up to time `n` and grow like `τ⁻² e^{2√δk}`; source of (F3) | a2, a7, a8, `rad_apply_le`, `dist_chart_le` | M–H |
| a10 | `useful_jac` | Lemma `UsefulJac` | log-Jacobian distortion of `f̃^{(n)}` along horizontal planes (projected Jacobian) | a6 and the determinant perturbation bound, with the dimension explicit | H |
| a11 | `appendix_lemma` | Lemma `AppendixLemma` | Markov: pieces with `κ_w(A) ≤ ε` cover `≥ 1 - ε_B - ε_A/ε` | none (measure theory) | E |

### (a) Pesin preliminaries — `Preliminaries.lean` (manifold level)

| id | Lean name | source | statement | deps | diff. |
|---|---|---|---|---|---|
| a12 | `exists_lyapunovCharts` | Def. `regular`, Thm 2.2 of [ExpMix], Lemma `LyapCharts`, `(SlowExp)`, Lemma `changecoordinates` | existence of `LyapunovCharts` at every small `δ`, with `du ≥ 1` and `du + ds = dim M` | Oseledets splitting, tempered Lyapunov norms, Hölder adapted frames, and affine rescalings of a finite smooth atlas | VH |
| a13 | `localUnstable_subset_leafBall` | paper, proof of Proposition 5.7 (`Θ_q`) | `W^u_ρ(z) ⊆ W^u_{Θρ}(y)` in the assembled leaf for sufficiently small `ρ` | a2, a3, affine charts and the path lifts from Theorem 5.4 | proved |
| a14 | `srb_condMeasure_approx` | Lemma `SRBdensityHol` (and `SRBdensity` = LY (6.1), Lemma `JuHol`, Cor. `JacHolderCor`) | for plaque disintegrations: `κ_w(A) ∼_{1+ε} m^u(A∩W)/m^u(W)` | a3, Ledrappier–Young (independence of the partition, density formula), log-Hölder `J^u` | VH |
| a15 | `ae_dim_pos_of_unstableLeaf` | paragraph after Def. 4.5 of the paper | `0 < dim L x` a.e. (used for non-atomicity via `nullSingletons_of_leaf_conditionals`) | Pesin's unstable manifold theorem at regular points; a12 and the chart-level unstable manifold theorem | M–H |

### (b) Good boxes — `GoodBoxes.lean`

| id | Lean name | source | statement | deps | diff. |
|---|---|---|---|---|---|
| b1 | `exists_goodBoxes` | Lemma 3.1 `goodbox`, Sections 3.1–3.3 (D-nice partitions, Lemma `Dnicelemma`, shifting trick Lemma `shift`, Steps 1–4, verification of (P1)–(P8)) | for `ξ^{1+β} ≪ l ≪ r ≪ ξ` and `n` large there are boxes with (P1)–(P7) (`IsGoodBoxFamily`) and (P8) (`BoxFamily.P8`) | a1, a4, a5, a14; coarea formula for second half of (P8) | VH |
| b2 | `goodBoxes_mixing` | Prop. `mixtubes` (Sec. 3.4) | `μ(C_j ∩ f^{-n}C̄_i) ∼_{1+ε} μ(C_j)μ(C̄_i)` if `e^{-β₀n} ≪ ξ^{2d}ξ̄^{2d}l l̄` | uses only (P1), (P2), (P4) of good families, (EM) Lipschitz, no atoms; Lipschitz cut-offs with constant `2τ⁻¹/l` | M |

### (c) Fake centre-stable foliations — `FakeCS.lean`

| id | Lean name | source | statement | deps | diff. |
|---|---|---|---|---|---|
| c1 | `exists_fakeCSFoliation` | Prop. 4.1 `fakecsconstruction`, Section 4 | `J'_n`, `I_n(j)` (`primesize`), unions of components `G_l` of measure `≥ (1-ε²)μ(C_j)`, leaves `f^{-n}(𝓕̄_i(f^nx)) ∩ G_l` with (F1) (`(α₃, K_f δ)`-mostly vertical), (F2) (`HolonomyJacBound` with `A(ε,τ)`), (F3) (`τ⁻² e^{2√δk}`) | b2, a4, a7, a9, a10 | VH |

### (d) Lemmas 5.1 and 5.2 — `Lemma52.lean`

| id | Lean name | source | statement | deps | diff. |
|---|---|---|---|---|---|
| d1 | `maldonado_lemma51` | Lemma 5.1 `MainLemma` (Sec. 5.1), scales `scaleslemma` | unstable pieces of size `∼ξ_n` (`UnstablePieces`) with (U1)–(U3) and (E1) for any good boxes `C̄_i` | b1, b2, a11, a14 | VH |
| d2 | `maldonado_lemma52_effective` | Maldonado’s Lemma 5.2 and the effective bounds of Theorem 5.6 | `Lemma52Data`: (U1); (U2) as `piece ⊆ W^u_{Λξ_{n'}}(z)`, `z ∈ 𝒫_τ`; Rokhlin disintegration; `K ⊆ G`; (B1); **sharp (B2)** `d(T^ky, T^ky') ≤ C_B e^{-δn}`, `C_B = 2τ⁻²+1 ≥ 0` | d1, b1, c1, a11, a14, a2, a9/(F3); refinement of `B̂_{l,j}` to diameter `q²L^{-2n}`, keeping the covering condition (paper's (5.25)); estimates (5.26)–(5.35) of the source | H (given d1, b1, c1) |

## Suggested distribution

The following groups are independent once the definitions in `Basic.lean` are frozen:

1. **Chart analysis**: a8, a6 → a7 → a9; a2 → a3; a5 → a4 (a2 reuses `Pesin/Core`).
2. **Jacobians**: a10.
3. **Measure theory**: a1, a11, b2.
4. **Manifold Pesin theory**: a12 builds the charts and a15 uses them for a.e. positive unstable dimension. The intrinsic-ball comparison in a13 uses global unstable leaves.
5. **SRB densities**: a14.
6. **Boxes / foliations / equidistribution**: b1 → c1 → d1 → d2. These are the long
   combinatorial–measure-theoretic arguments of the source's Sections 3–5. Their statements are
   fixed, so they can be proved in parallel against them.

If a statement turns out to be false as formalised (e.g. a missing hypothesis), fix it in place
and re-check its users:

* the proved file `Bridge.lean` consumes only d2, a13 and a15;
* the other statements are consumed only in sorried proofs, so weakening their conclusions or
  strengthening their hypotheses is safe for the build. They must still be strong enough for
  the downstream proofs.
