import RenormalisationCLT.Pesin.Maldonado.Preliminaries

/-!
# Good box families and their geometric properties

A good box is `C_i = h_{z_i}(Ĉ_i)`, `Ĉ_i = 𝒩_{(ξ,r)}(c_i)`, with reference point `z_i ∈ 𝒫_τ`.
`IsGoodBoxFamily` records (P1)–(P7) and `BoxFamily.P8` the approximate product structure (P8)
(for SRB measures, w.r.t. any family of centre-stable leaves satisfying (F1)–(F2)).
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe v

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}

/-- A finite family of boxes, given by reference points `z i` and centres `c i` (in the chart
at `z i`); the radii `(ξ, r)` are common to the family. -/
structure BoxFamily (M : Type*) (du ds : ℕ) where
  N : ℕ
  z : Fin N → M
  c : Fin N → Coord du ds
  centerCore : Fin N → Set M

namespace BoxFamily

variable {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)
  (B : BoxFamily M du ds) (ξ r l τ : ℝ)

/-- `Ĉ_i = 𝒩_{(ξ,r)}(c_i)`. -/
def hat (i : Fin B.N) : Set (Coord du ds) := boxSet (B.c i) ξ r

/-- `C_i = h_{z_i}(Ĉ_i)`. -/
def box (i : Fin B.N) : Set M := C.chart (B.z i) '' B.hat ξ r i

/-- `h_{z_i}(Ĉ_i ∖ ∂_l Ĉ_i) ∩ 𝒫_τ`: the admissible centres of unstable plaques. -/
def goodCenters (i : Fin B.N) : Set M :=
  C.chart (B.z i) '' (B.hat ξ r i \ boundaryLayer (B.hat ξ r i) l) ∩ C.pesinSet τ

/-- The compact family of centers chosen for the measurable union of plaques. -/
def plaqueCenters (i : Fin B.N) : Set M :=
  B.goodCenters C ξ r l τ i ∩ B.centerCore i

/-- The plaque `W^u_τ(z) ∩ C_i`. -/
def plaqueOf (i : Fin B.N) (z : M) : Set M := C.localUnstable z τ ∩ B.box C ξ r i

/-- `T^{cs}_i = h_{z_i}((c_i + ℝ^{cs}) ∩ Ĉ_i)`. -/
def csTransversal (i : Fin B.N) : Set M :=
  C.chart (B.z i) '' {p | p ∈ B.hat ξ r i ∧ p.1 = (B.c i).1}

/-- `T_i = T^{cs}_i ∩ ⋃_{z} W^u_τ(z)`. -/
def transversal (i : Fin B.N) : Set M :=
  B.csTransversal C ξ r i ∩ ⋃ z ∈ B.plaqueCenters C ξ r l τ i, C.localUnstable z τ

/-- `T̃_i = ⋃_{x ∈ T_i} W_i(x)`: the union of the plaques meeting the transversal. -/
def plaqueUnion (i : Fin B.N) : Set M :=
  ⋃ z ∈ B.plaqueCenters C ξ r l τ i,
    ⋃ (_ : (B.plaqueOf C ξ r τ i z ∩ B.csTransversal C ξ r i).Nonempty), B.plaqueOf C ξ r τ i z

/-- The vertical (centre-stable) leaf `h_{z_i}(ℝ^{cs})` of `C_i` through `y` (empty if
`y ∉ C_i`): the foliation `𝓕̄^{cs}_i` of Proposition `fakecsconstruction`. -/
def vertLeaf (i : Fin B.N) (y : M) : Set M :=
  {y' | y ∈ B.box C ξ r i ∧ y' ∈ B.box C ξ r i ∧
    ((C.chart (B.z i)).symm y').1 = ((C.chart (B.z i)).symm y).1}

/-- The leaves of a family `𝓛` of subsets of `C_i`, read in the chart at `z_i`. -/
def inChart (i : Fin B.N) (𝓛 : Set (Set M)) : Set (Set (Coord du ds)) :=
  (fun L => (C.chart (B.z i)).symm '' L) '' 𝓛

/-- **(P8)** of Lemma `goodbox`.  For every disintegration `(ν, κ)` of `μ` along the plaques
`W_i(x)` (indexed by `Ξ`, plaque `plaqueOf (idx w) (ctr w)`), every box `i`, every family `𝓛`
of leaves in `C_i` satisfying (F1) (`(γ,1)`-mostly vertical) and (F2) (holonomy Jacobians with
constant `Ã`), and every measurable `𝓛`-saturated `A ⊆ C_i`: for `ν`-a.e. plaque of `C_i`,
`μ(A ∩ T̃_i)/μ(T̃_i) ∼_{1+ε} μ_W(A)` and `m(A)/m(C_i) ∼_{1+ε} μ_W(A)`, `m = μH[d]`. -/
def P8 [BorelSpace M] (γ Ã ε : ℝ) (d : ℕ) : Prop :=
  ∀ (Ξ : Type v) [MeasurableSpace Ξ] (idx : Ξ → Fin B.N) (ctr : Ξ → M) (ν : Measure Ξ)
    (κ : Kernel Ξ M), IsMarkovKernel κ →
    (∀ w, ctr w ∈ B.plaqueCenters C ξ r l τ (idx w) ∧
      (B.plaqueOf C ξ r τ (idx w) (ctr w) ∩ B.csTransversal C ξ r (idx w)).Nonempty) →
    Pairwise (Function.onFun Disjoint fun w => B.plaqueOf C ξ r τ (idx w) (ctr w)) →
    (∀ w, ∀ᵐ y ∂(κ w), y ∈ B.plaqueOf C ξ r τ (idx w) (ctr w)) →
    (∀ S, MeasurableSet S → μ (S ∩ ⋃ i, B.plaqueUnion C ξ r l τ i) = ∫⁻ w, κ w S ∂ν) →
    ∀ i, ∀ 𝓛 : Set (Set M),
      (∀ L ∈ 𝓛, L ⊆ B.box C ξ r i ∧
        IsMostlyVertical γ 1 (B.c i) ξ r ((C.chart (B.z i)).symm '' L)) →
      HolonomyJacBound (B.inChart C i 𝓛) γ Ã ε (B.c i) ξ r →
      ∀ A ⊆ B.box C ξ r i, MeasurableSet A → (∃ 𝓛' ⊆ 𝓛, A = ⋃₀ 𝓛') →
        ∀ᵐ w ∂ν, idx w = i →
          ApproxMul (1 + ε) (μ (A ∩ B.plaqueUnion C ξ r l τ i) / μ (B.plaqueUnion C ξ r l τ i))
              (κ w A) ∧
          ApproxMul (1 + ε) (μH[(d : ℝ)] A / μH[(d : ℝ)] (B.box C ξ r i)) (κ w A)

end BoxFamily

open BoxFamily in
/-- **Properties (P1)–(P7)** of Lemma `goodbox` for the family `B` with radii `(ξ, r)`, boundary
layer `l`, Pesin parameter `τ`, accuracy `ε`, mass constant `D` and Hölder exponent `γ`.
(P1) also records that `Ĉ_i` lies in the chart domain, and (P7) that the plaques `W_i(x)` are
well defined (two plaques of the same box coincide or are disjoint), both implicit in the
source. -/
structure IsGoodBoxFamily {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds) (τ ε D γ l r ξ : ℝ) (B : BoxFamily M du ds) : Prop where
  center_mem : ∀ i, B.z i ∈ C.pesinSet τ
  norm_c_lt : ∀ i, ‖B.c i‖ < 2 * τ⁻¹ ^ 2 * ξ
  hat_subset : ∀ i, B.hat ξ r i ⊆ ball 0 (C.rad (B.z i))
  disjoint : Pairwise (Function.onFun Disjoint (B.box C ξ r))
  measurableSet_box : ∀ i, MeasurableSet (B.box C ξ r i)
  /-- (P2) -/
  mass : ∀ i, ENNReal.ofReal (D * ξ ^ (2 * (du + ds))) ≤ μ (B.box C ξ r i)
  /-- (P3) -/
  cover : ENNReal.ofReal (1 - ε) < ∑ i, μ (B.box C ξ r i)
  /-- (P4) -/
  boundary : ∀ i, μ (C.chart (B.z i) '' boundaryLayer (B.hat ξ r i) l) ≤
    ENNReal.ofReal ε * μ (B.box C ξ r i)
  /-- (P5) -/
  pesin : ∀ i, μ (B.box C ξ r i ∩ (C.pesinSet τ)ᶜ) ≤ ENNReal.ofReal ε * μ (B.box C ξ r i)
  centerCore_compact : ∀ i, IsCompact (B.centerCore i)
  centerCore_subset : ∀ i, B.centerCore i ⊆ B.goodCenters C ξ r l τ i
  /-- (P6) -/
  plaque_graph : ∀ i, ∀ z ∈ B.goodCenters C ξ r l τ i, ∃ A : ℝ, ∃ η : Eu du → Eu ds,
    IsC1Hol γ A η ∧ (∀ a ∈ chartCube (B.c i).1 ξ, η a ∈ chartCube (B.c i).2 r) ∧
    (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i z = hGraph (B.c i) ξ η
  /-- (P7), well-definedness of `W_i(x)` -/
  plaque_eq_or_disjoint : ∀ i, ∀ z ∈ B.goodCenters C ξ r l τ i,
    ∀ z' ∈ B.goodCenters C ξ r l τ i,
      B.plaqueOf C ξ r τ i z = B.plaqueOf C ξ r τ i z' ∨
        Disjoint (B.plaqueOf C ξ r τ i z) (B.plaqueOf C ξ r τ i z')
  /-- (P7) -/
  plaques_cover : ∀ i, μ (B.box C ξ r i ∩ (B.plaqueUnion C ξ r l τ i)ᶜ) ≤
    ENNReal.ofReal ε * μ (B.box C ξ r i)

end RenormalisationCLT.Pesin.Maldonado
