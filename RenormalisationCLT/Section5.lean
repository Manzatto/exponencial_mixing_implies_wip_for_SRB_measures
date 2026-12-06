import RenormalisationCLT.Paths
import RenormalisationCLT.Section3

/-!
# Section 5: asymptotic independence of the past and the future

Proposition 5.1.  The SRB property enters only through `SRBInput`, that is, through
Theorem 4.4 (iii) and Propositions 4.7–4.8 (Remark 5.2).  On `𝒞⁰ × 𝒞⁰` the bounded Lipschitz
distance is taken with respect to Mathlib's max metric; this gives a (slightly weaker) statement
which suffices for Proposition 6.6.

Organisation of the proof.  Instead of the conditional measure `μ_G` of the paper we work with the
sub-probability `∫_{G} μ_W dζ(W)`, see `Section5.core_independence`, which contains Steps 3–5 in
an abstract form (a measure `μ` disintegrated over pieces by a Markov kernel).  The deletion of the
first `b` increments of the future path (Step 2) is done with the polygonal path of a modified
observable on the skew product `M × ℕ` (`Section5.futureCut`), so that the estimate (2.4) of
`dist_polygonal_le` applies directly.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

namespace Section5

section Core

variable {M Ξ : Type*} [MeasurableSpace M] [MeasurableSpace Ξ]

lemma integrable_of_abs_le' {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {φ : X → ℝ} (hφ : StronglyMeasurable φ) {c : ℝ} (hc : ∀ x, |φ x| ≤ c) : Integrable φ ν :=
  Integrable.of_bound hφ.aestronglyMeasurable c (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hc x)

lemma abs_integral_le_of_abs_le' {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {φ : X → ℝ} {c : ℝ} (hc : ∀ᵐ x ∂ν, |φ x| ≤ c) :
    |∫ x, φ x ∂ν| ≤ c * ν.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := φ) (C := c)
    (hc.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  simpa [Real.norm_eq_abs] using this

lemma integral_comp_measure_eq' (ζ : Measure Ξ) [IsFiniteMeasure ζ] (κ : Kernel Ξ M)
    [IsMarkovKernel κ] {φ : M → ℝ} (hφ : StronglyMeasurable φ) {c : ℝ} (hc : ∀ x, |φ x| ≤ c) :
    ∫ x, φ x ∂(κ ∘ₘ ζ) = ∫ w, ∫ x, φ x ∂(κ w) ∂ζ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp
  · exact integrable_of_abs_le' _ hφ hc

/-- Disintegration of an integral, restricted to a measurable set `G` of pieces. -/
lemma abs_integral_sub_disint_le (μ : Measure M) [IsProbabilityMeasure μ] (ζ : Measure Ξ)
    [IsFiniteMeasure ζ] (κ : Kernel Ξ M) [IsMarkovKernel κ] {K : Set M} (hK : MeasurableSet K)
    (hdis : μ.restrict K = κ ∘ₘ ζ) {G : Set Ξ} (hG : MeasurableSet G)
    {φ : M → ℝ} (hφ : StronglyMeasurable φ) {c : ℝ} (hc : ∀ x, |φ x| ≤ c) :
    |∫ x, φ x ∂μ - ∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ| ≤ c * (μ.real Kᶜ + ζ.real Gᶜ) := by
  have hint : Integrable φ μ := integrable_of_abs_le' μ hφ hc
  have hψm : StronglyMeasurable (fun w => ∫ x, φ x ∂(κ w)) := hφ.integral_kernel
  have hψc : ∀ w, |∫ x, φ x ∂(κ w)| ≤ c := fun w => by
    simpa using abs_integral_le_of_abs_le' (κ w) (Eventually.of_forall hc)
  have hψint : Integrable (fun w => ∫ x, φ x ∂(κ w)) ζ := integrable_of_abs_le' ζ hψm hψc
  have h1 : ∫ x in K, φ x ∂μ = ∫ w, ∫ x, φ x ∂(κ w) ∂ζ := by
    rw [hdis, integral_comp_measure_eq' ζ κ hφ hc]
  rw [← integral_add_compl hK hint, h1, ← integral_add_compl hG hψint]
  have h2 : |∫ x in Kᶜ, φ x ∂μ| ≤ c * μ.real Kᶜ := by
    simpa [measureReal_restrict_apply_univ] using
      abs_integral_le_of_abs_le' (μ.restrict Kᶜ) (Eventually.of_forall hc)
  have h3 : |∫ w in Gᶜ, ∫ x, φ x ∂(κ w) ∂ζ| ≤ c * ζ.real Gᶜ := by
    simpa [measureReal_restrict_apply_univ] using
      abs_integral_le_of_abs_le' (ζ.restrict Gᶜ) (Eventually.of_forall hψc)
  have h4 := abs_add_le (∫ w in Gᶜ, ∫ x, φ x ∂(κ w) ∂ζ) (∫ x in Kᶜ, φ x ∂μ)
  have : ∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ + ∫ w in Gᶜ, ∫ x, φ x ∂(κ w) ∂ζ + ∫ x in Kᶜ, φ x ∂μ -
      ∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ =
      ∫ w in Gᶜ, ∫ x, φ x ∂(κ w) ∂ζ + ∫ x in Kᶜ, φ x ∂μ := by ring
  rw [this]
  linarith

set_option maxHeartbeats 5000000 in
/-- The measure-theoretic core of Steps 3–5 of the proof of Proposition 5.1. -/
lemma core_independence (μ : Measure M) [IsProbabilityMeasure μ] (ζ : Measure Ξ)
    [IsFiniteMeasure ζ] (κ : Kernel Ξ M) [IsMarkovKernel κ] {K : Set M} (hK : MeasurableSet K)
    (hdis : μ.restrict K = κ ∘ₘ ζ) {G : Set Ξ} (hG : MeasurableSet G)
    {Φ : M × M → ℝ} (hΦ : StronglyMeasurable Φ) (hΦ1 : ∀ p, |Φ p| ≤ 1) {δ Δ : ℝ}
    (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ)
    (h1 : ∀ w ∈ G, ∀ᵐ x ∂(κ w), ∀ᵐ y ∂(κ w), |Φ (x, y) - Φ (y, y)| ≤ δ)
    (h2 : ∀ᵐ p ∂(ζ.prod ζ), ∀ x, |∫ y, Φ (x, y) ∂(κ p.1) - ∫ y, Φ (x, y) ∂(κ p.2)| ≤ Δ) :
    |∫ x, Φ (x, x) ∂μ - ∫ x, ∫ y, Φ (x, y) ∂μ ∂μ| ≤ δ + Δ + 4 * (μ.real Kᶜ + ζ.real Gᶜ) := by
  set ε₀ := μ.real Kᶜ + ζ.real Gᶜ with hε₀
  set s := ζ.real G with hs_def
  -- the mass identity
  have hmass : 1 - s = ε₀ := by
    have e1 : μ.real K = ζ.real univ := by
      have := congrArg (fun ν : Measure M => ν.real univ) hdis
      simpa [measureReal_restrict_apply_univ, Measure.real, Measure.comp_apply_univ] using this
    have e2 := probReal_add_probReal_compl (μ := μ) hK
    have e3 := measureReal_add_measureReal_compl (μ := ζ) hG
    linarith
  have hs0 : 0 ≤ s := measureReal_nonneg
  have hε0 : 0 ≤ ε₀ := add_nonneg measureReal_nonneg measureReal_nonneg
  have hs1 : s ≤ 1 := by linarith
  have hΦx : ∀ x, StronglyMeasurable fun y => Φ (x, y) := fun x =>
    hΦ.comp_measurable (by fun_prop)
  have hΦd : StronglyMeasurable fun x => Φ (x, x) := hΦ.comp_measurable (by fun_prop)
  -- the function `k`
  set k : M → Ξ → ℝ := fun x w' => ∫ y, Φ (x, y) ∂(κ w') with hk_def
  have hk : StronglyMeasurable (Function.uncurry k) := by
    have := StronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.prodMkLeft M κ)
      (f := fun p : (M × Ξ) × M => Φ (p.1.1, p.2)) (hΦ.comp_measurable (by fun_prop))
    convert this using 1
    funext p
    show ∫ y, Φ (p.1, y) ∂(κ p.2) = _
    simp [Kernel.prodMkLeft_apply]
  have hk1 : ∀ x w, |k x w| ≤ 1 := fun x w => by
    simpa using abs_integral_le_of_abs_le' (κ w) (Eventually.of_forall fun y => hΦ1 (x, y))
  have hk1' : ∀ p, |Function.uncurry k p| ≤ 1 := fun p => hk1 p.1 p.2
  have hkw : ∀ w', StronglyMeasurable fun x => k x w' := fun w' =>
    hk.comp_measurable (measurable_id.prodMk measurable_const : Measurable fun x : M => (x, w'))
  -- the function `φ`
  set φ : M → ℝ := fun x => ∫ w' in G, k x w' ∂ζ with hφ_def
  have hφm : StronglyMeasurable φ := hk.integral_prod_right' (ν := ζ.restrict G)
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => by
    have := abs_integral_le_of_abs_le' (ζ.restrict G) (Eventually.of_forall fun w => hk1 x w)
    rw [measureReal_restrict_apply_univ] at this
    simp only [φ]
    nlinarith
  set g : Ξ → ℝ := fun w => ∫ x, Φ (x, x) ∂(κ w) with hg_def
  have hgm : StronglyMeasurable g := hΦd.integral_kernel
  have hg1 : ∀ w, |g w| ≤ 1 := fun w => by
    simpa using abs_integral_le_of_abs_le' (κ w) (Eventually.of_forall fun x => hΦ1 (x, x))
  -- (F1)
  have F1 : |∫ x, Φ (x, x) ∂μ - ∫ w in G, g w ∂ζ| ≤ ε₀ := by
    simpa using abs_integral_sub_disint_le μ ζ κ hK hdis hG hΦd (fun x => hΦ1 _)
  -- (F2)
  have F2 : |∫ x, ∫ y, Φ (x, y) ∂μ ∂μ - ∫ x, φ x ∂μ| ≤ ε₀ := by
    have hpt : ∀ x, |∫ y, Φ (x, y) ∂μ - φ x| ≤ ε₀ := fun x => by
      simpa using abs_integral_sub_disint_le μ ζ κ hK hdis hG (hΦx x) (fun y => hΦ1 _)
    have hm : StronglyMeasurable (fun x => ∫ y, Φ (x, y) ∂μ) := hΦ.integral_prod_right'
    have hm1 : ∀ x, |∫ y, Φ (x, y) ∂μ| ≤ 1 := fun x => by
      simpa using abs_integral_le_of_abs_le' μ (Eventually.of_forall fun y => hΦ1 (x, y))
    rw [← integral_sub (integrable_of_abs_le' μ hm hm1) (integrable_of_abs_le' μ hφm hφ1)]
    simpa using abs_integral_le_of_abs_le' μ (Eventually.of_forall hpt)
  -- (F3)
  have F3 : |∫ x, φ x ∂μ - ∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ| ≤ ε₀ := by
    simpa using abs_integral_sub_disint_le μ ζ κ hK hdis hG hφm hφ1
  -- (F4) Fubini
  set Ψ : Ξ → Ξ → ℝ := fun w w' => ∫ x, k x w' ∂(κ w) with hΨ_def
  have F4 : ∀ w, ∫ x, φ x ∂(κ w) = ∫ w' in G, Ψ w w' ∂ζ := fun w =>
    integral_integral_swap (integrable_of_abs_le' _ hk hk1')
  have hΨm : ∀ w, StronglyMeasurable (Ψ w) := fun w => hk.integral_prod_left' (μ := κ w)
  have hΨ1 : ∀ w w', |Ψ w w'| ≤ 1 := fun w w' => by
    simpa using abs_integral_le_of_abs_le' (κ w) (Eventually.of_forall fun x => hk1 x w')
  -- (F5) the coupling step
  have F5 : ∀ᵐ w ∂(ζ.restrict G), |∫ w' in G, Ψ w w' ∂ζ - s * Ψ w w| ≤ s * Δ := by
    apply ae_restrict_of_ae
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with w hw
    have hw' : ∀ᵐ w' ∂(ζ.restrict G), |Ψ w w' - Ψ w w| ≤ Δ := by
      apply ae_restrict_of_ae
      filter_upwards [hw] with w' hw'
      have : Ψ w w' - Ψ w w = ∫ x, (k x w' - k x w) ∂(κ w) :=
        (integral_sub (integrable_of_abs_le' _ (hkw w') (fun x => hk1 x w'))
          (integrable_of_abs_le' _ (hkw w) (fun x => hk1 x w))).symm
      rw [this]
      have := abs_integral_le_of_abs_le' (κ w) (c := Δ) (φ := fun x => k x w' - k x w)
        (Eventually.of_forall fun x => by rw [abs_sub_comm]; exact hw' x)
      simpa using this
    have e : ∫ w' in G, Ψ w w' ∂ζ - s * Ψ w w = ∫ w' in G, (Ψ w w' - Ψ w w) ∂ζ := by
      rw [integral_sub (integrable_of_abs_le' _ (hΨm w) (hΨ1 w)) (integrable_const _),
        integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    rw [e]
    have := abs_integral_le_of_abs_le' (ζ.restrict G) hw'
    rw [measureReal_restrict_apply_univ] at this
    linarith
  -- (F6) the past is almost constant on pieces of `G`
  have F6 : ∀ w ∈ G, |Ψ w w - g w| ≤ δ := by
    intro w hw
    have hx : ∀ᵐ x ∂(κ w), |k x w - g w| ≤ δ := by
      filter_upwards [h1 w hw] with x hx
      have : k x w - g w = ∫ y, (Φ (x, y) - Φ (y, y)) ∂(κ w) :=
        (integral_sub (integrable_of_abs_le' _ (hΦx x) (fun y => hΦ1 _))
          (integrable_of_abs_le' _ hΦd (fun y => hΦ1 _))).symm
      rw [this]
      simpa using abs_integral_le_of_abs_le' (κ w) hx
    have : Ψ w w - g w = ∫ x, (k x w - g w) ∂(κ w) := by
      rw [integral_sub (integrable_of_abs_le' _ (hkw w) (fun x => hk1 x w))
        (integrable_const _), integral_const]
      simp [Ψ]
    rw [this]
    simpa using abs_integral_le_of_abs_le' (κ w) hx
  -- (F7) integrate over `G`
  have F7 : |∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ - s * ∫ w in G, g w ∂ζ| ≤ s * (s * Δ + s * δ) := by
    have hm : StronglyMeasurable fun w => ∫ x, φ x ∂(κ w) := hφm.integral_kernel
    have hm1 : ∀ w, |∫ x, φ x ∂(κ w)| ≤ 1 := fun w => by
      simpa using abs_integral_le_of_abs_le' (κ w) (Eventually.of_forall hφ1)
    have e : ∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ - s * ∫ w in G, g w ∂ζ =
        ∫ w in G, (∫ x, φ x ∂(κ w) - s * g w) ∂ζ := by
      rw [integral_sub (integrable_of_abs_le' _ hm hm1)
        ((integrable_of_abs_le' _ hgm hg1).const_mul s), integral_const_mul]
    rw [e]
    have hpt : ∀ᵐ w ∂(ζ.restrict G), |∫ x, φ x ∂(κ w) - s * g w| ≤ s * Δ + s * δ := by
      filter_upwards [F5, ae_restrict_mem hG] with w hw hwG
      rw [F4 w]
      have h6 := F6 w hwG
      have : |s * Ψ w w - s * g w| ≤ s * δ := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul_of_nonneg_left h6 hs0
      calc |∫ w' in G, Ψ w w' ∂ζ - s * g w|
          = |(∫ w' in G, Ψ w w' ∂ζ - s * Ψ w w) + (s * Ψ w w - s * g w)| := by ring_nf
        _ ≤ |∫ w' in G, Ψ w w' ∂ζ - s * Ψ w w| + |s * Ψ w w - s * g w| := abs_add_le _ _
        _ ≤ s * Δ + s * δ := add_le_add hw this
    have := abs_integral_le_of_abs_le' (ζ.restrict G) hpt
    rw [measureReal_restrict_apply_univ] at this
    linarith
  -- (F8) the normalisation
  have hC : |∫ w in G, g w ∂ζ| ≤ s := by
    have := abs_integral_le_of_abs_le' (ζ.restrict G) (Eventually.of_forall hg1)
    rw [measureReal_restrict_apply_univ] at this
    linarith
  have F8 : |∫ w in G, g w ∂ζ - s * ∫ w in G, g w ∂ζ| ≤ ε₀ := by
    rw [show ∫ w in G, g w ∂ζ - s * ∫ w in G, g w ∂ζ = (1 - s) * ∫ w in G, g w ∂ζ by ring,
      abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), hmass]
    nlinarith
  have hsΔ : s * (s * Δ + s * δ) ≤ Δ + δ := by
    have : s * s ≤ 1 := by nlinarith
    nlinarith
  -- combine
  set A := ∫ x, Φ (x, x) ∂μ
  set B := ∫ x, ∫ y, Φ (x, y) ∂μ ∂μ
  set C := ∫ w in G, g w ∂ζ
  set D := ∫ x, φ x ∂μ
  set E := ∫ w in G, ∫ x, φ x ∂(κ w) ∂ζ
  have : A - B = (A - C) + (C - s * C) + -(E - s * C) + (E - D) + -(B - D) := by ring
  rw [this]
  have i1 := abs_add_le (A - C + (C - s * C) + -(E - s * C) + (E - D)) (-(B - D))
  have i2 := abs_add_le (A - C + (C - s * C) + -(E - s * C)) (E - D)
  have i3 := abs_add_le (A - C + (C - s * C)) (-(E - s * C))
  have i4 := abs_add_le (A - C) (C - s * C)
  rw [abs_neg] at i1 i3
  rw [abs_sub_comm] at F3
  linarith

end Core

/-! ### Deleting the first increments of a polygonal path -/

section Shift

variable {X : Type*}

/-- The skew product `(x, j) ↦ (T x, j + 1)` on `X × ℕ`. -/
def shiftMap (T : X → X) : X × ℕ → X × ℕ := fun p => (T p.1, p.2 + 1)

/-- The observable `u` switched on from time `b` on. -/
def cutObs (u : X → ℝ) (b : ℕ) : X × ℕ → ℝ := fun p => (if b ≤ p.2 then (1 : ℝ) else 0) * u p.1

lemma shiftMap_iterate (T : X → X) (i : ℕ) (x : X) (j : ℕ) :
    (shiftMap T)^[i] (x, j) = (T^[i] x, j + i) := by
  induction i generalizing x j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    simp only [shiftMap]
    rw [ih, Function.iterate_succ_apply]
    congr 1
    omega

lemma birkhoffSum_shift_fst (T : X → X) (u : X → ℝ) (k : ℕ) (x : X) :
    birkhoffSum (shiftMap T) (u ∘ Prod.fst) k (x, 0) = birkhoffSum T u k x := by
  simp [birkhoffSum, shiftMap_iterate]

lemma birkhoffSum_shift_cut (T : X → X) (u : X → ℝ) (b k : ℕ) (x : X) :
    birkhoffSum (shiftMap T) (cutObs u b) k (x, 0) =
      ∑ i ∈ Finset.range k, if b ≤ i then u (T^[i] x) else 0 := by
  simp [birkhoffSum, shiftMap_iterate, cutObs]

lemma polygonal_shift_fst (T : X → X) (u : X → ℝ) (n : ℕ) (x : X) :
    polygonal (shiftMap T) (u ∘ Prod.fst) n (x, 0) = polygonal T u n x := by
  ext t
  simp [polygonal, shiftMap_iterate]

lemma birkhoffSum_sub_cut (T : X → X) (u : X → ℝ) (b k : ℕ) (x : X) :
    birkhoffSum T u k x - (∑ i ∈ Finset.range k, if b ≤ i then u (T^[i] x) else 0) =
      birkhoffSum T u (min k b) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [birkhoffSum_succ, Finset.sum_range_succ]
    by_cases h : b ≤ k
    · rw [min_eq_right (by omega : b ≤ k + 1)]
      simp only [h, ↓reduceIte]
      rw [min_eq_right h] at ih
      simp only [Pi.add_apply, Function.comp_apply]
      linarith
    · rw [min_eq_left (by omega : k + 1 ≤ b), birkhoffSum_succ]
      simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega : k ≤ b)] at ih
      simp only [Pi.add_apply, Function.comp_apply]
      linarith

end Shift

/-! ### Integrability on a compact space -/

lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {g : X → ℝ} (hg : Continuous g) : Integrable g ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact integrable_of_abs_le' ν hg.stronglyMeasurable (c := C) fun x => by
    simpa [Real.norm_eq_abs] using hC x (mem_univ x)

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `V^{(b)}_m`: the future path with its first `b` increments deleted. -/
def futureCut (S : Standing M) (b m : ℕ) (x : M) : PathSpace :=
  polygonal (shiftMap S.T) (cutObs S.f b) m (x, 0)

lemma continuous_futureCut (S : Standing M) (b m : ℕ) : Continuous (futureCut S b m) := by
  have hT : Continuous (shiftMap (S.T : M → M)) := by
    unfold shiftMap
    exact (S.T.continuous.comp continuous_fst).prodMk
      ((continuous_of_discreteTopology (f := fun n : ℕ => n + 1)).comp continuous_snd)
  have hu : Continuous (cutObs S.f b) := by
    unfold cutObs
    exact ((continuous_of_discreteTopology
      (f := fun n : ℕ => if b ≤ n then (1 : ℝ) else 0)).comp continuous_snd).mul
      (S.continuous_f.comp continuous_fst)
  exact (continuous_polygonal _ _ hT hu m).comp (continuous_id.prodMk continuous_const)

lemma continuous_past (S : Standing M) (m : ℕ) : Continuous (S.U m) :=
  (S.continuous_W m).comp (S.T.symm.continuous.iterate m)

lemma map_past_eq (S : Standing M) (m : ℕ) :
    S.μ.map (S.U m) = (S.P m : Measure PathSpace) := by
  have hT : MeasurePreserving S.T.symm S.μ S.μ :=
    MeasurePreserving.symm S.T.toMeasurableEquiv S.inv
  have hTm := hT.iterate m
  show S.μ.map (S.W m ∘ S.T.symm^[m]) = S.μ.map (S.W m)
  rw [← Measure.map_map (S.measurable_W m) hTm.measurable, hTm.map_eq]

/-- Step 2: deleting the first `b` increments costs at most `max_{k ≤ b} |S_k f| / √m`. -/
lemma dist_future_futureCut_le (S : Standing M) (b m : ℕ) (x : M) :
    dist (S.V m x) (futureCut S b m x) ≤ S.maxS b x / Real.sqrt m := by
  have h := dist_polygonal_le (shiftMap S.T) (S.f ∘ Prod.fst) m (x, 0) (x, 0) (cutObs S.f b)
  rw [polygonal_shift_fst] at h
  refine h.trans ?_
  gcongr
  refine Finset.sup'_le _ _ fun k _ => ?_
  rw [birkhoffSum_shift_fst, birkhoffSum_shift_cut, birkhoffSum_sub_cut]
  exact Finset.le_sup' (fun k => |S.Sn k x|) (Finset.mem_range.2 (by omega : min k b < b + 1))

/-- Step 3: the shortened future paths of two coupled points are close. -/
lemma dist_futureCut_le_of_close (S : Standing M) (b m : ℕ) (y y' : M) {h ρ : ℝ} (hh : 0 ≤ h)
    (hρ : 0 ≤ ρ) (hf : ∀ a a', |S.f a - S.f a'| ≤ h * dist a a' ^ S.α)
    (hyy : ∀ i, b ≤ i → i ≤ m → dist (S.T^[i] y) (S.T^[i] y') ≤ ρ) :
    dist (futureCut S b m y) (futureCut S b m y') ≤ m * (h * ρ ^ S.α) / Real.sqrt m := by
  refine (dist_polygonal_le _ _ m _ _ _).trans ?_
  have hc : 0 ≤ h * ρ ^ S.α := mul_nonneg hh (Real.rpow_nonneg hρ _)
  gcongr
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [birkhoffSum_shift_cut, birkhoffSum_shift_cut, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range k, |(if b ≤ i then S.f (S.T^[i] y) else 0) -
          (if b ≤ i then S.f (S.T^[i] y') else 0)|
      ≤ ∑ _i ∈ Finset.range k, h * ρ ^ S.α := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        by_cases hbi : b ≤ i
        · simp only [hbi, ↓reduceIte]
          exact (hf _ _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (hyy i hbi (by omega)) S.α_pos.le) hh)
        · simp only [hbi, ↓reduceIte, sub_self, abs_zero]
          exact hc
    _ = k * (h * ρ ^ S.α) := by simp
    _ ≤ m * (h * ρ ^ S.α) := by gcongr

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
lemma iterate_T_symm (T : M ≃ₜ M) {j m : ℕ} (hj : j ≤ m) (y : M) :
    T^[j] (T.symm^[m] y) = T.symm^[m - j] y := by
  have hm : m = j + (m - j) := by omega
  conv_lhs => rw [hm, Function.iterate_add_apply]
  exact Function.LeftInverse.iterate (fun x => T.apply_symm_apply x) j _

/-- Step 1: past paths of points with exponentially close backward orbits are close. -/
lemma dist_past_le_of_close (S : Standing M) (m : ℕ) (y z : M) {A ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hyz : ∀ i : ℕ, |S.f (S.T.symm^[i] y) - S.f (S.T.symm^[i] z)| ≤ A * ρ ^ i) :
    dist (S.U m y) (S.U m z) ≤ A * (1 - ρ)⁻¹ / Real.sqrt m := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hyz 0)
  refine (dist_polygonal_le S.T S.f m _ _ S.f).trans ?_
  gcongr
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range k, |S.f (S.T^[j] (S.T.symm^[m] y)) - S.f (S.T^[j] (S.T.symm^[m] z))|
      ≤ ∑ j ∈ Finset.range k, A * ρ ^ (m - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ m := by have := Finset.mem_range.1 hj; omega
        rw [iterate_T_symm S.T hj', iterate_T_symm S.T hj']
        exact hyz _
    _ = A * ∑ i ∈ (Finset.range k).image (fun j => m - j), ρ ^ i := by
        rw [Finset.mul_sum, Finset.sum_image]
        intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.coe_range, mem_Iio] at hj₁ hj₂
        simp only at h
        omega
    _ ≤ A * ∑' i, ρ ^ i := by
        gcongr
        exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hρ0 i)
          (summable_geometric_of_lt_one hρ0 hρ1)
    _ = A * (1 - ρ)⁻¹ := by rw [tsum_geometric_of_lt_one hρ0 hρ1]

/-- The backward contraction (4.2) on a piece through a point of `𝒫_τ` gives the hypothesis of
`dist_past_le_of_close`. -/
lemma dist_past_le_of_pesin (S : Standing M) (D : PesinData S.T S.μ) {τ : ℝ} (hτ : 0 < τ)
    {x₀ y z : M} (hx₀ : x₀ ∈ D.P τ) (hy : y ∈ D.Wu x₀ (D.ξ τ)) (hz : z ∈ D.Wu x₀ (D.ξ τ))
    {h : ℝ} (hh : 0 ≤ h) (hf : ∀ a a', |S.f a - S.f a'| ≤ h * dist a a' ^ S.α) (m : ℕ) :
    dist (S.U m y) (S.U m z) ≤
      h * (2 * |D.C τ|) ^ S.α * (1 - Real.exp (-(S.α * D.lam / 2)))⁻¹ / Real.sqrt m := by
  have hα := S.α_pos
  refine dist_past_le_of_close S m y z (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by have := D.lam_pos; nlinarith)) fun i => ?_
  have hd : dist (S.T.symm^[i] y) (S.T.symm^[i] z) ≤ 2 * |D.C τ| * Real.exp (-D.lam * i / 2) := by
    have h1 := D.backward τ hτ x₀ hx₀ y hy i
    have h2 := D.backward τ hτ x₀ hx₀ z hz i
    have h3 := dist_triangle_left (S.T.symm^[i] y) (S.T.symm^[i] z) (S.T.symm^[i] x₀)
    have h4 : D.C τ * Real.exp (-D.lam * i / 2) ≤ |D.C τ| * Real.exp (-D.lam * i / 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    linarith
  refine (hf _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh
  calc dist (S.T.symm^[i] y) (S.T.symm^[i] z) ^ S.α
      ≤ (2 * |D.C τ| * Real.exp (-D.lam * i / 2)) ^ S.α :=
        Real.rpow_le_rpow dist_nonneg hd hα.le
    _ = (2 * |D.C τ|) ^ S.α * Real.exp (-(S.α * D.lam / 2)) ^ i := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
          ← Real.exp_nat_mul]
        congr 2
        ring

lemma continuous_maxS (S : Standing M) (n : ℕ) : Continuous (S.maxS n) := by
  have hSn : ∀ k, Continuous (S.Sn k) := fun k => by
    unfold Standing.Sn birkhoffSum
    exact continuous_finsetSum _ fun i _ => S.continuous_f.comp (S.T.continuous.iterate i)
  unfold Standing.maxS
  exact Continuous.finset_sup'_apply _ fun k _ => (hSn k).abs

/-- Hölder's inequality in the form used in Step 2: `‖X‖₁ ≤ ‖X‖₃` (via `3 t² X ≤ X³ + 2 t³`). -/
lemma integral_maxS_le (S : Standing M) {Cs : ℝ} (hCs : 0 < Cs) {n : ℕ} (hn : 1 ≤ n)
    (h3 : (∫ x, S.maxS n x ^ 3 ∂S.μ) ^ ((1 : ℝ) / 3) ≤ Cs * Real.sqrt n) :
    ∫ x, S.maxS n x ∂S.μ ≤ Cs * Real.sqrt n := by
  set t := Cs * Real.sqrt n with ht
  have ht0 : 0 < t := mul_pos hCs (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have hmc : Continuous (S.maxS n) := continuous_maxS S n
  have hm0 : ∀ x, 0 ≤ S.maxS n x := fun x =>
    (abs_nonneg _).trans (Finset.le_sup' (fun k => |S.Sn k x|) (Finset.mem_range.2 (by omega :
      0 < n + 1)))
  have i1 : Integrable (fun x => S.maxS n x) S.μ := integrable_of_continuous_compact S.μ hmc
  have i3 : Integrable (fun x => S.maxS n x ^ 3) S.μ :=
    integrable_of_continuous_compact S.μ (hmc.pow 3)
  have hI0 : 0 ≤ ∫ x, S.maxS n x ^ 3 ∂S.μ := integral_nonneg fun x => pow_nonneg (hm0 x) 3
  have hI : ∫ x, S.maxS n x ^ 3 ∂S.μ ≤ t ^ 3 := by
    have e : ∫ x, S.maxS n x ^ 3 ∂S.μ = ((∫ x, S.maxS n x ^ 3 ∂S.μ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI0]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hI0 _) h3 3
  have hpt : ∀ x, 3 * t ^ 2 * S.maxS n x ≤ S.maxS n x ^ 3 + 2 * t ^ 3 := fun x => by
    have := hm0 x
    nlinarith [mul_nonneg (sq_nonneg (S.maxS n x - t)) (by linarith : 0 ≤ S.maxS n x + 2 * t)]
  have hint : 3 * t ^ 2 * ∫ x, S.maxS n x ∂S.μ ≤ ∫ x, S.maxS n x ^ 3 ∂S.μ + 2 * t ^ 3 := by
    rw [← integral_const_mul]
    have := integral_mono (μ := S.μ) (f := fun x => 3 * t ^ 2 * S.maxS n x)
      (g := fun x => S.maxS n x ^ 3 + 2 * t ^ 3) (i1.const_mul (3 * t ^ 2))
      (i3.add (integrable_const (2 * t ^ 3))) hpt
    rw [integral_add i3 (integrable_const _), integral_const] at this
    simpa using this
  have : 3 * t ^ 2 * ∫ x, S.maxS n x ∂S.μ ≤ 3 * t ^ 2 * t := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- Replacing the second component of the argument of a function of `BL₁` changes the integral
by at most the mean distance. -/
lemma abs_integral_BL1_sub_le (ν : Measure M) [IsFiniteMeasure ν]
    {F : PathSpace × PathSpace → ℝ} (hF : F ∈ BL1 (PathSpace × PathSpace))
    {u v₁ v₂ : M → PathSpace} (hu : Continuous u) (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    |∫ x, F (u x, v₁ x) ∂ν - ∫ x, F (u x, v₂ x) ∂ν| ≤ ∫ x, dist (v₁ x) (v₂ x) ∂ν := by
  have hFc := hF.2.continuous
  have i1 : Integrable (fun x => F (u x, v₁ x)) ν :=
    integrable_of_continuous_compact ν (hFc.comp (hu.prodMk hv₁))
  have i2 : Integrable (fun x => F (u x, v₂ x)) ν :=
    integrable_of_continuous_compact ν (hFc.comp (hu.prodMk hv₂))
  rw [← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs
    (integrable_of_continuous_compact ν (hv₁.dist hv₂)) fun x => ?_)
  have := hF.2.dist_le_mul (u x, v₁ x) (u x, v₂ x)
  simpa [Real.dist_eq, Prod.dist_eq] using this

lemma abs_F_sub_le {F : PathSpace × PathSpace → ℝ} (hF : F ∈ BL1 (PathSpace × PathSpace))
    (u u' v : PathSpace) : |F (u, v) - F (u', v)| ≤ dist u u' := by
  have := hF.2.dist_le_mul (u, v) (u', v)
  simpa [Real.dist_eq, Prod.dist_eq] using this

lemma abs_F_sub_le' {F : PathSpace × PathSpace → ℝ} (hF : F ∈ BL1 (PathSpace × PathSpace))
    (u v v' : PathSpace) : |F (u, v) - F (u, v')| ≤ dist v v' := by
  have := hF.2.dist_le_mul (u, v) (u, v')
  simpa [Real.dist_eq, Prod.dist_eq] using this

/-- Steps 2 and 5: reduction from `(U_m, V_m)` to `(U_m, V^{(b)}_m)`. -/
lemma abs_integral_sub_le_cut (S : Standing M) (b m : ℕ) {F : PathSpace × PathSpace → ℝ}
    (hF : F ∈ BL1 (PathSpace × PathSpace)) :
    |∫ p, F p ∂(S.μ.map fun x => (S.U m x, S.V m x)) -
        ∫ p, F p ∂((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))| ≤
      2 * ∫ x, dist (S.V m x) (futureCut S b m x) ∂S.μ +
        |∫ x, F (S.U m x, futureCut S b m x) ∂S.μ -
          ∫ x, ∫ y, F (S.U m x, futureCut S b m y) ∂S.μ ∂S.μ| := by
  have hU := continuous_past S m
  have hV : Continuous (S.V m) := S.continuous_W m
  have hVb := continuous_futureCut S b m
  have hFc := hF.2.continuous
  have e1 : ∫ p, F p ∂(S.μ.map fun x => (S.U m x, S.V m x)) = ∫ x, F (S.U m x, S.V m x) ∂S.μ :=
    integral_map (hU.prodMk hV).measurable.aemeasurable hFc.aestronglyMeasurable
  have hP : (S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace) =
      (S.μ.map (S.U m)).prod (S.μ.map (S.V m)) := by
    rw [map_past_eq]; rfl
  have e2 : ∫ p, F p ∂((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace)) =
      ∫ x, ∫ y, F (S.U m x, S.V m y) ∂S.μ ∂S.μ := by
    rw [hP, Measure.map_prod_map _ _ hU.measurable hV.measurable,
      integral_map (hU.measurable.prodMap hV.measurable).aemeasurable hFc.aestronglyMeasurable,
      integral_prod]
    · rfl
    · exact integrable_of_continuous_compact _ (hFc.comp (hU.prodMap hV))
  rw [e1, e2]
  set D := ∫ x, dist (S.V m x) (futureCut S b m x) ∂S.μ
  have h1 : |∫ x, F (S.U m x, S.V m x) ∂S.μ - ∫ x, F (S.U m x, futureCut S b m x) ∂S.μ| ≤ D :=
    abs_integral_BL1_sub_le S.μ hF hU hV hVb
  have hm : ∀ v : M → PathSpace, Continuous v →
      StronglyMeasurable fun x => ∫ y, F (S.U m x, v y) ∂S.μ := fun v hv =>
    (hFc.comp (hU.prodMap hv)).stronglyMeasurable.integral_prod_right'
  have hb : ∀ v : M → PathSpace, ∀ x, |∫ y, F (S.U m x, v y) ∂S.μ| ≤ 1 := fun v x => by
    simpa using abs_integral_le_of_abs_le' S.μ (Eventually.of_forall fun y => hF.1 (S.U m x, v y))
  have h2 : |∫ x, ∫ y, F (S.U m x, S.V m y) ∂S.μ ∂S.μ -
      ∫ x, ∫ y, F (S.U m x, futureCut S b m y) ∂S.μ ∂S.μ| ≤ D := by
    rw [← integral_sub (integrable_of_abs_le' _ (hm _ hV) (hb _))
      (integrable_of_abs_le' _ (hm _ hVb) (hb _))]
    have := abs_integral_le_of_abs_le' S.μ (c := D) (Eventually.of_forall fun x =>
      abs_integral_BL1_sub_le S.μ hF continuous_const hV hVb (u := fun _ => S.U m x))
    simpa using this
  set A1 := ∫ x, F (S.U m x, S.V m x) ∂S.μ
  set A2 := ∫ x, F (S.U m x, futureCut S b m x) ∂S.μ
  set B1 := ∫ x, ∫ y, F (S.U m x, S.V m y) ∂S.μ ∂S.μ
  set B2 := ∫ x, ∫ y, F (S.U m x, futureCut S b m y) ∂S.μ ∂S.μ
  have : A1 - B1 = (A1 - A2) + (A2 - B2) - (B1 - B2) := by ring
  rw [this]
  have := abs_sub (A1 - A2 + (A2 - B2)) (B1 - B2)
  have := abs_add_le (A1 - A2) (A2 - B2)
  linarith

/-- The coupling estimate of Step 3, for one pair of pieces. -/
lemma abs_integral_coupling_le {X : Type*} [MeasurableSpace X] (Q : Measure (X × X))
    [IsProbabilityMeasure Q] {H : X → ℝ} (hm : StronglyMeasurable H) (h1 : ∀ x, |H x| ≤ 1)
    {E : Set (X × X)} (hE : MeasurableSet E) {η : ℝ} (hη : 0 ≤ η)
    (hE' : ∀ z ∈ E, |H z.1 - H z.2| ≤ η) :
    |∫ z, H z.1 ∂Q - ∫ z, H z.2 ∂Q| ≤ η + 2 * Q.real Eᶜ := by
  have i1 : Integrable (fun z : X × X => H z.1) Q :=
    integrable_of_abs_le' Q (hm.comp_measurable measurable_fst) fun z => h1 _
  have i2 : Integrable (fun z : X × X => H z.2) Q :=
    integrable_of_abs_le' Q (hm.comp_measurable measurable_snd) fun z => h1 _
  have iE : Integrable (Eᶜ.indicator (1 : X × X → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator hE.compl
  rw [← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have hpt : ∀ z, |H z.1 - H z.2| ≤ η + 2 * Eᶜ.indicator (1 : X × X → ℝ) z := fun z => by
    by_cases hz : z ∈ E
    · have : Eᶜ.indicator (1 : X × X → ℝ) z = 0 := indicator_of_notMem (by simpa using hz) _
      rw [this]
      linarith [hE' z hz]
    · have : Eᶜ.indicator (1 : X × X → ℝ) z = 1 := indicator_of_mem (by simpa using hz) _
      rw [this]
      have := abs_sub (H z.1) (H z.2)
      linarith [h1 z.1, h1 z.2]
  have := integral_mono (μ := Q) (f := fun z => |H z.1 - H z.2|)
    (g := fun z => η + 2 * Eᶜ.indicator (1 : X × X → ℝ) z) (i1.sub i2).abs
    ((integrable_const η).add (iE.const_mul 2)) hpt
  rw [integral_add (integrable_const η) (iE.const_mul 2), integral_const, integral_const_mul,
    integral_indicator_one hE.compl] at this
  simpa using this

lemma tendsto_coupling_error {h C c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun m : ℕ => (m : ℝ) * (h * (|C| * Real.exp (-c * m)) ^ α) / Real.sqrt m)
      atTop (𝓝 0) := by
  have key := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (c * α)
    (by positivity)).comp tendsto_natCast_atTop_atTop
  have := key.const_mul (h * |C| ^ α)
  rw [mul_zero] at this
  refine this.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp]
  rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.sqrt_eq_rpow,
    show (m : ℝ) * (h * (|C| ^ α * Real.exp (-c * m * α))) / Real.sqrt m =
      ((m : ℝ) / Real.sqrt m) * (h * (|C| ^ α * Real.exp (-c * m * α))) by ring, Real.div_sqrt,
    show -c * (m : ℝ) * α = -(c * α) * m by ring]
  ring

end Section5

open Section5

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Proposition 5.1**. -/
theorem Proposition_5_1 (S : Standing M) (hSRB : SRBInput S.T S.μ) :
    Tendsto (fun m : ℕ => dBL (S.μ.map (fun x => (S.U m x, S.V m x)))
      ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))) atTop (𝓝 0) := by
  obtain ⟨Cs, -, -, hCs, -, -, -, -, hmax⟩ := Lemma_3_2 S
  obtain ⟨-, -, h, -, hh0, -, -, hfh⟩ := S.f_holder
  have : Nonempty (BL1 (PathSpace × PathSpace)) :=
    ⟨⟨fun _ => 0, fun _ => by simp, (LipschitzWith.const 0).weaken (by norm_num)⟩⟩
  have hnonneg : ∀ m : ℕ, 0 ≤ dBL (S.μ.map (fun x => (S.U m x, S.V m x)))
      ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace)) :=
    fun m => Real.iSup_nonneg fun _ => abs_nonneg _
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun m => hc.trans_le (hnonneg m),
    fun ε hε => ?_⟩
  -- the choice of `q`
  obtain ⟨q, ⟨hq0, hq1⟩, hωq, hsq⟩ :
      ∃ q, q ∈ Ioo 0 hSRB.q₀ ∧ hSRB.ω q < ε / 40 ∧ Cs * Real.sqrt q < ε / 8 := by
    have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioo 0 hSRB.q₀ := Ioo_mem_nhdsGT hSRB.q₀_pos
    have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), hSRB.ω q < ε / 40 :=
      hSRB.ω_tendsto.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ q in 𝓝[>] (0 : ℝ), Cs * Real.sqrt q < ε / 8 := by
      have : Tendsto (fun q => Cs * Real.sqrt q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto 0).const_mul Cs).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      exact this.eventually (gt_mem_nhds (by linarith))
    exact (h1.and (h2.and h3)).exists
  set ω := hSRB.ω q with hω_def
  have hω0 : 0 < ω := hSRB.ω_pos q hq0 hq1
  -- the choice of `τ`
  set D := hSRB.pesin with hD
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ, 0 < τ ∧ S.μ (D.P τ)ᶜ ≤ ENNReal.ofReal ω := by
    have hlt : 1 - ENNReal.ofReal ω < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hω0).ne'
    obtain ⟨τ, hτ1, hτ0⟩ := ((D.P_tendsto.eventually (lt_mem_nhds hlt)).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    refine ⟨τ, hτ0, ?_⟩
    rw [prob_compl_eq_one_sub (D.P_meas τ), tsub_le_iff_right]
    calc (1 : ℝ≥0∞) ≤ (1 - ENNReal.ofReal ω) + ENNReal.ofReal ω := le_tsub_add
      _ ≤ S.μ (D.P τ) + ENNReal.ofReal ω := by gcongr
      _ = ENNReal.ofReal ω + S.μ (D.P τ) := add_comm _ _
  -- the constants
  set A := h * (2 * |D.C τ|) ^ S.α * (1 - Real.exp (-(S.α * D.lam / 2)))⁻¹ with hA
  set C := hSRB.Cq q with hC
  set c := hSRB.cq q with hc_def
  have hc : 0 < c := hSRB.cq_pos q hq0 hq1
  have hA0 : 0 ≤ A := by
    have : Real.exp (-(S.α * D.lam / 2)) < 1 :=
      Real.exp_lt_one_iff.2 (by have := D.lam_pos; have := S.α_pos; nlinarith)
    exact mul_nonneg (mul_nonneg hh0 (Real.rpow_nonneg (by positivity) _))
      (inv_nonneg.2 (by linarith))
  have hδ : Tendsto (fun m : ℕ => A / Real.sqrt m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hη := tendsto_coupling_error (h := h) (C := C) hc S.α_pos
  have ev : ∀ᶠ m : ℕ in atTop, hSRB.m₀ q ≤ m ∧ hSRB.r q m < D.ξ τ ∧ 1 ≤ q * m ∧
      A / Real.sqrt m + (m : ℝ) * (h * (|C| * Real.exp (-c * m)) ^ S.α) / Real.sqrt m
        < ε / 2 := by
    refine (eventually_ge_atTop _).and (((hSRB.r_tendsto q hq0 hq1).eventually
      (gt_mem_nhds (D.ξ_pos τ hτ0))).and
      (((tendsto_natCast_atTop_atTop.const_mul_atTop hq0).eventually_ge_atTop 1).and ?_))
    have := hδ.add hη
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  filter_upwards [ev] with m ⟨hm₀, hrm, hqm, hsmall⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hqm
      linarith
    · exact h0
  set η := (m : ℝ) * (h * (|C| * Real.exp (-c * m)) ^ S.α) / Real.sqrt m with hη_def
  have hη0 : 0 ≤ η := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hh0 (Real.rpow_nonneg (by positivity) _))) (Real.sqrt_nonneg _)
  set b := ⌊q * (m : ℝ)⌋₊ with hb
  have hb1 : 1 ≤ b := Nat.le_floor (by simpa using hqm)
  have hbq : (b : ℝ) ≤ q * m := Nat.floor_le (by positivity)
  -- the pieces
  set Pd := hSRB.pieces q hq0 hq1 m hm₀ with hPd
  let _ : MeasurableSpace Pd.Ξ := Pd.mΞ
  have : IsMarkovKernel Pd.cond := Pd.cond_isMarkov
  have hdis : S.μ.restrict Pd.K = Pd.cond ∘ₘ Pd.ζ := by
    ext E hE
    rw [Measure.restrict_apply hE, Measure.bind_apply hE Pd.cond.aemeasurable]
    exact Pd.disint E hE
  have : IsFiniteMeasure Pd.ζ := by
    constructor
    have : Pd.ζ univ = S.μ.restrict Pd.K univ := by rw [hdis, Measure.comp_apply_univ]
    rw [this]
    exact measure_lt_top _ _
  have hPm := D.P_meas τ
  set G : Set Pd.Ξ := {w | 0 < Pd.cond w (D.P τ)} with hG_def
  have hG : MeasurableSet G := measurableSet_lt measurable_const (Pd.cond.measurable_coe hPm)
  have hGc : Pd.ζ Gᶜ ≤ ENNReal.ofReal ω := by
    have h1 : Gᶜ ⊆ {w | 1 ≤ Pd.cond w (D.P τ)ᶜ} := by
      intro w hw
      simp only [G, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hw
      simp [prob_compl_eq_one_sub hPm, hw]
    calc Pd.ζ Gᶜ ≤ Pd.ζ {w | 1 ≤ Pd.cond w (D.P τ)ᶜ} := measure_mono h1
      _ = 1 * Pd.ζ {w | 1 ≤ Pd.cond w (D.P τ)ᶜ} := (one_mul _).symm
      _ ≤ ∫⁻ w, Pd.cond w (D.P τ)ᶜ ∂Pd.ζ :=
        mul_meas_ge_le_lintegral₀ (Pd.cond.measurable_coe hPm.compl).aemeasurable 1
      _ = S.μ ((D.P τ)ᶜ ∩ Pd.K) := (Pd.disint _ hPm.compl).symm
      _ ≤ S.μ (D.P τ)ᶜ := measure_mono inter_subset_left
      _ ≤ ENNReal.ofReal ω := hτ
  have hKr : S.μ.real Pd.Kᶜ ≤ ω := ENNReal.toReal_le_of_le_ofReal hω0.le Pd.K_large
  have hGr : Pd.ζ.real Gᶜ ≤ ω := ENNReal.toReal_le_of_le_ofReal hω0.le hGc
  -- Step 2
  have hU := continuous_past S m
  have hVb := continuous_futureCut S b m
  have hDv : ∫ x, dist (S.V m x) (futureCut S b m x) ∂S.μ ≤ Cs * Real.sqrt q := by
    have hmc := continuous_maxS S b
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm1)
    calc ∫ x, dist (S.V m x) (futureCut S b m x) ∂S.μ
        ≤ ∫ x, S.maxS b x / Real.sqrt m ∂S.μ :=
          integral_mono (integrable_of_continuous_compact _ ((S.continuous_W m).dist hVb))
            (integrable_of_continuous_compact _ (hmc.div_const _))
            (dist_future_futureCut_le S b m)
      _ = (∫ x, S.maxS b x ∂S.μ) / Real.sqrt m := integral_div _ _
      _ ≤ Cs * Real.sqrt b / Real.sqrt m := by
          gcongr
          exact integral_maxS_le S hCs hb1 (hmax b hb1)
      _ ≤ Cs * Real.sqrt q := by
          rw [div_le_iff₀ hsm, mul_assoc, ← Real.sqrt_mul hq0.le]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbq) hCs.le
  -- Steps 1, 3, 4: the core estimate
  have hcore : ∀ F : BL1 (PathSpace × PathSpace),
      |∫ x, (F : PathSpace × PathSpace → ℝ) (S.U m x, futureCut S b m x) ∂S.μ -
        ∫ x, ∫ y, (F : PathSpace × PathSpace → ℝ) (S.U m x, futureCut S b m y) ∂S.μ ∂S.μ| ≤
      A / Real.sqrt m + (η + 2 * ω) + 4 * (ω + ω) := by
    rintro ⟨F, hF⟩
    have hFc := hF.2.continuous
    set Φ : M × M → ℝ := fun p => F (S.U m p.1, futureCut S b m p.2) with hΦ_def
    have hΦ : StronglyMeasurable Φ := (hFc.comp (hU.prodMap hVb)).stronglyMeasurable
    -- Step 1: the past is almost constant on the pieces of `G`
    have h1 : ∀ w ∈ G, ∀ᵐ x ∂(Pd.cond w), ∀ᵐ y ∂(Pd.cond w),
        |Φ (x, y) - Φ (y, y)| ≤ A / Real.sqrt m := by
      intro w hw
      obtain ⟨x₀, hx₀W, hx₀P⟩ : ∃ x₀ ∈ Pd.piece w, x₀ ∈ D.P τ := by
        by_contra hne
        push Not at hne
        have h0 : Pd.cond w {y | ¬ y ∈ Pd.piece w} = 0 := ae_iff.1 (Pd.cond_piece w)
        have hsub : D.P τ ⊆ {y | ¬ y ∈ Pd.piece w} := fun y hy hyW => hne y hyW hy
        have : Pd.cond w (D.P τ) = 0 := measure_mono_null hsub h0
        exact hw.ne' this
      have hsub : ∀ y ∈ Pd.piece w, y ∈ D.Wu x₀ (D.ξ τ) := fun y hy =>
        D.Wu_mono x₀ _ _ hrm.le (Pd.piece_sub w x₀ hx₀W hy)
      filter_upwards [Pd.cond_piece w] with x hx
      filter_upwards [Pd.cond_piece w] with y hy
      exact (abs_F_sub_le hF _ _ _).trans
        (dist_past_le_of_pesin S D hτ0 hx₀P (hsub x hx) (hsub y hy) hh0 hfh m)
    -- Step 3: the couplings
    have h2 : ∀ᵐ p ∂(Pd.ζ.prod Pd.ζ), ∀ x,
        |∫ y, Φ (x, y) ∂(Pd.cond p.1) - ∫ y, Φ (x, y) ∂(Pd.cond p.2)| ≤ η + 2 * ω := by
      filter_upwards [Pd.coupling] with p ⟨Q, hQ, hQ1, hQ2, hQE⟩
      intro x
      have := hQ
      set E : Set (M × M) := {z | ∀ i : ℕ, b ≤ i → i ≤ m →
        dist (S.T^[i] z.1) (S.T^[i] z.2) ≤ C * Real.exp (-c * m)} with hE_def
      have hEm : MeasurableSet E := by
        have : E = ⋂ i : ℕ, ⋂ (_ : b ≤ i), ⋂ (_ : i ≤ m),
            {z : M × M | dist (S.T^[i] z.1) (S.T^[i] z.2) ≤ C * Real.exp (-c * m)} := by
          ext z
          simp [E]
        rw [this]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => ?_
        exact measurableSet_le (((S.T.continuous.iterate i).comp continuous_fst).dist
          ((S.T.continuous.iterate i).comp continuous_snd)).measurable measurable_const
      have hQr : Q.real Eᶜ ≤ ω := ENNReal.toReal_le_of_le_ofReal hω0.le hQE
      set H : M → ℝ := fun y => F (S.U m x, futureCut S b m y) with hH_def
      have hHc : Continuous H := hFc.comp (continuous_const.prodMk hVb)
      have e1 : ∫ y, Φ (x, y) ∂(Pd.cond p.1) = ∫ z, H z.1 ∂Q := by
        rw [← hQ1, integral_map measurable_fst.aemeasurable hHc.aestronglyMeasurable]
      have e2 : ∫ y, Φ (x, y) ∂(Pd.cond p.2) = ∫ z, H z.2 ∂Q := by
        rw [← hQ2, integral_map measurable_snd.aemeasurable hHc.aestronglyMeasurable]
      rw [e1, e2]
      have := abs_integral_coupling_le Q hHc.stronglyMeasurable (fun y => hF.1 _) hEm hη0
        (fun z hz => (abs_F_sub_le' hF _ _ _).trans
          (dist_futureCut_le_of_close S b m z.1 z.2 hh0 (by positivity) hfh
            (fun i hi hi' => (hz i hi hi').trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))))
      linarith
    have := core_independence S.μ Pd.ζ Pd.cond Pd.K_meas hdis hG hΦ (fun p => hF.1 _)
      (div_nonneg hA0 (Real.sqrt_nonneg _)) (by linarith) h1 h2
    linarith
  -- Step 5: conclusion
  have hbound : dBL (S.μ.map (fun x => (S.U m x, S.V m x)))
      ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace)) ≤
      2 * (Cs * Real.sqrt q) + (A / Real.sqrt m + (η + 2 * ω) + 4 * (ω + ω)) := by
    unfold dBL
    refine ciSup_le fun F => ?_
    refine (abs_integral_sub_le_cut S b m F.2).trans ?_
    have := hcore F
    linarith
  refine hbound.trans_lt ?_
  linarith

end RenormalisationCLT

