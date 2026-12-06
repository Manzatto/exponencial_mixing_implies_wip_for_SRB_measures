import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyDistortion

/-! Summing the transverse distortion along a backward orbit. -/

open Set MeasureTheory Finset

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

private theorem sum_shift_le_of_contracting_recurrence {a d : ℕ → ℝ} {q b : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (ha : ∀ i, 0 ≤ a i) (n : ℕ)
    (hStep : ∀ i < n, a (i + 1) ≤ q * a i + b * d i) :
    (∑ i ∈ range n, a (i + 1)) ≤ (a 0 + b * ∑ i ∈ range n, d i) / (1 - q) := by
  have hShift : (∑ i ∈ range n, a (i + 1)) + a 0 = (∑ i ∈ range n, a i) + a n := by
    rw [← sum_range_succ', sum_range_succ]
  have hQ := congrArg (fun t : ℝ => q * t) hShift
  simp only [mul_add] at hQ
  have hSum : (∑ i ∈ range n, a (i + 1)) ≤ q * (∑ i ∈ range n, a i) + b * ∑ i ∈ range n, d i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i hi => hStep i (mem_range.mp hi))
  rw [le_div_iff₀ (sub_pos.mpr hq'), mul_sub, mul_one, mul_comm (∑ i ∈ range n, a (i + 1))]
  linarith only [hQ, hSum, mul_nonneg hq (ha n), mul_le_of_le_one_left (ha 0) hq'.le]

variable {du ds : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- Summable coordinate separation and contraction of the backward graph
transform bound the total logarithmic distortion of the two transversals.
The slope is evaluated in the chart at the older endpoint of each step. -/
theorem abs_sum_log_csProjected_fderiv_sub_le
    (hδ : 0 ≤ δ) (hm : 0 < C.K⁻¹ - δ)
    (x : ℕ → M) (p p' : ℕ → Coord du ds) (L L' : ℕ → Eu ds →L[ℝ] Eu du)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ)
    (hx : ∀ i < n, x i ∈ C.reg)
    (hL : ∀ i ≤ n, ‖L i‖ ≤ 1) (hL' : ∀ i ≤ n, ‖L' i‖ ≤ 1)
    (hStep : ∀ i < n,
      ‖L (i + 1) - L' (i + 1)‖ ≤
        q * ‖L i - L' i‖ + (6 * δ) * ‖p i - p' i‖ ^ C.α₂) :
    let d := ∑ i ∈ range n, ‖p i - p' i‖ ^ C.α₂
    |(∑ i ∈ range n, Real.log (|cdet (csProjected (fderiv ℝ (C.fext (x i)) (p i)) (L (i + 1)))|)) -
      (∑ i ∈ range n, Real.log (|cdet (csProjected (fderiv ℝ (C.fext (x i)) (p' i)) (L' (i + 1)))|))| ≤
      (ds : ℝ) / (C.K⁻¹ - δ) *
        (δ * d + δ * ((‖L 0 - L' 0‖ + (6 * δ) * d) / (1 - q))) := by
  intro d
  have hSlope := sum_shift_le_of_contracting_recurrence hq hq'
    (fun i => norm_nonneg (L i - L' i)) n hStep
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, (ds : ℝ) / (C.K⁻¹ - δ) *
      (δ * ‖p i - p' i‖ ^ C.α₂ + δ * ‖L (i + 1) - L' (i + 1)‖) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.mp hi
        exact abs_log_csProjected_fderiv_sub_le C (hx i hi') hδ hm _ _
          (hL _ (Nat.succ_le_iff.mpr hi')) (hL' _ (Nat.succ_le_iff.mpr hi'))
    _ = (ds : ℝ) / (C.K⁻¹ - δ) *
      (δ * d + δ * (∑ i ∈ range n, ‖L (i + 1) - L' (i + 1)‖)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSlope hδ))
      (div_nonneg (Nat.cast_nonneg _) hm.le)

end RenormalisationCLT.Pesin.Maldonado
