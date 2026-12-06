import Mathlib

/-! Polynomial bounds for the scale on which the pivot label is constant. -/

open Filter Topology

namespace RenormalisationCLT.PesinCharts

/-- Turn a polynomial bound on the Hölder constant of the scores into a
power-law distance scale on a regular block. -/
theorem exists_pivot_scale {C α m k : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hm : 1 ≤ m) (hk : k + 1 ≤ m * α) :
    ∃ a > 0, a ≤ 1 ∧ ∀ L ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), t < a * L ^ (-m) →
      t < L⁻¹ ∧ C * L ^ k * t ^ α < L⁻¹ := by
  have hc : ContinuousAt (fun t : ℝ => C * t ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, C * t ^ α < 1 / 2 :=
    hc.eventually_lt_const (by simp [Real.zero_rpow hα.ne'])
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hnear
  let a := min 1 (r / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haMem : a ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha]
    exact (min_le_right _ _).trans_lt (by linarith)
  have haC := hs haMem
  refine ⟨a, ha, ha₁, ?_⟩
  intro L hL t ht hclose
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hPow : L ^ (-m) ≤ L⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  constructor
  · exact hclose.trans_le ((mul_le_of_le_one_left (Real.rpow_nonneg hLp.le _) ha₁).trans hPow)
  · have htPow : t ^ α ≤ a ^ α * L ^ (-(m * α)) := by
      have h := Real.rpow_le_rpow ht hclose.le hα.le
      rwa [Real.mul_rpow ha.le (Real.rpow_nonneg hLp.le _), ← Real.rpow_mul hLp.le, neg_mul] at h
    calc
      C * L ^ k * t ^ α ≤ (C * a ^ α) * (L ^ k * L ^ (-(m * α))) := by
        exact (mul_le_mul_of_nonneg_left htPow (mul_nonneg hC (Real.rpow_nonneg hLp.le _))).trans_eq (by ring)
      _ ≤ (C * a ^ α) * L⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (Real.rpow_nonneg ha.le _))
        rw [← Real.rpow_add hLp, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ < 1 * L⁻¹ := mul_lt_mul_of_pos_right (haC.trans (by norm_num : (1 / 2 : ℝ) < 1))
        (inv_pos.mpr hLp)
      _ = _ := one_mul _

/-- The projection Hölder constant is bounded by a cubic function of the
comparison on the regular block. -/
theorem projection_holder_constant_le_cubic {L β B₀ a : ℝ} (hL : 1 ≤ L)
    (hβ : β ≤ 1) (hB₀ : 0 ≤ B₀) :
    let E := Real.sqrt 2
    2 * (E * L) ^ 3 * Real.exp a + 2 * (E * L) ^ 2 * (B₀ + 2 * L ^ β) ≤
      (2 * E ^ 3 * Real.exp a + 2 * E ^ 2 * (B₀ + 2)) * L ^ 3 := by
  intro E
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hβL : L ^ β ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL hβ).trans_eq (Real.rpow_one _)
  have hB : B₀ + 2 * L ^ β ≤ (B₀ + 2) * L := by
    calc
      _ ≤ B₀ * L + 2 * L := add_le_add (le_mul_of_one_le_right hB₀ hL)
        (mul_le_mul_of_nonneg_left hβL (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ 2 * (E * L) ^ 3 * Real.exp a + 2 * (E * L) ^ 2 * ((B₀ + 2) * L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = _ := by ring

end RenormalisationCLT.PesinCharts
