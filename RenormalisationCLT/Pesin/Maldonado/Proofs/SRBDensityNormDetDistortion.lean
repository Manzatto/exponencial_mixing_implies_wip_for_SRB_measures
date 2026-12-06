import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityArea
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Logarithmic distortion of the area factor of a map into an ambient space. -/

open Set MeasureTheory Metric
open scoped ENNReal NNReal MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
private theorem injective_of_conorm {A : E →L[ℝ] V} {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ≤ ‖A u‖) : Function.Injective A := by
  intro p q hpq
  have h := hA (p - q)
  rw [map_sub, hpq, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h hm) (norm_nonneg _)))

private theorem log_normDet_sub_le (A B : E →L[ℝ] V) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ≤ ‖A u‖) (hB : ∀ u, m * ‖u‖ ≤ ‖B u‖) :
    Real.log A.toLinearMap.normDet - Real.log B.toLinearMap.normDet ≤
      (Module.finrank ℝ E : ℝ) / m * ‖A - B‖ := by
  let d := Module.finrank ℝ E
  let c := 1 + ‖A - B‖ / m
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) hm.le)
  let c₀ := c.toNNReal
  have hc₀ : (c₀ : ℝ) = c := Real.coe_toNNReal _ hc.le
  have hAi := injective_of_conorm hm hA
  have hBi := injective_of_conorm hm hB
  have hPos (L : E →L[ℝ] V) (hL : Function.Injective L) : 0 < L.toLinearMap.normDet :=
    lt_of_le_of_ne (LinearMap.normDet_nonneg _)
      (Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp
        (LinearMap.ker_eq_bot.mpr hL)))
  have hDist (p q : E) : dist (A p) (A q) ≤ c * dist (B p) (B q) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    let u := p - q
    change ‖A u‖ ≤ c * ‖B u‖
    have hEq : A u = B u + (A - B) u := by simp
    have hU : ‖u‖ ≤ ‖B u‖ / m := (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hB u)
    rw [hEq]
    calc
      _ ≤ ‖B u‖ + ‖(A - B) u‖ := norm_add_le _ _
      _ ≤ ‖B u‖ + ‖A - B‖ * ‖u‖ := add_le_add le_rfl ((A - B).le_opNorm _)
      _ ≤ ‖B u‖ + ‖A - B‖ * (‖B u‖ / m) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
      _ = _ := by dsimp [c]; ring
  let U := ball (0 : E) 1
  have hVol := hausdorffMeasure_image_le_of_dist_le (K := c₀)
    (show (0 : ℝ) ≤ d by positivity) (hBi.injOn (s := U))
    (fun p _ q _ => by rw [hc₀]; exact hDist p q)
  have hUE : μH[(d : ℝ)] U ≠ 0 := (measure_ball_pos _ _ zero_lt_one).ne'
  have hUF : μH[(d : ℝ)] U ≠ ∞ := measure_ball_lt_top.ne
  have hD : A.toLinearMap.normDet ≤ c ^ d * B.toLinearMap.normDet := by
    change μH[(d : ℝ)] (A.toLinearMap '' U) ≤ _ * μH[(d : ℝ)] (B.toLinearMap '' U) at hVol
    rw [A.toLinearMap.hausdorffMeasure_image, B.toLinearMap.hausdorffMeasure_image,
      ENNReal.rpow_natCast, ← mul_assoc] at hVol
    have hC : (c₀ : ℝ≥0∞) = ENNReal.ofReal c := rfl
    rw [hC, ← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_mul (pow_nonneg hc.le _)] at hVol
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hc.le _) (hPos B hBi).le)).mp
    exact (ENNReal.mul_le_mul_iff_left hUE hUF).mp hVol
  have hLog := Real.log_le_log (hPos A hAi) hD
  rw [Real.log_mul (pow_pos hc _).ne' (hPos B hBi).ne', Real.log_pow] at hLog
  have hc' : Real.log c ≤ ‖A - B‖ / m := by
    simpa only [c, add_sub_cancel_left] using Real.log_le_sub_one_of_pos hc
  have hBound : Real.log A.toLinearMap.normDet - Real.log B.toLinearMap.normDet ≤
      (d : ℝ) * (‖A - B‖ / m) :=
    (sub_le_iff_le_add.mpr hLog).trans (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _))
  simpa only [d, div_mul_eq_mul_div, mul_div_assoc] using hBound

/-- The log area factors of two maps, measured in a common ambient frame,
differ by at most the operator perturbation times a dimension and conorm bound. -/
theorem abs_log_normDet_sub_le (A B : E →L[ℝ] V) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ≤ ‖A u‖) (hB : ∀ u, m * ‖u‖ ≤ ‖B u‖) :
    |Real.log A.toLinearMap.normDet - Real.log B.toLinearMap.normDet| ≤
      (Module.finrank ℝ E : ℝ) / m * ‖A - B‖ := by
  rw [abs_sub_le_iff]
  exact ⟨log_normDet_sub_le A B hm hA hB, by
    simpa only [norm_sub_rev] using log_normDet_sub_le B A hm hB hA⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
