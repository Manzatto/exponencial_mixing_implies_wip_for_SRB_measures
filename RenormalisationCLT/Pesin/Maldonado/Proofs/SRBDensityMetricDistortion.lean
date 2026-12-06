import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityNormDetDistortion

/-! Comparing plaque area factors across distinct ambient inner products. -/

open Function MeasureTheory Metric Set
open scoped ENNReal NNReal MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {P V W : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace P] [BorelSpace P]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]

/-- A one-sided distortion estimate for lengths gives the corresponding
estimate on the area factors, even in different ambient tangent spaces. -/
theorem normDet_le_of_norm_le (A : P →L[ℝ] V) (B : P →L[ℝ] W)
    (hBi : Injective B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ u, ‖A u‖ ≤ c * ‖B u‖) :
    A.toLinearMap.normDet ≤ c ^ (Module.finrank ℝ P) * B.toLinearMap.normDet := by
  let d := Module.finrank ℝ P
  let c₀ := c.toNNReal
  have hc₀ : (c₀ : ℝ) = c := Real.coe_toNNReal _ hc
  let U := ball (0 : P) 1
  have hVol := hausdorffMeasure_image_le_of_dist_le (f := A) (K := c₀)
    (show (0 : ℝ) ≤ d by positivity) (hBi.injOn (s := U)) (fun p _ q _ => by
      rw [hc₀, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
      exact h (p - q))
  have hUE : μH[(d : ℝ)] U ≠ 0 := (measure_ball_pos _ _ zero_lt_one).ne'
  have hUF : μH[(d : ℝ)] U ≠ ∞ := measure_ball_lt_top.ne
  change μH[(d : ℝ)] (A.toLinearMap '' U) ≤ _ * μH[(d : ℝ)] (B.toLinearMap '' U) at hVol
  rw [A.toLinearMap.hausdorffMeasure_image, B.toLinearMap.hausdorffMeasure_image,
    ENNReal.rpow_natCast, ← mul_assoc] at hVol
  have hC : (c₀ : ℝ≥0∞) = ENNReal.ofReal c := rfl
  rw [hC, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (pow_nonneg hc _)] at hVol
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hc _)
    (LinearMap.normDet_nonneg _))).mp
  exact (ENNReal.mul_le_mul_iff_left hUE hUF).mp hVol

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace V] [BorelSpace V] in
private theorem normDet_pos_of_injective (A : P →L[ℝ] V) (hA : Injective A) :
    0 < A.toLinearMap.normDet :=
  lt_of_le_of_ne (LinearMap.normDet_nonneg _)
    (Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp (LinearMap.ker_eq_bot.mpr hA)))

/-- Comparing tangent lengths to a factor of `1 + ε` bounds the difference of
the logarithmic plaque area factors by the plaque dimension times `ε`. -/
theorem abs_log_normDet_sub_le_of_norm_comparison (A : P →L[ℝ] V) (B : P →L[ℝ] W)
    (hAi : Injective A) (hBi : Injective B) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u, ‖A u‖ ≤ (1 + ε) * ‖B u‖ ∧ ‖B u‖ ≤ (1 + ε) * ‖A u‖) :
    |Real.log A.toLinearMap.normDet - Real.log B.toLinearMap.normDet| ≤
      (Module.finrank ℝ P : ℝ) * ε := by
  have hApos := normDet_pos_of_injective A hAi
  have hBpos := normDet_pos_of_injective B hBi
  have hc : 0 < 1 + ε := add_pos_of_pos_of_nonneg zero_lt_one hε
  have hlog : Real.log (1 + ε) ≤ ε := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hc
  have hAB := Real.log_le_log hApos (normDet_le_of_norm_le A B hBi hc.le
    (fun u => (h u).1))
  have hBA := Real.log_le_log hBpos (normDet_le_of_norm_le B A hAi hc.le
    (fun u => (h u).2))
  rw [Real.log_mul (pow_pos hc _).ne' hBpos.ne', Real.log_pow] at hAB
  rw [Real.log_mul (pow_pos hc _).ne' hApos.ne', Real.log_pow] at hBA
  have hBound := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ P))
  exact abs_sub_le_iff.mpr ⟨(sub_le_iff_le_add.mpr hAB).trans hBound,
    (sub_le_iff_le_add.mpr hBA).trans hBound⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
