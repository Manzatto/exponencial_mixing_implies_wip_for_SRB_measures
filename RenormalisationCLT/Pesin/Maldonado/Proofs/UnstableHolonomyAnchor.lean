import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueUniqueness

/-! Tracking the two anchor points of a true unstable holonomy pair. -/

open Set Metric MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- An interior point of an unstable chart plaque is realized throughout
the backward orbit with half of each chart radius available as a collar. -/
theorem chart_bwd_of_half_radius_unstable
    {τ γ : ℝ} (_hτ : 0 < τ) (hδγ : δ ≤ γ)
    {w : M} (hw : w ∈ C.pesinSet τ) {p : Coord du ds} (hp : p ∈ C.chartUnstable w)
    (hp₀ : ‖p‖ ≤ τ / 2)
    (hBack : ∀ u ∈ C.chartUnstable w, ∀ v ∈ C.chartUnstable w, ∀ i : ℕ,
      ‖C.bwd w i u - C.bwd w i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖) (n : ℕ) :
    ‖C.bwd w n p‖ ≤ C.rad ((⇑T.symm)^[n] w) / 2 ∧
      C.chart ((⇑T.symm)^[n] w) (C.bwd w n p) = (⇑T.symm)^[n] (C.chart w p) := by
  have hZero : (0 : Coord du ds) ∈ C.chartUnstable w :=
    ⟨0, fun k => by simp [bwd_zero_of_chart C w k]⟩
  have hNorm (i : ℕ) : ‖C.bwd w i p‖ ≤ C.rad ((⇑T.symm)^[i] w) / 2 := by
    have h := hBack p hp 0 hZero i
    rw [bwd_zero_of_chart, sub_zero, sub_zero] at h
    have hExp : Real.exp (-γ * (i : ℝ)) ≤ Real.exp (-δ * i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδγ) (Nat.cast_nonneg _))
    have hRad : Real.exp (-δ * i) * τ ≤ C.rad ((⇑T.symm)^[i] w) :=
      (mul_le_mul_of_nonneg_left hw.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hw.1 i)
    calc
      _ ≤ Real.exp (-γ * i) * ‖p‖ := h
      _ ≤ Real.exp (-δ * i) * (τ / 2) := mul_le_mul hExp hp₀ (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp (-δ * i) * τ) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hRad (by norm_num)
  refine ⟨hNorm n, chart_bwd_eq_of_ball C hw.1 (fun i => ?_) n⟩
  have hPos := C.rad_pos _ (C.symm_iterate_mem_reg hw.1 i)
  exact mem_ball_zero_iff.mpr ((hNorm i).trans_lt (half_lt_self hPos))

end RenormalisationCLT.Pesin.Maldonado
