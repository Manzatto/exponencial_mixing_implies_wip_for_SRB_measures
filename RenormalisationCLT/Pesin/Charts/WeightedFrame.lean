import RenormalisationCLT.Pesin.Charts.LyapunovNorm

/-! Orthonormal coordinates for the weighted quadratic norms used in Lyapunov charts. -/

open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {F V : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option linter.style.haveILetI false in
/-- Summable weighted squares of linear images, with a positive injective first term,
define an inner product. The resulting norm is Euclidean in a suitable linear frame. -/
theorem exists_frame_weighted_norm [FiniteDimensional ℝ F]
    (L : ℕ → F →ₗ[ℝ] V) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hw0 : 0 < w 0) (hL0 : Function.Injective (L 0))
    (hfin : ∀ v, (∑' n, ENNReal.ofReal (w n * ‖L n v‖ ^ 2)) ≠ ∞) :
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₗ[ℝ] F, ∀ z,
      ‖z‖ = Real.sqrt (∑' n, ENNReal.ofReal (w n * ‖L n (e z)‖ ^ 2)).toReal := by
  have hsquare (v : F) : Summable (fun n => w n * ‖L n v‖ ^ 2) := by
    let f : ℕ → ℝ≥0 := fun n => ⟨w n * ‖L n v‖ ^ 2, mul_nonneg (hw n) (sq_nonneg _)⟩
    have hf (n : ℕ) : ENNReal.ofReal (w n * ‖L n v‖ ^ 2) = f n := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    have hv := hfin v
    simp_rw [hf] at hv
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hv
  let B : F → F → ℕ → ℝ := fun v u n => w n * ⟪L n v, L n u⟫_ℝ
  have hB (v u : F) : Summable (B v u) := by
    apply Summable.of_norm_bounded ((hsquare v).add (hsquare u))
    intro n
    change ‖w n * ⟪L n v, L n u⟫_ℝ‖ ≤ w n * ‖L n v‖ ^ 2 + w n * ‖L n u‖ ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw n), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw n)
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖L n v‖ - ‖L n u‖)])
  have hdiag (v : F) : (∑' n, B v v n) = ∑' n, w n * ‖L n v‖ ^ 2 := by
    simp only [B, real_inner_self_eq_norm_sq]
  let c : InnerProductSpace.Core ℝ F :=
    { inner := fun v u => ∑' n, B v u n
      conj_inner_symm := by
        intro v u
        simp only [RCLike.conj_to_real, B]
        exact tsum_congr fun n => by rw [real_inner_comm]
      re_inner_nonneg := by
        intro v
        change 0 ≤ ∑' n, B v v n
        rw [hdiag]
        exact tsum_nonneg fun n => mul_nonneg (hw n) (sq_nonneg _)
      add_left := by
        intro v u z
        rw [← (hB v z).tsum_add (hB u z)]
        exact tsum_congr fun n => by simp [B, inner_add_left, mul_add]
      smul_left := by
        intro v u t
        rw [RCLike.conj_to_real, ← tsum_mul_left]
        exact tsum_congr fun n => by simp [B, real_inner_smul_left, mul_left_comm]
      definite := by
        intro v hz
        rw [hdiag] at hz
        have h0 := (hsquare v).le_tsum 0 (fun n _ => mul_nonneg (hw n) (sq_nonneg _))
        rw [hz] at h0
        have hz' : ‖L 0 v‖ ^ 2 = 0 := by
          exact (nonpos_of_mul_nonpos_right h0 hw0).antisymm (sq_nonneg _)
        exact hL0 (by simpa only [map_zero] using norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz')) }
  letI : InnerProductSpace.Core ℝ F := c
  letI : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ F)
  let e := (stdOrthonormalBasis ℝ F).repr.symm
  refine ⟨e.toLinearEquiv, fun z => ?_⟩
  calc
    ‖z‖ = ‖e z‖ := (e.norm_map z).symm
    _ = Real.sqrt (‖e z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (∑' n, B (e z) (e z) n) := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
      rfl
    _ = _ := by
      rw [hdiag, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_ofReal (mul_nonneg (hw _) (sq_nonneg _)), e,
        LinearIsometryEquiv.coe_toLinearEquiv]

end RenormalisationCLT.PesinCharts
