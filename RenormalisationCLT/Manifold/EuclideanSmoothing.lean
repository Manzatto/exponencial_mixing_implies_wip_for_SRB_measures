import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform derivative estimates for convolution against smooth kernels. -/

open ContinuousLinearMap Filter Function MeasureTheory Metric
open scoped ContDiff Convolution Topology

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {f ψ : E → ℝ}

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- All derivatives of a convolution can be taken on the smooth compactly
supported kernel, even when the original function is only locally integrable. -/
theorem iteratedFDeriv_smoothConvolution
    (hf : LocallyIntegrable f ν) (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (j : ℕ) :
    iteratedFDeriv ℝ j (f ⋆[lsmul ℝ ℝ, ν] ψ) =
      f ⋆[lsmul ℝ ℝ, ν] (iteratedFDeriv ℝ j ψ) := by
  induction j with
  | zero =>
    ext1 x
    let C := (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry
    calc
      _ = C (∫ t, f t • ψ (x - t) ∂ν) := rfl
      _ = ∫ t, C (f t • ψ (x - t)) ∂ν := (C.integral_comp_comm _).symm
      _ = _ := by simp only [convolution_def, iteratedFDeriv_zero_eq_comp,
        Function.comp_apply, lsmul_apply, map_smul, C, LinearIsometryEquiv.coe_toLinearIsometry]
  | succ j ih =>
    ext1 x
    let D := iteratedFDeriv ℝ j ψ
    let C : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) ≃L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) ℝ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).symm.toContinuousLinearEquiv
    have hD : ContDiff ℝ 1 D := hψ.iteratedFDeriv_right (by simp)
    have hD' := ((hK.iteratedFDeriv (𝕜 := ℝ) j).hasFDerivAt_convolution_right
      (lsmul ℝ ℝ) hf hD x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left]
    change C (fderiv ℝ (iteratedFDeriv ℝ j (f ⋆[lsmul ℝ ℝ, ν] ψ)) x) = _
    rw [ih, hD']
    calc
      _ = C (∫ t, f t • fderiv ℝ D (x - t) ∂ν) := rfl
      _ = ∫ t, C (f t • fderiv ℝ D (x - t)) ∂ν := by
        symm
        exact ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
          (F := ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) ℝ)
          (μ := ν) C (fun t : E => f t • fderiv ℝ D (x - t))
      _ = _ := by simp only [convolution_def, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply, lsmul_apply, map_smul, C, D, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The supremum norm of an iterated derivative is bounded by the supremum
norm of the input times the (L^1) norm of the corresponding kernel derivative. -/
theorem norm_iteratedFDeriv_smoothConvolution_le
    (hf : LocallyIntegrable f ν) (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (f ⋆[lsmul ℝ ℝ, ν] ψ) x‖ ≤
      A * ∫ t, ‖iteratedFDeriv ℝ j ψ t‖ ∂ν := by
  rw [iteratedFDeriv_smoothConvolution hf hψ hK, convolution_lsmul_swap]
  have hInt : Integrable (fun t => ‖iteratedFDeriv ℝ j ψ t‖) ν :=
    ((hψ.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hK.iteratedFDeriv (𝕜 := ℝ) j)).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hInt.const_mul A) (Eventually.of_forall fun t => ?_)
  simp only [norm_smul]
  exact mul_le_mul_of_nonneg_right (hA (x - t)) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Smooth convolution gives a uniform approximation at scale `r` with
error `H r^b`. Its derivative of order `j` costs at most `K j / r^j` times
the original supremum norm. The constants depend only on the kernel. -/
theorem exists_smoothApprox_with_derivative_bounds (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (f : E → ℝ), Continuous f → ∀ {A H b : ℝ},
        0 ≤ H → 0 < b → (∀ x, ‖f x‖ ≤ A) →
        (∀ x y, dist (f x) (f y) ≤ H * dist x y ^ b) →
        ∀ r > 0, ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
          (∀ x, dist (g x) (f x) ≤ H * r ^ b) ∧
          (∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ A * (K j / r ^ j)) := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let κ := φ.normed ν
  let K (j : ℕ) := ∫ t, ‖iteratedFDeriv ℝ j κ t‖ ∂ν
  refine ⟨K, fun j => integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro f hf A H b hH hb hA hHol r hr
  let d := Module.finrank ℝ E
  let c := (r ^ d)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos hr _)
  let ψ (x : E) := c • κ (r⁻¹ • x)
  have hψ₀ : ContDiff ℝ ∞ (fun x : E => κ (r⁻¹ • x)) :=
    φ.contDiff_normed.comp (contDiff_id.const_smul r⁻¹)
  have hψ : ContDiff ℝ ∞ ψ := hψ₀.const_smul c
  have hNonneg (x : E) : 0 ≤ ψ x := mul_nonneg hc.le (φ.nonneg_normed (μ := ν) _)
  have hSupp : support ψ ⊆ ball (0 : E) r := by
    intro x hx
    have hκ : r⁻¹ • x ∈ support κ := by
      change κ (r⁻¹ • x) ≠ 0
      intro h
      exact hx (show ψ x = 0 by simp [ψ, h])
    have hMem : r⁻¹ • x ∈ ball (0 : E) 1 := by
      simpa only [κ, φ.support_normed_eq] using hκ
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_lt_iff₀ hr, mul_one] at hMem
    exact mem_ball_zero_iff.mpr hMem
  have hKψ : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (hSupp.trans ball_subset_closedBall)
  have hMass : ∫ x, ψ x ∂ν = 1 := by
    change ∫ x, c * κ (r⁻¹ • x) ∂ν = 1
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg ν κ hr.le]
    change c * (r ^ d * ∫ x, κ x ∂ν) = 1
    rw [show (∫ x, κ x ∂ν) = 1 from φ.integral_normed (μ := ν), mul_one]
    exact inv_mul_cancel₀ (pow_ne_zero _ hr.ne')
  let g : E → ℝ := f ⋆[lsmul ℝ ℝ, ν] ψ
  have hLocal : LocallyIntegrable f ν := hf.locallyIntegrable
  refine ⟨g, hKψ.contDiff_convolution_right (lsmul ℝ ℝ) hLocal hψ, ?_, ?_⟩
  · intro x
    have hx : g x = (ψ ⋆[lsmul ℝ ℝ, ν] f : E → ℝ) x := by
      rw [show g x = (f ⋆[lsmul ℝ ℝ, ν] ψ : E → ℝ) x from rfl,
        convolution_lsmul_swap, convolution_def]
      simp only [lsmul_apply, smul_eq_mul, mul_comm]
    rw [hx]
    refine dist_convolution_le (mul_nonneg hH (Real.rpow_nonneg hr.le _)) hSupp hNonneg hMass
      hf.aestronglyMeasurable fun y hy => (hHol y x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hb.le) hH
  · intro j x
    have hDeriv (t : E) :
        iteratedFDeriv ℝ j ψ t = (c * (r⁻¹) ^ j) • iteratedFDeriv ℝ j κ (r⁻¹ • t) := by
      change iteratedFDeriv ℝ j (fun y => c • κ (r⁻¹ • y)) t = _
      rw [iteratedFDeriv_const_smul_apply' (hψ₀.of_le (by simp)).contDiffAt,
        iteratedFDeriv_comp_const_smul r⁻¹ φ.contDiff_normed, smul_smul]
    have hDerivMass : ∫ t, ‖iteratedFDeriv ℝ j ψ t‖ ∂ν = K j / r ^ j := by
      simp_rw [hDeriv, norm_smul, Real.norm_of_nonneg (mul_nonneg hc.le (pow_nonneg (inv_nonneg.mpr hr.le) _))]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg ν
        (fun t => ‖iteratedFDeriv ℝ j κ t‖) hr.le]
      change (r ^ d)⁻¹ * (r⁻¹) ^ j * (r ^ d * K j) = K j / r ^ j
      rw [inv_pow, div_eq_mul_inv]
      field_simp [hr.ne']
    simpa only [hDerivMass] using norm_iteratedFDeriv_smoothConvolution_le hLocal hψ hKψ hA j x

end RenormalisationCLT
