import RenormalisationCLT.Pesin.Regularity.HigherHolder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The inverse of a locally (C^{k,α}) homeomorphism. -/

open Set Filter Function
open scoped ContDiff Topology

namespace RenormalisationCLT.PesinUnstable.Charts.ContDiffLocHolderAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} {x : E}

theorem holder_succ_iff {f : E → F} {k : ℕ} :
    LocHolderAt (iteratedFDeriv ℝ (k + 1) f) α x ↔
      LocHolderAt (iteratedFDeriv ℝ k (fderiv ℝ f)) α x := by
  have hNorm (a b : E) :
      ‖iteratedFDeriv ℝ (k + 1) f a - iteratedFDeriv ℝ (k + 1) f b‖ =
        ‖iteratedFDeriv ℝ k (fderiv ℝ f) a - iteratedFDeriv ℝ k (fderiv ℝ f) b‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    let A := (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
    change ‖A (iteratedFDeriv ℝ k (fderiv ℝ f) a) -
      A (iteratedFDeriv ℝ k (fderiv ℝ f) b)‖ = _
    rw [← A.map_sub, A.norm_map]
  simp only [LocHolderAt, HolderOn, hNorm]

theorem derivative {f : E → F} {k : ℕ} (hf : ContDiffLocHolderAt (k + 1) α f x) :
    ContDiffLocHolderAt k α (fderiv ℝ f) x := by
  refine ⟨hf.contDiffAt.fderiv_right ?_, holder_succ_iff.mp hf.holder⟩
  exact_mod_cast Nat.lt_succ_self k

/-- A local inverse has the same Hölder exponent on its last derivative.
The derivative of the forward map must be invertible at the base point. -/
theorem symm [CompleteSpace E] (e : E ≃ₜ F) {k : ℕ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : ContDiffLocHolderAt (k + 1) α e x)
    {D : E ≃L[ℝ] F} (hD : HasFDerivAt e (D : E →L[ℝ] F) x) :
    ContDiffLocHolderAt (k + 1) α e.symm (e x) := by
  have hInv : ContDiffAt ℝ (k + 1 : ℕ) e.symm (e x) := by
    apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (mem_univ _)
    · change HasFDerivAt e (D : E →L[ℝ] F) (e.symm (e x))
      rwa [e.symm_apply_apply]
    · change ContDiffAt ℝ (k + 1 : ℕ) e (e.symm (e x))
      rw [e.symm_apply_apply]
      exact hf.contDiffAt
  have hOne : (1 : ℕ∞ω) ≤ (↑(k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos k
  have hInv₁ : ContDiffAt ℝ 1 e.symm (e x) := hInv.of_le hOne
  have hInvK := from_contDiffAt_succ hα.2 hInv
  have hDiff : ContDiffLocHolderAt k α (fderiv ℝ e) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact hf.derivative
  have hComp := comp hα hDiff hInvK (Or.inr hInv₁)
  have hOperator : ContDiffAt ℝ (k + 1 : ℕ) ContinuousLinearMap.inverse
      ((fderiv ℝ e ∘ e.symm) (e x)) := by
    rw [Function.comp_apply, e.symm_apply_apply, hD.fderiv]
    exact contDiffAt_map_inverse D
  have hOperator₁ : ContDiffAt ℝ 1 ContinuousLinearMap.inverse
      ((fderiv ℝ e ∘ e.symm) (e x)) := hOperator.of_le hOne
  have hCompInv := comp hα (from_contDiffAt_succ hα.2 hOperator) hComp (Or.inl hOperator₁)
  refine ⟨hInv, holder_succ_iff.mpr (hCompInv.holder.congr ?_)⟩
  have hDf : ContinuousAt (fderiv ℝ e) x := hf.derivative.contDiffAt.continuousAt
  have hUnits : ∀ᶠ y in 𝓝 x, ∃ Dy : E ≃L[ℝ] F, (Dy : E →L[ℝ] F) = fderiv ℝ e y := by
    have hNear : {L : E →L[ℝ] F | ∃ Dy : E ≃L[ℝ] F, (Dy : E →L[ℝ] F) = L} ∈ 𝓝 (fderiv ℝ e x) := by
      rw [hD.fderiv]
      exact D.nhds
    exact hDf.preimage_mem_nhds hNear
  have hSmooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 e y :=
    (hf.contDiffAt.of_le hOne).eventually (by simp)
  have hEq : ContinuousLinearMap.inverse ∘ (fderiv ℝ e ∘ e.symm) =ᶠ[𝓝 (e x)]
      fderiv ℝ e.symm := by
    have hAt : Tendsto (⇑e.symm) (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.symm_apply_apply] using (e.symm.continuous.continuousAt (x := e x)).tendsto
    filter_upwards [hAt.eventually hUnits, hAt.eventually hSmooth] with y ⟨Dy, hDy⟩ hy
    have hDy' : HasFDerivAt e (Dy : E →L[ℝ] F) (e.symm y) :=
      hDy ▸ hy.differentiableAt_one.hasFDerivAt
    have hInvDy := (e.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ y) hDy').fderiv
    rw [comp_apply, comp_apply, ← hDy, ContinuousLinearMap.inverse_equiv]
    exact hInvDy.symm
  exact hEq.iteratedFDeriv ℝ k

end RenormalisationCLT.PesinUnstable.Charts.ContDiffLocHolderAt
