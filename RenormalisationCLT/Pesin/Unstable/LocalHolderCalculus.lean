import RenormalisationCLT.Pesin.Unstable.ChartsHolder

/-! Local Hölder estimates for derivatives of compositions and inverses. -/

open Set Filter Topology

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Derivatives of compositions retain their local Hölder exponent. -/
theorem LocHolderAt.fderiv_comp {f : F → G} {g : E → F} {x : E} {β : ℝ}
    (hβ : 0 ≤ β) (hf₁ : ContDiffAt ℝ 1 f (g x)) (hg₁ : ContDiffAt ℝ 1 g x)
    (hf : LocHolderAt (fderiv ℝ f) β (g x)) (hg : LocHolderAt (fderiv ℝ g) β x) :
    LocHolderAt (fderiv ℝ (f ∘ g)) β x := by
  obtain ⟨K, V, hV, hLip⟩ := hg₁.exists_lipschitzOnWith
  have hComp := hf.comp_lipschitz hβ hg₁.continuousAt hV hLip
  refine (hComp.clm_comp hβ hg).congr ?_
  filter_upwards [hg₁.eventually (by simp),
    hg₁.continuousAt.eventually (hf₁.eventually (by simp))] with w hgw hfw
  exact (((hfw.differentiableAt one_ne_zero).hasFDerivAt.comp w
    (hgw.differentiableAt one_ne_zero).hasFDerivAt).fderiv).symm

/-- Postcomposition by a locally Lipschitz function preserves a local Hölder estimate. -/
theorem LocHolderAt.lipschitz_comp {f : F → G} {g : E → F} {x : E} {β : ℝ}
    (hg : LocHolderAt g β x) (hc : ContinuousAt g x)
    (hf : ContDiffAt ℝ 1 f (g x)) : LocHolderAt (f ∘ g) β x := by
  obtain ⟨K, V, hV, hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨C, hC, U, hU, hG⟩ := hg
  refine ⟨(K : ℝ) * C, mul_nonneg K.coe_nonneg hC, U ∩ g ⁻¹' V, inter_mem hU (hc hV),
    fun p hp q hq => ?_⟩
  calc
    _ ≤ (K : ℝ) * ‖g p - g q‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hK.dist_le_mul _ hp.2 _ hq.2
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hG p hp.1 q hq.1) K.coe_nonneg

/-- A C¹ inverse with invertible differential inherits the local Hölder
bound from the forward map. -/
theorem LocHolderAt.fderiv_inverse [CompleteSpace E] {f : E → F} {g : F → E} {x : F}
    {β : ℝ} (hβ : 0 ≤ β) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfg : Function.LeftInverse f g)
    (hInv : ∀ w, ∃ e : F ≃L[ℝ] E, HasFDerivAt g (e : F →L[ℝ] E) w)
    (hh : LocHolderAt (fderiv ℝ f) β (g x)) :
    LocHolderAt (fderiv ℝ g) β x := by
  have hfDeriv (w : F) (e : F ≃L[ℝ] E) (he : HasFDerivAt g (e : F →L[ℝ] E) w) :
      fderiv ℝ f (g w) = (e.symm : E →L[ℝ] F) := by
    have h := ((hf.differentiable one_ne_zero (g w)).hasFDerivAt.comp w he).fderiv
    rw [show f ∘ g = id from funext hfg, (hasFDerivAt_id w).fderiv] at h
    ext z
    have hz := congrArg (fun L : F →L[ℝ] F => L (e.symm z)) h
    simpa using hz.symm
  have hInvDeriv : ∀ w, ContinuousLinearMap.inverse (fderiv ℝ f (g w)) = fderiv ℝ g w := by
    intro w
    obtain ⟨e, he⟩ := hInv w
    rw [hfDeriv w e he, ContinuousLinearMap.inverse_equiv, he.fderiv]
    rfl
  obtain ⟨K, V, hV, hK⟩ := hg.contDiffAt.exists_lipschitzOnWith (x := x)
  have hH := hh.comp_lipschitz hβ hg.continuous.continuousAt hV hK
  obtain ⟨e, he⟩ := hInv x
  have hOp : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (fderiv ℝ f (g x)) :=
    hfDeriv x e he ▸ contDiffAt_map_inverse e.symm
  have hCont : ContinuousAt (fderiv ℝ f ∘ g) x :=
    ((hf.fderiv_right (by simp) : ContDiff ℝ 0 (fderiv ℝ f)).continuous.continuousAt).comp
      hg.continuous.continuousAt
  exact (hH.lipschitz_comp hCont hOp).congr (Eventually.of_forall hInvDeriv)

end RenormalisationCLT.PesinUnstable.Charts
