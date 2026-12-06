import RenormalisationCLT.Pesin.UnstableHolonomyIntrinsicBalls

/-! A local model covers every true holonomy value reached from the smaller intrinsic patch. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Moving the common backward coordinate within the error of the exact
leaf still gives an input in the larger source patch. -/
theorem local_model_patch_of_intrinsic_comparison
    {p : F → M} (hp : ContMDiff 𝓘(ℝ, F) I 1 p)
    (hBound : ∀ R > (0 : ℝ), ∃ D > (0 : ℝ), ∀ x ∈ closedBall (0 : F) R, ∀ w : F,
      ‖mfderiv 𝓘(ℝ, F) I p x w‖ ≤ D * ‖w‖)
    {K : Set F} {h : F → F} {ρ r J : ℝ} (hρ : 0 < ρ)
    (e₁ e₂ φ : F ≃ₜ F) {b : F}
    (hLower : ∀ x, pullEDist I p (e₁ b) x ≤ ENNReal.ofReal (4 * ρ) →
      ENNReal.ofReal (dist (φ x) 0 / 2) ≤ pullEDist I p (e₁ b) x)
    (hUpper : ∀ x y, φ x ∈ ball 0 (24 * ρ) → φ y ∈ ball 0 (24 * ρ) →
      pullEDist I p x y ≤ ENNReal.ofReal (2 * dist (φ x) (φ y)))
    (hNear : ∀ x, pullEDist I p (e₁ b) x < ENNReal.ofReal (2 * ρ) → x ∈ ball (e₁ b) r)
    (he₁ : ContDiff ℝ 1 e₁.symm) (he₂ : ContDiff ℝ 1 e₂)
    (hDet : ∀ x, pullEDist I p (e₁ b) x < ENNReal.ofReal (2 * ρ) →
      |LinearMap.det (fderiv ℝ (e₁.symm.trans e₂) x : F →ₗ[ℝ] F)| ≤ J)
    (hShift : ∀ x ∈ K, pullEDist I p (e₁ b) x ≤ ENNReal.ofReal ρ →
      ∃ b', e₂ b' = h x ∧ dist (φ (e₁ b')) (φ x) ≤ ρ / 4) :
    ∃ (U : Set F) (f : F → F) (D : F → F →L[ℝ] F),
      MeasurableSet U ∧ U ⊆ ball (e₁ b) r ∧
      (∀ x ∈ U, pullEDist I p (e₁ b) x < ENNReal.ofReal (2 * ρ)) ∧
      InjOn f U ∧ (∀ x ∈ U, HasFDerivWithinAt f (D x) U x) ∧
      (∀ x ∈ U, |LinearMap.det (D x : F →ₗ[ℝ] F)| ≤ J) ∧
      ∀ x ∈ K, pullEDist I p (e₁ b) x ≤ ENNReal.ofReal ρ → h x ∈ f '' U := by
  let U := {x | pullEDist I p (e₁ b) x < ENNReal.ofReal (2 * ρ)}
  let f := e₁.symm.trans e₂
  have hDiff : ContDiff ℝ 1 f := he₂.comp he₁
  refine ⟨U, f, fderiv ℝ f, (isOpen_preimage_pullEDist_Iio hp hBound _ _).measurableSet,
    fun x hx => hNear x hx, fun _ hx => hx, f.injective.injOn, ?_, (fun x hx => hDet x hx), ?_⟩
  · intro x hx
    exact ((hDiff.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt
  intro x hx hxd
  obtain ⟨b', hVal, hClose⟩ := hShift x hx hxd
  have hNorm : dist (φ x) 0 ≤ 2 * ρ := by
    have hxd' := hxd.trans (ENNReal.ofReal_le_ofReal (show ρ ≤ 4 * ρ by linarith))
    have h := (ENNReal.ofReal_le_ofReal_iff hρ.le).mp ((hLower x hxd').trans hxd)
    linarith only [h]
  have h₁ : φ x ∈ ball (0 : F) (24 * ρ) := mem_ball.mpr (hNorm.trans_lt (by linarith))
  have h₂ : φ (e₁ b') ∈ ball (0 : F) (24 * ρ) := mem_ball.mpr <|
    (dist_triangle (φ (e₁ b')) (φ x) 0).trans_lt (by linarith only [hNorm, hClose, hρ])
  have hDist : pullEDist I p x (e₁ b') ≤ ENNReal.ofReal (ρ / 2) := by
    refine (hUpper x (e₁ b') h₁ h₂).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [dist_comm]
    linarith only [hClose]
  refine ⟨e₁ b', ?_, ?_⟩
  · change pullEDist I p (e₁ b) (e₁ b') < _
    calc
      _ ≤ pullEDist I p (e₁ b) x + pullEDist I p x (e₁ b') := pullEDist_triangle hp
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal (ρ / 2) := add_le_add hxd hDist
      _ = ENNReal.ofReal (ρ + ρ / 2) := (ENNReal.ofReal_add hρ.le (by positivity)).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)
  · change e₂ (e₁.symm (e₁ b')) = h x
    rwa [e₁.symm_apply_apply]

end RenormalisationCLT.Pesin
