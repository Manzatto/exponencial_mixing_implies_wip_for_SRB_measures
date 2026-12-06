import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCollaredMetric

/-! Comparing transverse tangent norms after normalizing the differential at the centre. -/

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {P E V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A uniform relative bound for the ordinary chart metric and a small
perturbation of a transverse differential give a relative tangent-norm bound. -/
theorem transverse_tangent_norm_comparison (A : E →L[ℝ] V) (B : E →L[ℝ] W)
    (D N : P →L[ℝ] E) {e m s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (hDiff : ‖D - N‖ ≤ e) (hSmall : ‖B‖ * e ≤ s * m)
    (hLower : ∀ w, m * ‖w‖ ≤ ‖B (N w)‖)
    (hMetric : ∀ w, ‖A w‖ ≤ (1 + s) * ‖B w‖ ∧ ‖B w‖ ≤ (1 + s) * ‖A w‖)
    (w : P) :
    ‖A (D w)‖ ≤ ((1 + s) * (1 + s)) * ‖B (N w)‖ ∧
      ‖B (N w)‖ ≤ ((1 + s) / (1 - s)) * ‖A (D w)‖ := by
  have hs0 : 0 ≤ 1 + s := by positivity
  have hErr : ‖B (D w) - B (N w)‖ ≤ s * ‖B (N w)‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖B‖ * ‖(D - N) w‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (e * ‖w‖) := mul_le_mul_of_nonneg_left
        (((D - N).le_opNorm w).trans (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _))) (norm_nonneg _)
      _ ≤ (s * m) * ‖w‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLower w) hs
  constructor
  · have hUp := norm_le_norm_sub_add (B (D w)) (B (N w))
    calc
      _ ≤ (1 + s) * ‖B (D w)‖ := (hMetric (D w)).1
      _ ≤ (1 + s) * ((1 + s) * ‖B (N w)‖) := mul_le_mul_of_nonneg_left (by linarith only [hErr, hUp]) hs0
      _ = _ := by ring
  · have hLo := norm_le_norm_sub_add (B (N w)) (B (D w))
    rw [norm_sub_rev] at hLo
    have hLo' : (1 - s) * ‖B (N w)‖ ≤ ‖B (D w)‖ := by linarith only [hErr, hLo]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hs₁), mul_comm ‖B (N w)‖]
    exact hLo'.trans (hMetric (D w)).2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ds : ℕ}

/-- Normalize a transverse parameter by the norm induced by its frozen
injective differential. -/
theorem exists_normalizing_transversalEquiv (D : (EuclideanSpace ℝ (Fin ds)) →L[ℝ] F) (hD : Function.Injective D) :
    ∃ L : (EuclideanSpace ℝ (Fin ds)) ≃L[ℝ] (EuclideanSpace ℝ (Fin ds)), ∀ w, ‖L w‖ = ‖D w‖ := by
  let K := D.toLinearMap.range
  let Q : (EuclideanSpace ℝ (Fin ds)) →ₗ[ℝ] K := D.toLinearMap.rangeRestrict
  have hQ : Function.Bijective Q := by
    constructor
    · intro w u h
      exact hD (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, Subtype.ext hw⟩
  let e := LinearEquiv.ofBijective Q hQ
  have hDim : Module.finrank ℝ K = ds := e.finrank_eq.symm.trans finrank_euclideanSpace_fin
  let r : EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin ds)) := by
    rw [hDim]
    exact LinearIsometryEquiv.refl ℝ ((EuclideanSpace ℝ (Fin ds)))
  let J := (stdOrthonormalBasis ℝ K).repr.trans r
  refine ⟨e.toContinuousLinearEquiv.trans J.toContinuousLinearEquiv, ?_⟩
  intro w
  change ‖J (e w)‖ = _
  rw [J.norm_map]
  rfl

end RenormalisationCLT.Pesin.Maldonado
