import RenormalisationCLT.Pesin.UnstableHolonomyIntrinsicBalls
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyTransversalMetric
import RenormalisationCLT.Manifold.RiemannianDerivative

/-! Intrinsic coordinates on each localized backward transverse sheet. -/

open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {ds : ℕ}

set_option maxHeartbeats 650000 in
/-- A global smooth immersion parameter has finite local length bounds on
every bounded set of Euclidean parameters. -/
theorem exists_mfderiv_bound_on_transverse_closedBall {f : Eu ds → M}
    (hf : ContMDiff 𝓘(ℝ, Eu ds) I 1 f) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ x ∈ closedBall (0 : Eu ds) R, ∀ w : Eu ds,
      ‖mfderiv 𝓘(ℝ, Eu ds) I f x w‖ ≤ B * ‖w‖ := by
  let b := stdOrthonormalBasis ℝ (Eu ds)
  let v (i : Fin (Module.finrank ℝ (Eu ds))) (x : Eu ds) := plaqueTangentMap I f x (b i)
  have hV (i : Fin (Module.finrank ℝ (Eu ds))) :
      Continuous (fun x => (v i x : TangentBundle I M)) := by
    let s (x : Eu ds) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Eu ds)).symm (x, b i)
    have hS : Continuous s := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Eu ds)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact (hf.continuous_tangentMap le_rfl).comp hS
  have hN (i : Fin (Module.finrank ℝ (Eu ds))) : Continuous (fun x => ‖v i x‖) := by
    convert ((hV i).inner_bundle (hV i)).sqrt using 1
  have hMax (i : Fin (Module.finrank ℝ (Eu ds))) :
      ∃ B : ℝ, ∀ x ∈ closedBall (0 : Eu ds) R, ‖v i x‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Eu ds) R).image (hN i)).bddAbove
    exact ⟨B, fun x hx => hB (mem_image_of_mem _ hx)⟩
  choose B hB using hMax
  let K := ∑ i, max (B i) 0
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  refine ⟨K + 1, by linarith, fun x hx w => ?_⟩
  have hCoef (i : Fin (Module.finrank ℝ (Eu ds))) : ‖b.repr w i‖ ≤ ‖w‖ := by
    rw [b.repr_apply_apply]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [b.orthonormal.norm_eq_one i, one_mul]
  change ‖plaqueTangentMap I f x w‖ ≤ (K + 1) * ‖w‖
  calc
    _ = ‖∑ i, b.repr w i • v i x‖ := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, v]
    _ ≤ ∑ i, ‖b.repr w i • v i x‖ := norm_sum_le _ _
    _ ≤ ∑ i, max (B i) 0 * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm (max (B i) 0)]
      exact mul_le_mul (hCoef i) ((hB i x hx).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg w)
    _ = K * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

set_option synthInstance.maxHeartbeats 120000 in
/-- The normalized backward graph gives coordinates on an intrinsic ball.
Local agreement of the global immersion with the model graph suffices. -/
theorem exists_intrinsic_coordinates_of_transverse_graph
    {f p : Eu ds → M} (hf : ContMDiff 𝓘(ℝ, Eu ds) I 1 f)
    {c : Eu ds} {ρ t m : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hSize : 24 * ρ ≤ m * t) (L : Eu ds ≃L[ℝ] Eu ds)
    (hLower : ∀ w, m * ‖w‖ ≤ ‖L w‖)
    (e : Eu ds ≃ₜ Eu ds) (he : ContDiff ℝ 1 e) (he' : ContDiff ℝ 1 e.symm)
    (hLocal : EqOn (f ∘ e) p (ball c t))
    (hTangent : ∀ a ∈ ball c t, ∀ w,
      ‖L w‖ / 2 ≤ ‖plaqueTangentMap I p a w‖ ∧
        ‖plaqueTangentMap I p a w‖ ≤ 2 * ‖L w‖) :
    ∃ φ : Eu ds ≃ₜ Eu ds, (∀ u, φ (e u) = L (u - c)) ∧
      (∀ x, pullEDist I f (e c) x ≤ ENNReal.ofReal (4 * ρ) → ‖φ x‖ ≤ 8 * ρ) ∧
      (∀ x y, pullEDist I f (e c) x ≤ ENNReal.ofReal (4 * ρ) →
        pullEDist I f (e c) y ≤ ENNReal.ofReal (4 * ρ) →
        ENNReal.ofReal (dist (φ x) (φ y) / 2) ≤ pullEDist I f x y ∧
          pullEDist I f x y ≤ ENNReal.ofReal (2 * dist (φ x) (φ y))) ∧
      ∀ x y, φ x ∈ ball 0 (24 * ρ) → φ y ∈ ball 0 (24 * ρ) →
        pullEDist I f x y ≤ ENNReal.ofReal (2 * dist (φ x) (φ y)) := by
  let S := L.symm.toHomeomorph.trans (Homeomorph.addRight c)
  let Q := S.trans e
  have hS (u : Eu ds) : S u = L.symm u + c := rfl
  have hS₀ : S 0 = c := by simp [hS]
  have hQ₀ : Q 0 = e c := by
    change e (S 0) = e c
    rw [hS₀]
  have hSD : ContDiff ℝ 1 S := L.symm.contDiff.add contDiff_const
  have hSD' : ContDiff ℝ 1 S.symm := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQD : ContMDiff 𝓘(ℝ, Eu ds) 𝓘(ℝ, Eu ds) 1 Q :=
    (he.comp hSD).contMDiff
  have hQD' : ContMDiff 𝓘(ℝ, Eu ds) 𝓘(ℝ, Eu ds) 1 Q.symm :=
    (hSD'.comp he').contMDiff
  have hNorm (a : Eu ds) (ha : a ∈ ball (0 : Eu ds) (24 * ρ)) (w : Eu ds) :
      ‖w‖ / 2 ≤ ‖mfderiv 𝓘(ℝ, Eu ds) I (f ∘ Q) a w‖ ∧
        ‖mfderiv 𝓘(ℝ, Eu ds) I (f ∘ Q) a w‖ ≤ 2 * ‖w‖ := by
    have hSa : S a ∈ ball c t := by
      apply mem_ball.mpr
      rw [hS, dist_eq_norm, add_sub_cancel_right]
      apply (lt_of_mul_lt_mul_left · hm.le)
      have ha' := mem_ball_zero_iff.mp ha
      exact (hLower (L.symm a)).trans_lt (by
        rw [L.apply_symm_apply]
        exact ha'.trans_le hSize)
    have hEq : f ∘ e =ᶠ[𝓝 (S a)] p := hLocal.eventuallyEq_of_mem (isOpen_ball.mem_nhds hSa)
    have hComp : mfderiv 𝓘(ℝ, Eu ds) I (f ∘ Q) a =
        (mfderiv 𝓘(ℝ, Eu ds) I (f ∘ e) (S a)).comp (mfderiv 𝓘(ℝ, Eu ds) 𝓘(ℝ, Eu ds) S a) := by
      exact mfderiv_comp a (hf.comp he.contMDiff |>.mdifferentiableAt one_ne_zero)
        (hSD.differentiable one_ne_zero a).mdifferentiableAt
    have hDS : fderiv ℝ S a = L.symm.toContinuousLinearMap :=
      ((L.symm : Eu ds →L[ℝ] Eu ds).hasFDerivAt.add_const c).fderiv
    rw [hComp, mfderiv_eq_fderiv, hDS]
    have hNormEq :
        ‖mfderiv 𝓘(ℝ, Eu ds) I (f ∘ e) (S a) (L.symm w)‖ =
          ‖plaqueTangentMap I p (S a) (L.symm w)‖ := by
      unfold plaqueTangentMap
      change ‖mfderiv 𝓘(ℝ, Eu ds) I (f ∘ e) (S a) (L.symm w)‖ =
        ‖mfderiv 𝓘(ℝ, Eu ds) I p (S a) (L.symm w)‖
      have hNormCast {x y : M} (h : x = y) (z : TangentSpace I x) :
          ‖tangentSpaceCast I x y z‖ = ‖z‖ := by
        subst y
        rfl
      rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Eu ds)) (I' := I) hEq]
      exact hNormCast (hLocal hSa).symm _
    change ‖w‖ / 2 ≤ ‖mfderiv 𝓘(ℝ, Eu ds) I (f ∘ e) (S a) (L.symm w)‖ ∧
      ‖mfderiv 𝓘(ℝ, Eu ds) I (f ∘ e) (S a) (L.symm w)‖ ≤ 2 * ‖w‖
    rw [hNormEq]
    simpa only [L.apply_symm_apply] using hTangent (S a) hSa (L.symm w)
  have hSmooth := hf.comp hQD
  have hDist (a b : Eu ds) : pullEDist I (f ∘ Q) a b = pullEDist I f (Q a) (Q b) :=
    pullEDist_comp_smooth_equiv f Q hQD hQD' a b
  have hBall (x : Eu ds) (hx : pullEDist I f (e c) x ≤ ENNReal.ofReal (4 * ρ)) :
      pullEDist I (f ∘ Q) 0 (Q.symm x) ≤ ENNReal.ofReal (4 * ρ) := by
    rwa [hDist, hQ₀, Q.apply_symm_apply]
  refine ⟨Q.symm, ?_, ?_, ?_, ?_⟩
  · intro u
    have hAt : Q (L (u - c)) = e u := by
      change e (S (L (u - c))) = e u
      rw [hS, L.symm_apply_apply, sub_add_cancel]
    rw [← hAt, Q.symm_apply_apply]
  · intro x hx
    have h := le_pullEDist_of_ball hSmooth (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (R := 24 * ρ) (c := 0) (fun a ha w => by simpa [div_eq_inv_mul] using (hNorm a ha w).1)
      0 (Q.symm x)
    rw [dist_self, sub_zero, sub_zero] at h
    have hMin := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 4 * ρ by positivity)).mp (h.trans (hBall x hx))
    exact (min_le_iff.mp (show min ‖Q.symm x‖ (24 * ρ) ≤ 8 * ρ by linarith)).resolve_right (by linarith)
  · intro x y hx hy
    have h := pullEDist_comparison_of_normalized_ball hSmooth hρ hNorm (hBall x hx) (hBall y hy)
    rwa [hDist, Q.apply_symm_apply, Q.apply_symm_apply] at h
  · intro x y hx hy
    have h := pullEDist_le_of_convex hSmooth (convex_ball (0 : Eu ds) (24 * ρ)) hx hy
      (fun a ha w => (hNorm a ha w).2)
    rw [hDist, Q.apply_symm_apply, Q.apply_symm_apply, ← dist_eq_norm, dist_comm] at h
    exact h

end RenormalisationCLT.Pesin.Maldonado
