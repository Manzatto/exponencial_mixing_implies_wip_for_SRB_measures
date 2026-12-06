import RenormalisationCLT.Manifold.RiemannianDistance

/-! Distance estimates between a Riemannian manifold and a normed coordinate space. -/

open Set Metric Manifold MeasureTheory Bundle
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Bound the displacement in a normed coordinate space using the differential bound
on a metric ball of the manifold. -/
theorem dist_coord_le_of_norm_mfderiv_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {x y : M} {r C : ℝ}
    (hC : 0 < C) (hy : dist y x < r) (hD : ContMDiffOn I 𝓘(ℝ, V) 1 f (ball x r))
    (hbound : ∀ z ∈ ball x r, ‖(NormedSpace.fromTangentSpace (f z)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, V) f z)‖ ≤ C) :
    dist (f y) (f x) ≤ C * dist y x := by
  by_contra! h
  obtain ⟨s, hys, hs⟩ := exists_between (lt_min hy ((lt_div_iff₀' hC).2 h))
  have hsr := hs.trans_le (min_le_left _ _)
  have hsC := (lt_div_iff₀' hC).1 (hs.trans_le (min_le_right _ _))
  have hs0 : 0 ≤ s := dist_nonneg.trans hys.le
  have hdist : riemannianEDist I x y < ENNReal.ofReal s := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.2 hys
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  have hpath : MapsTo γ (Icc 0 1) (ball x r) := by
    intro t ht
    have hseg : riemannianEDist I x (γ t) ≤ pathELength I γ 0 t :=
      riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1
    rw [← IsRiemannianManifold.out (I := I), edist_dist, dist_comm] at hseg
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1
      ((hseg.trans (pathELength_mono le_rfl ht.2)).trans_lt hlen)).trans hsr
  let g := f ∘ γ
  have hg := contMDiffOn_iff_contDiffOn.mp (hD.comp hγ hpath)
  have hdistg : ENNReal.ofReal (dist (f y) (f x)) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin g (Icc 0 1) t‖ₑ := by
    rw [dist_eq_norm, ofReal_norm, ← hγ1, ← hγ0]
    exact eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hg zero_le_one
  have hgl : (∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin g (Icc 0 1) t‖ₑ) ≤
      ENNReal.ofReal C * pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hz := hpath ht
    have hfd := (hD.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt one_ne_zero
    have hγt := (hγ t ht).mdifferentiableWithinAt one_ne_zero
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc 0 1) t := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
    have hc : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, V) g (Icc 0 1) t =
        (mfderiv I 𝓘(ℝ, V) f (γ t)).comp (mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t) :=
      mfderiv_comp_mfderivWithin t hfd hγt hu
    let D := (NormedSpace.fromTangentSpace (f (γ t))).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, V) f (γ t))
    have ha : derivWithin g (Icc 0 1) t = D (mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1) := by
      have hv := congrArg
        (fun F : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, V) (g t) =>
          NormedSpace.fromTangentSpace (g t) (F 1)) hc
      rw [mfderivWithin_eq_fderivWithin] at hv
      rw [← fderivWithin_derivWithin]
      exact hv
    rw [ha]
    have hb := (D.le_opNorm
        (mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1)).trans
      (mul_le_mul_of_nonneg_right (hbound _ hz) (norm_nonneg _))
    simpa only [ENNReal.ofReal_mul hC.le, ofReal_norm] using ENNReal.ofReal_le_ofReal hb
  have hfinal := (hdistg.trans hgl).trans
    ((mul_le_mul_right hlen.le _).trans_eq (ENNReal.ofReal_mul hC.le).symm)
  exact (not_le_of_gt hsC) ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hs0)).1 hfinal)

/-- Bound the Riemannian displacement of a map from a normed coordinate ball by
the differential bound along a straight segment. -/
theorem dist_manifold_le_of_norm_mfderiv_ball {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → M} {c p q : V} {r C : ℝ}
    (hC : 0 ≤ C) (hp : p ∈ ball c r) (hq : q ∈ ball c r)
    (hD : ContMDiffOn 𝓘(ℝ, V) I 1 f (ball c r))
    (hbound : ∀ z ∈ ball c r, ‖(mfderiv 𝓘(ℝ, V) I f z).comp
      (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap‖ ≤ C) :
    dist (f p) (f q) ≤ C * dist p q := by
  let γ := ContinuousAffineMap.lineMap (R := ℝ) p q
  have hγ : MapsTo γ (Icc (0 : ℝ) 1) (ball c r) := by
    intro t ht
    simpa only [γ, ContinuousAffineMap.coe_lineMap_eq] using
      (convex_ball c r).lineMap_mem hp hq ht
  have hΓ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, V) 1 γ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mpr γ.contDiff.contDiffOn
  have hsm := hD.comp hΓ hγ
  have hlen : riemannianEDist I (f p) (f q) ≤ pathELength I (f ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength hsm (by simp [γ, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  rw [← IsRiemannianManifold.out, edist_dist, pathELength_eq_lintegral_mfderivWithin_Icc] at hlen
  have hbd : (∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ) I (f ∘ γ) (Icc 0 1) t 1‖ₑ) ≤
      ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (C * dist p q) := by
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hdiff := (hD.contMDiffAt (isOpen_ball.mem_nhds (hγ ht))).mdifferentiableAt one_ne_zero
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc 0 1) t := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
    rw [mfderiv_comp_mfderivWithin t hdiff ((hΓ t ht).mdifferentiableWithinAt one_ne_zero) hu,
      ContinuousLinearMap.comp_apply, mfderivWithin_eq_fderivWithin,
      fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht) (γ.differentiableAt)]
    let D := (mfderiv 𝓘(ℝ, V) I f (γ t)).comp
      (NormedSpace.fromTangentSpace (γ t)).symm.toContinuousLinearMap
    change ‖D (fderiv ℝ γ t 1)‖ₑ ≤ _
    have hline : fderiv ℝ γ t 1 = q - p := by simp [γ]
    rw [hline]
    have h := (D.le_opNorm (q - p)).trans
      (mul_le_mul_of_nonneg_right (hbound _ (hγ ht)) (norm_nonneg _))
    rw [← ofReal_norm, dist_comm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC dist_nonneg)).mp
  exact (hlen.trans hbd).trans_eq (by simp)

end RenormalisationCLT.Manifold
