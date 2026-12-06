import RenormalisationCLT.Manifold.ChartMetric

/-! A local metric bound controls the differential of a map into a Riemannian manifold. -/

open Set Filter Metric Manifold Bundle
open scoped Topology Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Near a point, a normalized chart has differential the identity there
and has arbitrarily small excess in its Lipschitz bound. -/
private theorem exists_normalized_chart (y : M) {k : ℝ} (hk : 1 < k) :
    ∃ f : M → TangentSpace I y, MDifferentiableAt I 𝓘(ℝ, TangentSpace I y) f y ∧
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, TangentSpace I y) f y) = ContinuousLinearMap.id ℝ (TangentSpace I y) ∧
      ∀ᶠ z in 𝓝 y, dist (f z) (f y) ≤ k * dist z y := by
  let e := trivializationAt E (TangentSpace I) y
  let A := e.symmL ℝ y
  let f := A ∘ extChartAt I y
  have hSrc : (chartAt H y).source ∈ 𝓝 y := chart_source_mem_nhds H y
  have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I y) 1 A := contMDiff_iff_contDiff.mpr A.contDiff
  have hf : ContMDiffOn I 𝓘(ℝ, TangentSpace I y) 1 f (chartAt H y).source :=
    hA.comp_contMDiffOn contMDiffOn_extChartAt
  have hEq (z : M) (hz : z ∈ (chartAt H y).source) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, TangentSpace I y) f z) = A.comp (e.continuousLinearMapAt ℝ z) := by
    unfold f
    rw [mfderiv_comp z (hA.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_extChartAt hz), mfderiv_eq_fderiv, A.fderiv,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hz]
    rfl
  have hy : y ∈ (chartAt H y).source := mem_chart_source H y
  refine ⟨f, (hf.contMDiffAt hSrc).mdifferentiableAt one_ne_zero, ?_, ?_⟩
  · rw [hEq y hy]
    ext v
    exact e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' y) v
  · have hnear := eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) y hk
    have hN : {z | z ∈ (chartAt H y).source ∧ ‖A.comp (e.continuousLinearMapAt ℝ z)‖ < k} ∈ 𝓝 y :=
      inter_mem hSrc hnear
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hN
    filter_upwards [ball_mem_nhds y hr] with z hz
    apply dist_coord_le_of_norm_mfderiv_ball (show 0 < k by linarith) (mem_ball.mp hz)
      (hf.mono (fun p hp => (hBall hp).1))
    intro u hu
    rw [hEq u (hBall hu).1]
    exact (hBall hu).2.le

/-- The norm of the differential of a map into a Riemannian manifold is bounded
by any local radial Lipschitz constant at the point. -/
theorem norm_mfderiv_le_of_eventually_dist_le {f : V → M} {p : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f p) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ᶠ v in 𝓝 p, dist (f v) (f p) ≤ K * ‖v - p‖) :
    ‖(mfderiv 𝓘(ℝ, V) I f p).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap‖ ≤ K := by
  let D : V →L[ℝ] TangentSpace I (f p) :=
    (mfderiv 𝓘(ℝ, V) I f p).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap
  change ‖D‖ ≤ K
  have hb (k : ℝ) (hk : 1 < k) : ‖D‖ ≤ k * K := by
    obtain ⟨g, hg, hgD, hgLip⟩ := exists_normalized_chart (I := I) (f p) hk
    have hD : fderiv ℝ (g ∘ f) p = D := by
      have h := mfderiv_comp p hg hf
      rw [mfderiv_eq_fderiv] at h
      ext v
      have he := congrArg (fun L : TangentSpace 𝓘(ℝ, V) p →L[ℝ]
          TangentSpace 𝓘(ℝ, TangentSpace I (f p)) ((g ∘ f) p) =>
        NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ f) p)
          (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))) h
      have he' := congrArg (fun L : TangentSpace I (f p) →L[ℝ] TangentSpace I (f p) =>
        L (D v)) hgD
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply, D, Function.comp_apply] using
        he.trans he'
    rw [← hD]
    apply norm_fderiv_le_of_lip' ℝ (mul_nonneg (by linarith) hK)
    filter_upwards [hLip, hf.continuousAt.eventually hgLip] with v hv hv'
    rw [← dist_eq_norm]
    exact hv'.trans ((mul_le_mul_of_nonneg_left hv (by linarith)).trans_eq (by ring))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let k := 1 + ε / (K + 1)
  have hk : 1 < k := lt_add_of_pos_right _ (div_pos hε (by linarith))
  refine (hb k hk).trans ?_
  have hDen : 0 < K + 1 := by linarith
  have h : ε * K / (K + 1) ≤ ε := (div_le_iff₀ hDen).mpr (by nlinarith)
  dsimp [k]
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith only [h]

end RenormalisationCLT.Manifold
