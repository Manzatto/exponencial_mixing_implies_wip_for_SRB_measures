import RenormalisationCLT.Manifold.MetricDerivative

/-! Almost isometric local coordinates for the Riemannian metric. -/

open Set Filter Topology Metric Manifold Bundle
open scoped Topology Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Riemannian distance between nearby pairs is comparable to distance in
normalized tangent coordinates, with arbitrarily small multiplicative error.
The differential at the reference point is the identity. -/
theorem exists_almostIsometric_tangent_coordinates (x : M) {k : ℝ} (hk : 1 < k) :
    ∃ (f : M → TangentSpace I x) (W : Set M), IsOpen W ∧ x ∈ W ∧
      ContMDiffAt I 𝓘(ℝ, TangentSpace I x) 1 f x ∧
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, TangentSpace I x) f x) =
        ContinuousLinearMap.id ℝ (TangentSpace I x) ∧
      ∀ y ∈ W, ∀ z ∈ W, dist (f y) (f z) ≤ k * dist y z ∧
        dist y z ≤ k * dist (f y) (f z) := by
  let ξ := trivializationAt E (TangentSpace I) x
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  let A := (ξ.continuousLinearEquivAt ℝ x hx).symm
  let f : M → TangentSpace I x := A ∘ extChartAt I x
  let g : TangentSpace I x → M := (extChartAt I x).symm ∘ A.symm
  have hA : (A : E →L[ℝ] TangentSpace I x) = ξ.symmL ℝ x := by
    ext v
    exact congrFun (Trivialization.symm_continuousLinearEquivAt_eq ξ hx) v
  have hAi : (A.symm : TangentSpace I x →L[ℝ] E) = ξ.continuousLinearMapAt ℝ x := by
    ext v
    exact congrFun (Trivialization.coe_continuousLinearEquivAt_eq ξ hx) v
  have hSrc : (chartAt H x).source ∈ 𝓝 x := chart_source_mem_nhds H x
  have hAsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) 1 A :=
    contMDiff_iff_contDiff.mpr A.contDiff
  have hAis : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) 1 A.symm :=
    contMDiff_iff_contDiff.mpr A.symm.contDiff
  have hF : ContMDiffOn I 𝓘(ℝ, TangentSpace I x) 1 f (chartAt H x).source :=
    hAsmooth.comp_contMDiffOn contMDiffOn_extChartAt
  have hG : ContMDiffOn 𝓘(ℝ, TangentSpace I x) I 1 g
      (A.symm ⁻¹' (extChartAt I x).target) :=
    (contMDiffOn_extChartAt_symm x).comp hAis.contMDiffOn (fun _ h => h)
  have hFD (y : M) (hy : y ∈ (chartAt H x).source) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, TangentSpace I x) f y) =
          (ξ.symmL ℝ x).comp (ξ.continuousLinearMapAt ℝ y) := by
    unfold f
    rw [mfderiv_comp y (hAsmooth.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_extChartAt hy), mfderiv_eq_fderiv, A.fderiv,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hy, hA]
    rfl
  have hGD (v : TangentSpace I x) (hv : A.symm v ∈ (extChartAt I x).target) :
      (mfderiv 𝓘(ℝ, TangentSpace I x) I g v).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.toContinuousLinearMap =
          (ξ.symmL ℝ (g v)).comp (ξ.continuousLinearMapAt ℝ x) := by
    have hy : g v ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hv
    have hv' : extChartAt I x (g v) = A.symm v :=
      (extChartAt I x).right_inv hv
    have hd := TangentBundle.symmL_trivializationAt (I := I) hy
    rw [hv', ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at hd
    have hDiff := ((contMDiffOn_extChartAt_symm x).contMDiffAt
      (extChartAt_target_mem_nhds' hv)).mdifferentiableAt (n := 1) one_ne_zero
    unfold g
    rw [mfderiv_comp v hDiff
      (hAis.mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv, A.symm.fderiv, hAi, ← hd]
    rfl
  have hfAt := hF.contMDiffAt hSrc
  have hfx : g (f x) = x := by
    simp only [f, g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      extChartAt_to_inv]
  have hGAt : ContinuousAt g (f x) := by
    have hT : A.symm (f x) = extChartAt I x x := A.symm_apply_apply _
    have h : ContinuousAt (extChartAt I x).symm (A.symm (f x)) := by
      rw [hT]
      exact continuousAt_extChartAt_symm x
    exact h.comp A.symm.continuous.continuousAt
  have hFNear : {y | y ∈ (chartAt H x).source ∧
      ‖(ξ.symmL ℝ x).comp (ξ.continuousLinearMapAt ℝ y)‖ < k} ∈ 𝓝 x :=
    inter_mem hSrc (eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x hk)
  have hGNear₁ : {v | A.symm v ∈ (extChartAt I x).target} ∈ 𝓝 (f x) := by
    have hv : A.symm (f x) = extChartAt I x x := A.symm_apply_apply _
    exact A.symm.continuous.continuousAt.preimage_mem_nhds (hv ▸ extChartAt_target_mem_nhds x)
  have hGNear₂ : {v | ‖(ξ.symmL ℝ (g v)).comp (ξ.continuousLinearMapAt ℝ x)‖ < k} ∈ 𝓝 (f x) := by
    have h := eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x hk
    have h' : {y | ‖(ξ.symmL ℝ y).comp (ξ.continuousLinearMapAt ℝ x)‖ < k} ∈ 𝓝 (g (f x)) := by
      rwa [hfx]
    exact hGAt.preimage_mem_nhds h'
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hFNear
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp (inter_mem hGNear₁ hGNear₂)
  have hFt : f ⁻¹' ball (f x) s ∈ 𝓝 x :=
    hfAt.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hs)
  obtain ⟨t, ht, htB⟩ := Metric.mem_nhds_iff.mp hFt
  let a := min t (r / 4)
  have ha : 0 < a := lt_min ht (by positivity)
  have ha₁ : a ≤ t := min_le_left _ _
  have ha₂ : a ≤ r / 4 := min_le_right _ _
  have hRev (y : M) (hy : y ∈ ball x a) : g (f y) = y := by
    have hy' : y ∈ ball x r := ball_subset_ball (by linarith) hy
    exact (by
      simp only [f, g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I x).left_inv (by rw [extChartAt_source]; exact (hrB hy').1))
  refine ⟨f, ball x a, isOpen_ball, mem_ball_self ha, hfAt, ?_, ?_⟩
  · rw [hFD x (mem_chart_source H x)]
    ext u
    exact ξ.symmL_continuousLinearMapAt hx u
  · intro y hy z hz
    have hSmall : ball z (r / 2) ⊆ ball x r := by
      intro w hw
      rw [mem_ball] at hw hz ⊢
      exact (dist_triangle w z x).trans_lt (by linarith)
    have hDist : dist y z < r / 2 := by
      have h := dist_triangle_right y z x
      rw [mem_ball] at hy hz
      linarith
    have hD := hF.mono (fun v hv => (hrB (hSmall hv)).1)
    have hK : 0 < k := zero_lt_one.trans hk
    constructor
    · apply dist_coord_le_of_norm_mfderiv_ball hK hDist hD
      intro v hv
      have h := hrB (hSmall hv)
      rw [hFD v h.1]
      exact h.2.le
    · have hyS := htB (ball_subset_ball ha₁ hy)
      have hzS := htB (ball_subset_ball ha₁ hz)
      have hG' : ContMDiffOn 𝓘(ℝ, TangentSpace I x) I 1 g (ball (f x) s) :=
        hG.mono (fun w hw => (hsB hw).1)
      have hLip := dist_manifold_le_of_norm_mfderiv_ball (I := I) (f := g) hK.le hyS hzS hG' (fun w hw => by
        have h := hsB hw
        rw [hGD w h.1]
        exact h.2.le)
      rwa [hRev y hy, hRev z hz] at hLip

end RenormalisationCLT.Manifold
