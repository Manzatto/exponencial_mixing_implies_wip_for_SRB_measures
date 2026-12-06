import RenormalisationCLT.Manifold.NormalizedChart
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityArea
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Area of an embedded plaque in a Riemannian manifold. -/

open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The differential of a plaque parametrization with its Euclidean
parameter tangent identified with the parameter space. -/
def plaqueTangentMap (f : P → M) (x : P) : P →L[ℝ] TangentSpace I (f x) :=
  (mfderiv 𝓘(ℝ, P) I f x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

/-- The area factor of a plaque parametrization in the Riemannian metric. -/
def plaqueAreaJacobian (f : P → M) (x : P) : ℝ :=
  (plaqueTangentMap I f x).toLinearMap.normDet

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- An immersive plaque has positive Riemannian area factor. -/
theorem plaqueAreaJacobian_pos {f : P → M} {x : P}
    (hD : Function.Injective (plaqueTangentMap I f x)) : 0 < plaqueAreaJacobian I f x := by
  have hker : LinearMap.ker (plaqueTangentMap I f x).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hD
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _)
    (Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp hker))

section Transport

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ F H')
  {N : Type*} [MetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]

/-- The Jacobian of a differentiable map in the tangent directions of a
plaque. The tangent plane is the range of the parametrization derivative. -/
def plaqueTransportJacobian (f : P → M) (T : M → N) (x : P) : ℝ :=
  ((mfderiv I I' T (f x)).toLinearMap.domRestrict
    (plaqueTangentMap I f x).toLinearMap.range).normDet

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [I.Boundaryless] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [RiemannianBundle (fun x : N ↦ TangentSpace I' x)] in
/-- The differential of a transported plaque is the composition of the
ambient differential and the plaque differential. -/
theorem plaqueTangentMap_comp {f : P → M} {T : M → N} {x : P}
    (hf : MDifferentiableAt 𝓘(ℝ, P) I f x) (hT : MDifferentiableAt I I' T (f x)) :
    plaqueTangentMap I' (T ∘ f) x =
      (mfderiv I I' T (f x)).comp (plaqueTangentMap I f x) := by
  unfold plaqueTangentMap
  rw [mfderiv_comp x hT hf]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The area factor after transport is the tangential Jacobian times the
original area factor. The norms use the metrics at both ends. -/
theorem plaqueAreaJacobian_comp {f : P → M} {T : M → N} {x : P}
    (hf : MDifferentiableAt 𝓘(ℝ, P) I f x) (hT : MDifferentiableAt I I' T (f x)) :
    plaqueAreaJacobian I' (T ∘ f) x =
      plaqueTransportJacobian I I' f T x * plaqueAreaJacobian I f x := by
  unfold plaqueAreaJacobian plaqueTransportJacobian
  rw [plaqueTangentMap_comp I I' hf hT]
  exact LinearMap.normDet_comp _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The tangential Jacobian is the ratio of the output and input area factors
when both use the same Euclidean parameters. -/
theorem plaqueTransportJacobian_eq_div {f : P → M} {T : M → N} {x : P}
    (hf : MDifferentiableAt 𝓘(ℝ, P) I f x) (hT : MDifferentiableAt I I' T (f x))
    (hD : Function.Injective (plaqueTangentMap I f x)) :
    plaqueTransportJacobian I I' f T x =
      plaqueAreaJacobian I' (T ∘ f) x / plaqueAreaJacobian I f x := by
  exact (eq_div_iff (plaqueAreaJacobian_pos I hD).ne').mpr (plaqueAreaJacobian_comp I I' hf hT).symm

end Transport

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The area factor of a continuously differentiable parametrization is
continuous, by the continuous Riemannian inner products in its Gram matrix. -/
theorem continuousOn_plaqueAreaJacobian {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U) : ContinuousOn (plaqueAreaJacobian I f) U := by
  let b := stdOrthonormalBasis ℝ P
  let v (i : Fin (Module.finrank ℝ P)) (p : P) := plaqueTangentMap I f p (b i)
  have hv (i : Fin (Module.finrank ℝ P)) :
      ContinuousOn (fun p => (v i p : TangentBundle I M)) U := by
    let S (p : P) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P)).symm (p, b i)
    have hS : Continuous S :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    intro p hp
    have h := (hf.contMDiffAt (hU.mem_nhds hp)).continuousAt_tangentMap
      (x₀ := S p) le_rfl
    exact h.comp_continuousWithinAt hS.continuousAt.continuousWithinAt
  let G (p : P) := Matrix.gram ℝ (fun i => v i p)
  have hG : ContinuousOn G U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hv i).inner_bundle (hv j)
  have hEq (p : P) : plaqueAreaJacobian I f p = Real.sqrt (G p).det := by
    have h := (plaqueTangentMap I f p).toLinearMap.normDet_sq_eq_det_gram b
    change plaqueAreaJacobian I f p ^ 2 = (G p).det at h
    rw [← h]
    exact (Real.sqrt_sq (LinearMap.normDet_nonneg _)).symm
  have hDet := continuous_id.matrix_det.comp_continuousOn hG
  simpa only [Function.comp_def, id_eq, ← hEq] using
    Real.continuous_sqrt.comp_continuousOn hDet

private theorem normDet_comp_linearIsometry {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : P →ₗ[ℝ] V) (B : V →ₗᵢ[ℝ] W) :
    (B.toLinearMap ∘ₗ A).normDet = A.normDet := by
  rw [LinearMap.normDet_comp]
  change (B.comp A.range.subtypeₗᵢ).toLinearMap.normDet * A.normDet = _
  rw [LinearIsometry.normDet_eq_one, one_mul]

/-- Area formula for an injective `C¹` immersion into a Riemannian manifold.
Hausdorff measure uses the ambient Riemannian metric and the dimension of the
parameter space. -/
theorem hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M]
    {f : P → M} {U : Set P} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U)
    (hInj : InjOn f U) (hDeriv : ∀ x ∈ U, Function.Injective (plaqueTangentMap I f x)) :
    ∀ s ⊆ U, MeasurableSet s →
      μH[(Module.finrank ℝ P : ℝ)] (f '' s) =
        ∫⁻ p in s, ENNReal.ofReal (plaqueAreaJacobian I f p)
          ∂(μH[(Module.finrank ℝ P : ℝ)] : Measure P) := by
  have hEmbed := ContinuousOn.measurableEmbedding hU.measurableSet hf.continuousOn hInj
  refine hausdorffMeasure_image_eq_lintegral_of_linear_models (V := E)
    hU.measurableSet hEmbed (continuousOn_plaqueAreaJacobian I hU hf)
    (fun x hx => plaqueAreaJacobian_pos I (hDeriv x hx)) ?_
  · intro k hk x hx
    let l := Real.sqrt k
    have hl : 1 < l := (Real.lt_sqrt zero_le_one).mpr (by simpa using hk)
    have hl₀ : 0 ≤ l := (zero_lt_one.trans hl).le
    have hll : l * l = k := Real.mul_self_sqrt (zero_lt_one.trans hk).le
    obtain ⟨c, W, hW, hxW, hc, hDc, hMetric⟩ :=
      Manifold.exists_almostIsometric_tangent_coordinates (I := I) (f x) hl
    let j : TangentSpace I (f x) ≃ₗᵢ[ℝ] E :=
      (stdOrthonormalBasis ℝ (TangentSpace I (f x))).repr.trans (stdOrthonormalBasis ℝ E).repr.symm
    have hfAt := hf.contMDiffAt (hU.mem_nhds hx)
    have hComp : ContDiffAt ℝ 1 (c ∘ f) x := contMDiffAt_iff_contDiffAt.mp (hc.comp x hfAt)
    have hDf : fderiv ℝ (c ∘ f) x = plaqueTangentMap I f x := by
      have hh := mfderiv_comp x (hc.mdifferentiableAt one_ne_zero) (hfAt.mdifferentiableAt one_ne_zero)
      rw [mfderiv_eq_fderiv] at hh
      apply ContinuousLinearMap.ext
      intro w
      have he := congrArg
        (fun L : TangentSpace 𝓘(ℝ, P) x →L[ℝ] TangentSpace 𝓘(ℝ, TangentSpace I (f x)) ((c ∘ f) x) =>
          NormedSpace.fromTangentSpace ((c ∘ f) x) (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))) hh
      have he' := congrArg (fun L : TangentSpace I (f x) →L[ℝ] TangentSpace I (f x) =>
        L ((plaqueTangentMap I f x) w)) hDc
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply, plaqueTangentMap,
        Function.comp_apply] using he.trans he'
    have hStrict := hComp.hasStrictFDerivAt_fderiv (by norm_num)
    rw [hDf] at hStrict
    let A := j.toLinearIsometry.toContinuousLinearMap ∘L plaqueTangentMap I f x
    have hAS : HasStrictFDerivAt (j ∘ c ∘ f) A x :=
      j.toLinearIsometry.toContinuousLinearMap.hasStrictFDerivAt.comp x hStrict
    have hAi : Function.Injective A := j.injective.comp (hDeriv x hx)
    obtain ⟨W', hW', hxW', hDist⟩ :=
      exists_local_distance_comparison_of_hasStrictFDerivAt hAS hAi hl
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp
      (hfAt.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW))
    have hJac : A.toLinearMap.normDet = plaqueAreaJacobian I f x :=
      normDet_comp_linearIsometry (plaqueTangentMap I f x).toLinearMap j.toLinearIsometry
    refine ⟨A, W' ∩ ball x r, hAi, hW'.inter isOpen_ball, ⟨hxW', mem_ball_self hr⟩,
      hJac, fun p hp q hq => ?_⟩
    have hM := hMetric (f p) (hrW hp.2.2) (f q) (hrW hq.2.2)
    have hD := hDist p hp.2.1 q hq.2.1
    change dist (j (c (f p))) (j (c (f q))) ≤ _ ∧ _ ≤ l * dist (j (c (f p))) (j (c (f q))) at hD
    rw [j.isometry.dist_eq] at hD
    exact ⟨hM.2.trans ((mul_le_mul_of_nonneg_left hD.1 hl₀).trans_eq (by rw [← mul_assoc, hll])),
      hD.2.trans ((mul_le_mul_of_nonneg_left hM.1 hl₀).trans_eq (by rw [← mul_assoc, hll]))⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
