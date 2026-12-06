import Mathlib

/-!
# Riemannian distance: finiteness and Lipschitz bounds

* On a connected manifold with a continuous Riemannian metric, the Riemannian extended distance
  `riemannianEDist I` is finite; this gives a `MetricSpace` structure
  (`riemannianMetricSpace`), whose topology is the manifold topology and which satisfies
  `IsRiemannianManifold I M`.
* A `C¹` map whose differential is bounded by `C` (for the Riemannian norms on the tangent spaces)
  is `C`-Lipschitz for the Riemannian distances (`riemannianEDist_map_le`).
* On a compact manifold, the differential of a `C¹` map is bounded (`exists_norm_mfderiv_le`);
  hence `C¹` maps between compact Riemannian manifolds are Lipschitz.

The proof of `riemannianEDist_map_le` and `exists_norm_mfderiv_le` follow
`LeanShared/Geometry/RiemannianDerivativeDistanceBound.lean` and
`LeanShared/Geometry/CompactRiemannianMFDeriv.lean` of
github.com/Manzatto/conditioned-stochastic-stability-hyperbolic, generalised from the model
`𝓘(ℝ, E)` to an arbitrary model with corners.
-/

open Set Filter Bundle Manifold Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Manifold

section DerivBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]

/-- A `C¹` map whose differential has norm at most `C` everywhere multiplies Riemannian
distances by at most `C`. -/
theorem riemannianEDist_map_le (f : M → N) (hf : ContMDiff I J 1 f) (C : ℝ≥0) (hC : C ≠ 0)
    (bound : ∀ x, ‖mfderiv I J f x‖ ≤ C) (x y : M) :
    riemannianEDist J (f x) (f y) ≤ C * riemannianEDist I x y := by
  have nonzero : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC
  conv_rhs => rw [riemannianEDist]
  rw [ENNReal.mul_iInf_of_ne nonzero ENNReal.coe_ne_top]
  apply le_iInf
  intro γ
  rw [ENNReal.mul_iInf_of_ne nonzero ENNReal.coe_ne_top]
  apply le_iInf
  intro hγ
  let η := γ.map hf.continuous
  have smoothη : CMDiff 1 η := hf.comp hγ
  calc
    _ ≤ ∫⁻ t, ‖mfderiv% η t 1‖ₑ := by
      rw [riemannianEDist]
      exact (iInf_le _ η).trans (iInf_le _ smoothη)
    _ ≤ ∫⁻ t, (C : ℝ≥0∞) * ‖mfderiv% γ t 1‖ₑ := by
      apply lintegral_mono
      intro t
      have derivative := mfderiv_comp t (hf.mdifferentiable (by norm_num) (γ t))
        (hγ.mdifferentiable (by norm_num) t)
      change ‖mfderiv% (f ∘ γ) t 1‖ₑ ≤ _
      rw [derivative, ContinuousLinearMap.comp_apply]
      have estimate := ((mfderiv I J f (γ t)).le_opNorm (mfderiv% γ t 1)).trans
        (mul_le_mul_of_nonneg_right (bound (γ t)) (norm_nonneg _))
      have := ENNReal.ofReal_le_ofReal estimate
      rwa [ENNReal.ofReal_mul C.coe_nonneg, ofReal_norm, ofReal_norm,
        ENNReal.ofReal_coe_nnreal] at this
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

end DerivBound

section CompactBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace J x)]

/-- Local boundedness of the differential of a `C¹` map, for the Riemannian norms. -/
theorem eventually_norm_mfderiv_le (f : M → N) (hf : ContMDiff I J 1 f) (x : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖mfderiv I J f y‖ ≤ C := by
  let e := trivializationAt E (TangentSpace I) x
  let g := trivializationAt E' (TangentSpace J) (f x)
  let A := fun y => (g.continuousLinearMapAt ℝ (f y)).comp
    ((mfderiv I J f y).comp (e.symmL ℝ y))
  let U := e.baseSet ∩ f ⁻¹' g.baseSet
  have source : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have target : f x ∈ g.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  have openU : IsOpen U := e.open_baseSet.inter (g.open_baseSet.preimage hf.continuous)
  have member : x ∈ U := ⟨source, target⟩
  have matrixContinuous : ContinuousOn A U := by
    apply continuousOn_clm_apply.mpr
    intro v
    have input : ContinuousOn (fun y => (⟨y, e.symm y v⟩ : TotalSpace E (TangentSpace I)))
        e.baseSet :=
      e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, mem_univ v⟩)
    have middle : ContinuousOn
        (fun y => tangentMap I J f (⟨y, e.symm y v⟩ : TotalSpace E (TangentSpace I)))
        e.baseSet := (hf.continuous_tangentMap le_rfl).comp_continuousOn input
    have hU : U ⊆ e.baseSet := inter_subset_left
    have coded := g.continuousOn.comp (middle.mono hU)
      (fun y hy => g.mem_source.mpr (show f y ∈ g.baseSet from hy.2))
    apply coded.snd.congr
    intro y hy
    change A y v = (g ⟨f y, (mfderiv I J f y) (e.symm y v)⟩).2
    dsimp only [A, ContinuousLinearMap.comp_apply]
    rw [e.symmL_apply hy.1]
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ g (b := f y) hy.2 _
  have matrixAt : ContinuousAt A x := matrixContinuous.continuousAt (openU.mem_nhds member)
  obtain ⟨Cs, hCs, sourceBound⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) x
  obtain ⟨Ct, hCt, targetBound⟩ :=
    eventually_norm_symmL_trivializationAt_lt E' (TangentSpace J) (f x)
  have pulledTarget := hf.continuous.continuousAt.tendsto.eventually targetBound
  have pulledBase := hf.continuous.continuousAt.tendsto.eventually
    (g.open_baseSet.mem_nhds target)
  have matrixBound := matrixAt.norm.eventually (gt_mem_nhds (lt_add_one ‖A x‖))
  refine ⟨Ct * ((‖A x‖ + 1) * Cs), by positivity, ?_⟩
  filter_upwards [sourceBound, pulledTarget, matrixBound, e.open_baseSet.mem_nhds source,
    pulledBase] with y hs ht hm hy1 hy2
  have reconstruct : mfderiv I J f y =
      (g.symmL ℝ (f y)).comp ((A y).comp (e.continuousLinearMapAt ℝ y)) := by
    ext v
    simp only [A, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hy1,
      g.symmL_continuousLinearMapAt hy2]
  rw [reconstruct]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul ht.le ?_ (norm_nonneg _) hCt.le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul hm.le hs.le (norm_nonneg _) (by positivity)

/-- On a compact manifold, the differential of a `C¹` map is bounded for the Riemannian norms. -/
theorem exists_norm_mfderiv_le [CompactSpace M] (f : M → N) (hf : ContMDiff I J 1 f) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ x, ‖mfderiv I J f x‖ ≤ C := by
  classical
  choose c hc hev using eventually_norm_mfderiv_le f hf
  have opens (x : M) : ∃ U : Set M, U ⊆ {y | ‖mfderiv I J f y‖ ≤ c x} ∧ IsOpen U ∧ x ∈ U :=
    mem_nhds_iff.mp (hev x)
  choose U hU openU memU using opens
  obtain ⟨centers, covers⟩ := isCompact_univ.elim_finite_subcover U openU
    (fun x _ => mem_iUnion.mpr ⟨x, memU x⟩)
  let C : ℝ := 1 + ∑ x ∈ centers, c x
  have hCpos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun x _ => (hc x).le))
  refine ⟨⟨C, hCpos.le⟩, hCpos, fun y => ?_⟩
  obtain ⟨x, hx, inside⟩ := mem_iUnion₂.mp (covers (mem_univ y))
  exact (hU x inside).trans ((Finset.single_le_sum (fun j _ => (hc j).le) hx).trans
    (le_add_of_nonneg_left zero_le_one))

end CompactBound

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On a connected manifold, the Riemannian extended distance is finite. -/
theorem riemannianEDist_ne_top [ConnectedSpace M] (x y : M) : riemannianEDist I x y ≠ ⊤ := by
  let S : Set M := {y | riemannianEDist I x y ≠ ⊤}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [eventually_riemannianEDist_lt I y (c := 1) one_pos] with z hz
    refine ne_top_of_le_ne_top ?_ (riemannianEDist_triangle (I := I) (x := x) (y := y) (z := z))
    exact ENNReal.add_ne_top.2 ⟨hy, (hz.trans ENNReal.one_lt_top).ne⟩
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [eventually_riemannianEDist_lt I y (c := 1) one_pos] with z hz hzS
    apply hy
    refine ne_top_of_le_ne_top ?_ (riemannianEDist_triangle (I := I) (x := x) (y := z) (z := y))
    rw [riemannianEDist_comm (x := z)]
    exact ENNReal.add_ne_top.2 ⟨hzS, (hz.trans ENNReal.one_lt_top).ne⟩
  have hx : x ∈ S := by
    change riemannianEDist I x x ≠ ⊤
    rw [riemannianEDist_self]; exact ENNReal.zero_ne_top
  have : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, hx⟩
  have hy : y ∈ S := this ▸ mem_univ y
  exact hy

variable (M) in
/-- The metric space structure given by the Riemannian distance of a connected manifold. Its
topology is (definitionally) the manifold topology. -/
@[reducible] def riemannianMetricSpace [T3Space M] [ConnectedSpace M] : MetricSpace M :=
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  EMetricSpace.toMetricSpace (fun x y => riemannianEDist_ne_top I x y)

theorem riemannianMetricSpace_edist [T3Space M] [ConnectedSpace M] (x y : M) :
    (letI := riemannianMetricSpace I M; edist x y) = riemannianEDist I x y := rfl

example [T3Space M] [ConnectedSpace M] :
    (riemannianMetricSpace I M).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› := rfl

/-- The Riemannian metric space structure satisfies `IsRiemannianManifold`. -/
theorem isRiemannianManifold_riemannianMetricSpace [T3Space M] [ConnectedSpace M] :
    letI := riemannianMetricSpace I M
    IsRiemannianManifold I M := by
  let := riemannianMetricSpace I M
  exact ⟨fun x y => rfl⟩

end Finite

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)] [IsRiemannianManifold J N]

/-- A `C¹` map between Riemannian manifolds with differential bounded by `C` is `C`-Lipschitz. -/
theorem lipschitzWith_of_norm_mfderiv_le (f : M → N) (hf : ContMDiff I J 1 f) (C : ℝ≥0)
    (hC : C ≠ 0) (bound : ∀ x, ‖mfderiv I J f x‖ ≤ C) : LipschitzWith C f := by
  intro x y
  rw [IsRiemannianManifold.out (I := I) x y, IsRiemannianManifold.out (I := J) (f x) (f y)]
  exact riemannianEDist_map_le f hf C hC bound x y

end Lipschitz

section LipschitzCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace J x)]

/-- A `C¹` map from a compact Riemannian manifold to a Riemannian manifold is Lipschitz for the
Riemannian distances. -/
theorem exists_lipschitzWith_of_contMDiff (f : M → N) (hf : ContMDiff I J 1 f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨C, hC, bound⟩ := exists_norm_mfderiv_le f hf
  exact ⟨C, lipschitzWith_of_norm_mfderiv_le f hf C hC.ne' bound⟩

end LipschitzCompact

end RenormalisationCLT.Manifold
