import RenormalisationCLT.Pesin.Unstable.LeafMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.VectorBundle.Riemannian

/-! Uniformly small intrinsic balls from the ambient chart estimates. -/

open Set Filter Topology Metric Manifold MeasureTheory Bundle
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.ImmersedLeaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {β : ℝ} (L : ImmersedLeaf I M β)

/-- On a disk where the ambient distance from the centre bounds the parameter
norm below, an intrinsic path that exits that disk pays at least its radial
distance from the centre. -/
theorem radial_le_edist {k R : ℝ} (hR : 0 ≤ R)
    (hLower : ∀ u ∈ closedBall 0 R, k * ‖u‖ ≤ dist (L.param 0) (L.param u))
    (u : EuclideanSpace ℝ (Fin L.dim)) :
    ENNReal.ofReal (k * min ‖u‖ R) ≤ L.edist 0 u := by
  by_contra! h
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_pullEDist_lt h
  have hc := intermediate_value_Icc zero_le_one (f := fun t => ‖γ t‖) hγ.continuousOn.norm
  have hm : min ‖u‖ R ∈ Icc ‖γ 0‖ ‖γ 1‖ := by
    rw [hγ0, hγ1, norm_zero]
    exact ⟨le_min (norm_nonneg _) hR, min_le_left _ _⟩
  obtain ⟨t, ht, hEq⟩ := hc hm
  change ‖γ t‖ = min ‖u‖ R at hEq
  have htR : γ t ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hEq.trans_le (min_le_right _ _))
  have hdist := ENNReal.ofReal_le_ofReal (hLower _ htR)
  rw [hEq, ← edist_dist, IsRiemannianManifold.out (I := I)] at hdist
  have hp : riemannianEDist I (L.param 0) (L.param (γ t)) ≤ pathELength I (L.param ∘ γ) 0 t :=
    riemannianEDist_le_pathELength (L.contMDiff_param.comp_contMDiffOn
      (hγ.mono (Icc_subset_Icc_right ht.2))) (congrArg L.param hγ0) rfl ht.1
  exact (not_lt_of_ge (hdist.trans (hp.trans (pathELength_mono le_rfl ht.2)))) hlen

/-- The parameter bound for a small intrinsic open ball. -/
theorem ball_subset_image_of_radial {k R r : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    (hLower : ∀ u ∈ closedBall 0 R, k * ‖u‖ ≤ dist (L.param 0) (L.param u))
    (hr : r ≤ k * R) : L.ball r ⊆ L.param '' Metric.ball 0 (r / k) := by
  rintro _ ⟨u, hu, rfl⟩
  have hh := ((ENNReal.ofReal_lt_ofReal_iff').mp
    ((L.radial_le_edist hR hLower u).trans_lt hu)).1
  refine ⟨u, mem_ball_zero_iff.mpr ((lt_div_iff₀ hk).mpr ?_), rfl⟩
  rw [mul_min_of_nonneg _ _ hk.le] at hh
  simpa only [mul_comm] using (min_lt_iff.mp hh).resolve_right (not_lt.mpr hr)

/-- The radial ambient comparison and a differential upper bound imply
compactness and embeddedness of the closed intrinsic ball. -/
theorem isEmbeddedDisc_of_radial {k R r K : ℝ} (hk : 0 < k) (hR : 0 < R) (hr₀ : 0 ≤ r)
    (hLower : ∀ u ∈ closedBall 0 R, k * ‖u‖ ≤ dist (L.param 0) (L.param u))
    (hUpper : ∀ u ∈ closedBall 0 R, ∀ v : EuclideanSpace ℝ (Fin L.dim),
      ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param u v‖ ≤ K * ‖v‖)
    (hr : r < k * R) : L.IsEmbeddedDisc r := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin L.dim)) R
  let g (b : EuclideanSpace ℝ (Fin L.dim)) := (L.edist 0 b).toReal
  have hfin (b : EuclideanSpace ℝ (Fin L.dim)) (hb : b ∈ B) : L.edist 0 b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (L.edist_le_of_convex (convex_closedBall _ _) hUpper (mem_closedBall_self hR.le) hb)
  have hLip : LipschitzOnWith (Real.toNNReal K) g B := by
    apply LipschitzOnWith.of_le_add_mul' K
    intro b hb b' hb'
    have h := (L.edist_triangle 0 b' b).trans
      (add_le_add le_rfl (L.edist_le_of_convex (convex_closedBall _ _) hUpper hb' hb))
    have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin b' hb', ENNReal.ofReal_ne_top⟩) h
    have hK : 0 ≤ K * ‖b - b'‖ := (norm_nonneg _).trans (hUpper b hb (b - b'))
    rw [ENNReal.toReal_add (hfin b' hb') ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hK] at h₁
    simpa [g, dist_eq_norm] using h₁
  have hSub : L.closedBallParam r ⊆ B := by
    intro u hu
    have h := (ENNReal.ofReal_le_ofReal_iff hr₀).mp ((L.radial_le_edist hR.le hLower u).trans hu)
    rw [mul_min_of_nonneg _ _ hk.le] at h
    have hu' : k * ‖u‖ ≤ r := (min_le_iff.mp h).resolve_right (not_le.mpr hr)
    exact mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left (hu'.trans hr.le) hk)
  have heq : L.closedBallParam r = B ∩ g ⁻¹' Iic r := by
    ext u
    refine ⟨fun hu => ⟨hSub hu, ENNReal.toReal_le_of_le_ofReal hr₀ hu⟩, fun ⟨hu, hv⟩ => ?_⟩
    change L.edist 0 u ≤ ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (hfin u hu)]
    exact ENNReal.ofReal_le_ofReal hv
  have hc : IsCompact (L.closedBallParam r) := by
    rw [heq]
    exact (isCompact_closedBall 0 R).of_isClosed_subset
      (hLip.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic)
      inter_subset_left
  refine ⟨hc, ?_⟩
  have := isCompact_iff_compactSpace.mp hc
  exact ((L.contMDiff_param.continuous.comp continuous_subtype_val).isClosedEmbedding
    (L.injective.comp Subtype.val_injective)).isEmbedding

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem exists_norm_mfderiv_bound_on_closedBall (R : ℝ) :
    ∃ K : ℝ, ∀ u ∈ closedBall 0 R, ∀ v : EuclideanSpace ℝ (Fin L.dim),
      ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param u v‖ ≤ K * ‖v‖ := by
  let V := EuclideanSpace ℝ (Fin L.dim)
  let D (u : V) : V →L[ℝ] TangentSpace I (L.param u) :=
    (mfderiv 𝓘(ℝ, V) I L.param u).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap
  let A (p : V × V) : TangentBundle I M := ⟨L.param p.1, D p.1 p.2⟩
  have hA : Continuous A := (L.contMDiff_param.continuous_tangentMap le_rfl).comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous
  have hNorm : Continuous (fun p : V × V => ‖D p.1 p.2‖) := by
    have h := Real.continuous_sqrt.comp (hA.inner_bundle hA)
    convert h using 1
    ext p
    simp only [Function.comp_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm]
  obtain ⟨K, hK⟩ := (((isCompact_closedBall (0 : V) R).prod
    (isCompact_closedBall (0 : V) 1)).image hNorm).bddAbove
  refine ⟨K, fun u hu v => ?_⟩
  change ‖D u v‖ ≤ K * ‖v‖
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : V := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  have hwU : (u, w) ∈ closedBall (0 : V) R ×ˢ closedBall (0 : V) 1 :=
    ⟨hu, mem_closedBall_zero_iff.mpr hw.le⟩
  have hb : ‖D u w‖ ≤ K := hK (mem_image_of_mem _ hwU)
  have he : ‖v‖ • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
  calc
    _ = ‖D u (‖v‖ • w)‖ := congrArg (fun z : V => ‖D u z‖) he.symm
    _ = ‖v‖ * ‖D u w‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hvn.le]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb hvn.le

end RenormalisationCLT.Pesin.ImmersedLeaf
