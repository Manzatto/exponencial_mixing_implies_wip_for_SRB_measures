import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueMass
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyChartVolume
import RenormalisationCLT.Pesin.Unstable.LeafMetricBlocks
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Comparing the dimension of a horizontal family and of its unstable leaves. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {β : ℝ} {du : ℕ}

/-- A Lipschitz horizontal parametrization that contains an intrinsic leaf
neighborhood must have parameter dimension at least the leaf dimension. -/
theorem leaf_dim_le_of_intrinsicNhd_horizontal_image
    (L : ImmersedLeaf I M β) {W : Set (Eu du)} {f : Eu du → M} {K : ℝ≥0}
    (hf : LipschitzOnWith K f W) (hNhd : L.IsIntrinsicNhd (f '' W)) : L.dim ≤ du := by
  let V := EuclideanSpace ℝ (Fin L.dim)
  obtain ⟨r, hr, hSub⟩ := hNhd
  obtain ⟨J, hJ⟩ := L.exists_norm_mfderiv_bound_on_closedBall 1
  let A := max 1 J
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let s := min 1 (r / A)
  have hs : 0 < s := lt_min zero_lt_one (div_pos hr hA)
  have hSmall : L.param ⁻¹' (f '' W) ∈ 𝓝 (0 : V) := by
    apply mem_of_superset (Metric.ball_mem_nhds _ hs)
    intro p hp
    have hp₁ : ‖p‖ < s := mem_ball_zero_iff.mp hp
    have hMem : p ∈ closedBall 0 (1 : ℝ) := mem_closedBall_zero_iff.mpr
      (hp₁.le.trans (min_le_left _ _))
    have hK (q : V) (hq : q ∈ closedBall 0 (1 : ℝ)) (v : V) :
        ‖mfderiv 𝓘(ℝ, V) I L.param q v‖ ≤ A * ‖v‖ :=
      (hJ q hq v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
    have hDist := L.edist_le_of_convex (convex_closedBall (0 : V) 1) hK
      (mem_closedBall_self zero_le_one) hMem
    rw [sub_zero] at hDist
    apply hSub
    refine ⟨p, hDist.trans_lt (ENNReal.ofReal_lt_ofReal_iff hr |>.mpr ?_), rfl⟩
    simpa only [mul_comm] using (lt_div_iff₀ hA).mp (hp₁.trans_le (min_le_right _ _))
  have hImm (p : V) (_ : p ∈ (univ : Set V)) : Injective (plaqueTangentMap I L.param p) :=
    (L.immersion p).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.injective
  have hPos : 0 < (μH[(L.dim : ℝ)] : Measure M) (f '' W) := by
    simpa only [finrank_euclideanSpace_fin] using
      hausdorffMeasure_pos_of_preimage_mem_nhds isOpen_univ L.contMDiff_param.contMDiffOn
        L.injective.injOn hImm (mem_univ (0 : V)) hSmall
  have hLower : (L.dim : ℝ≥0∞) ≤ dimH (f '' W) := by
    simpa only [NNReal.coe_natCast, ENNReal.coe_natCast] using
      (le_dimH_of_hausdorffMeasure_ne_zero (d := (L.dim : ℝ≥0)) hPos.ne')
  have hUpper : dimH (f '' W) ≤ (du : ℝ≥0∞) := by
    calc
      _ ≤ dimH W := hf.dimH_image_le
      _ ≤ dimH (univ : Set (Eu du)) := dimH_mono (subset_univ _)
      _ = du := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  exact_mod_cast hLower.trans hUpper

end RenormalisationCLT.Pesin.Maldonado
