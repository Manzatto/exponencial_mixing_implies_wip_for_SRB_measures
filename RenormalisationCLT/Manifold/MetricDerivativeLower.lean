import RenormalisationCLT.Manifold.NormalizedChart
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! A local metric lower bound controls the differential from below. -/

open Set Filter Metric Manifold Bundle
open scoped Topology Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Manifold

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem le_norm_apply_of_eventually_norm_le {f : V → W} {p : V}
    {D : V →L[ℝ] W} (hD : HasFDerivAt f D p) {m : ℝ}
    (hM : ∀ᶠ q in 𝓝 p, m * ‖q - p‖ ≤ ‖f q - f p‖) (v : V) :
    m * ‖v‖ ≤ ‖D v‖ := by
  have hT : Tendsto (fun t : ℝ => ‖t⁻¹ • (f (p + t • v) - f p)‖) (𝓝[>] 0) (𝓝 ‖D v‖) :=
    (hD.hasLineDerivAt v).tendsto_slope_zero_right.norm
  have hP : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have h : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 (p + (0 : ℝ) • v)) :=
      (show Continuous (fun t : ℝ => p + t • v) by fun_prop).continuousAt
    simpa using h.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hT
  filter_upwards [hP.eventually hM, self_mem_nhdsWithin] with t ht ht'
  have hpos : 0 < t := ht'
  have h := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le] at h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  convert h using 1
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A local radial lower bound in Riemannian distance gives the same bound
in the derivative at the center. -/
theorem mul_norm_le_mfderiv_apply_of_eventually_le_dist {f : V → M} {p : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f p) {m : ℝ}
    (hM : ∀ᶠ q in 𝓝 p, m * ‖q - p‖ ≤ dist (f q) (f p)) (v : V) :
    m * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, V) I f p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v)‖ := by
  let D : V →L[ℝ] TangentSpace I (f p) :=
    (mfderiv 𝓘(ℝ, V) I f p).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap
  change m * ‖v‖ ≤ ‖D v‖
  have hbound (k : ℝ) (hk : 1 < k) : m * ‖v‖ ≤ k * ‖D v‖ := by
    obtain ⟨g, U, hU, hpU, hg, hgD, hgDist⟩ :=
      exists_almostIsometric_tangent_coordinates (I := I) (f p) hk
    have hg' := hg.mdifferentiableAt one_ne_zero
    have hD : fderiv ℝ (g ∘ f) p = D := by
      have h := mfderiv_comp p hg' hf
      rw [mfderiv_eq_fderiv] at h
      ext w
      have he := congrArg (fun L : TangentSpace 𝓘(ℝ, V) p →L[ℝ]
          TangentSpace 𝓘(ℝ, TangentSpace I (f p)) ((g ∘ f) p) =>
        NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ f) p)
          (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w))) h
      have he' := congrArg (fun L : TangentSpace I (f p) →L[ℝ] TangentSpace I (f p) =>
        L (D w)) hgD
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply, D, Function.comp_apply] using
        he.trans he'
    have hFD := (mdifferentiableAt_iff_differentiableAt.mp (hg'.comp p hf)).hasFDerivAt
    rw [hD] at hFD
    have h := le_norm_apply_of_eventually_norm_le hFD (m := m / k) (v := v) (by
      filter_upwards [hM, hf.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq hqU
      rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans hk)]
      simpa only [dist_eq_norm, Function.comp_apply, mul_comm] using
        (hq.trans (hgDist (f q) hqU (f p) hpU).2))
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans hk)] at h
    simpa only [mul_comm] using h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let k := 1 + ε / (‖D v‖ + 1)
  have hk : 1 < k := lt_add_of_pos_right _ (div_pos hε (by positivity))
  refine (hbound k hk).trans ?_
  have h : ε * ‖D v‖ / (‖D v‖ + 1) ≤ ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  dsimp [k]
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith only [h]

end RenormalisationCLT.Manifold
