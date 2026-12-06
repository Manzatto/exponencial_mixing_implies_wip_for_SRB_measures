import RenormalisationCLT.Manifold.RiemannianDistance

/-!
# Continuity of the Riemannian operator norm of a differential
-/

open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Manifold

section NormComparison

variable {X : Type*} [TopologicalSpace X] {x : X} {a b : X → ℝ}

/-- Two nonnegative functions with local comparisons arbitrarily close to equality have the
same continuity at a point where their values agree. -/
private theorem continuousAt_of_eventually_mul_comparison (hb : ContinuousAt b x)
    (heq : a x = b x) (ha0 : ∀ y, 0 ≤ a y)
    (hcomp : ∀ r > (1 : ℝ), ∀ᶠ y in 𝓝 x,
      a y ≤ (r * r) * b y ∧ b y ≤ (r * r) * a y) :
    ContinuousAt a x := by
  change Tendsto a (𝓝 x) (𝓝 (a x))
  rw [heq, tendsto_order]
  have hpick {v w : ℝ} (hvw : v < w) : ∃ r > (1 : ℝ), (r * r) * v < w := by
    have hc : ContinuousAt (fun r : ℝ => (r * r) * v) 1 := by fun_prop
    have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), (r * r) * v < w :=
      hc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
        (eventually_lt_nhds (by simpa using hvw))
    have hgt : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
    exact (hgt.and hev).exists
  constructor
  · intro v hv
    by_cases hv0 : v < 0
    · exact Eventually.of_forall (fun y => hv0.trans_le (ha0 y))
    obtain ⟨r, hr, hrv⟩ := hpick hv
    filter_upwards [hcomp r hr, hb.tendsto.eventually (eventually_gt_nhds hrv)] with y hy hby
    exact (lt_of_mul_lt_mul_left (hby.trans_le hy.2) (by positivity))
  · intro w hw
    obtain ⟨r, hr, hrw⟩ := hpick hw
    have hC : 0 < r * r := by positivity
    have hbw : b x < w / (r * r) := (lt_div_iff₀' hC).2 hrw
    filter_upwards [hcomp r hr, hb.tendsto.eventually (eventually_lt_nhds hbw)] with y hy hby
    exact hy.1.trans_lt ((lt_div_iff₀' hC).1 hby)

private theorem norm_comp_comp_le {V₁ V₂ V₃ V₄ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [NormedAddCommGroup V₄] [NormedSpace ℝ V₄]
    (L : V₁ →L[ℝ] V₂) (F : V₂ →L[ℝ] V₃) (R : V₃ →L[ℝ] V₄)
    {r : ℝ} (hL : ‖L‖ ≤ r) (hR : ‖R‖ ≤ r) :
    ‖R.comp (F.comp L)‖ ≤ (r * r) * ‖F‖ := by
  calc
    _ ≤ ‖R‖ * (‖F‖ * ‖L‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ r * (‖F‖ * r) := by
      have hr : 0 ≤ r := (norm_nonneg L).trans hL
      gcongr
    _ = _ := by ring

end NormComparison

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

set_option backward.isDefEq.respectTransparency false in
/-- The norm of the differential of a `C¹` map is continuous for the Riemannian norms. -/
theorem continuous_norm_mfderiv (f : M → N) (hf : ContMDiff I J 1 f) :
    Continuous (fun y => ‖mfderiv I J f y‖) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let g := trivializationAt E' (TangentSpace J) (f x)
  let A := fun y => (g.continuousLinearMapAt ℝ (f y)).comp
    ((mfderiv I J f y).comp (e.symmL ℝ y))
  let D := fun y => (g.symmL ℝ (f x)).comp ((A y).comp (e.continuousLinearMapAt ℝ x))
  let U := e.baseSet ∩ f ⁻¹' g.baseSet
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hfx : f x ∈ g.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  have hU : U ∈ 𝓝 x :=
    (e.open_baseSet.inter (g.open_baseSet.preimage hf.continuous)).mem_nhds ⟨hx, hfx⟩
  have hA : ContinuousOn A U := by
    apply continuousOn_clm_apply.mpr
    intro v
    have hinput : ContinuousOn (fun y => (⟨y, e.symm y v⟩ : TotalSpace E (TangentSpace I)))
        e.baseSet :=
      e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, mem_univ v⟩)
    have hmid := (hf.continuous_tangentMap le_rfl).comp_continuousOn hinput
    apply (g.continuousOn.comp (hmid.mono inter_subset_left)
      (fun y hy => g.mem_source.mpr hy.2)).snd.congr
    intro y hy
    change A y v = (g ⟨f y, (mfderiv I J f y) (e.symm y v)⟩).2
    dsimp only [A, ContinuousLinearMap.comp_apply]
    rw [e.symmL_apply hy.1]
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ g (b := f y) hy.2 _
  have hD : ContinuousAt D x :=
    continuousAt_const.clm_comp ((hA.continuousAt hU).clm_comp continuousAt_const)
  have hDx : D x = mfderiv I J f x := by
    ext v
    simp only [D, A, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hx,
      g.symmL_continuousLinearMapAt hfx]
  have hDb : ContinuousAt (fun y => ‖D y‖) x :=
    ContinuousAt.norm (E := TangentSpace I x →L[ℝ] TangentSpace J (f x)) hD
  refine continuousAt_of_eventually_mul_comparison (x := x) (a := fun y => ‖mfderiv I J f y‖)
    (b := fun y => ‖D y‖) hDb ?_ (fun y => norm_nonneg (mfderiv I J f y)) ?_
  · rw [hDx]
  intro r hr
  have hs := eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x hr
  have hs' := eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x hr
  have ht := hf.continuous.continuousAt.tendsto.eventually
    (eventually_norm_symmL_trivializationAt_comp_self_lt E' (TangentSpace J) (f x) hr)
  have ht' := hf.continuous.continuousAt.tendsto.eventually
    (eventually_norm_symmL_trivializationAt_self_comp_lt E' (TangentSpace J) (f x) hr)
  filter_upwards [hU, hs, hs', ht, ht'] with y hy hsy hsy' hty hty'
  let s := (e.symmL ℝ y).comp (e.continuousLinearMapAt ℝ x)
  let s' := (e.symmL ℝ x).comp (e.continuousLinearMapAt ℝ y)
  let t := (g.symmL ℝ (f y)).comp (g.continuousLinearMapAt ℝ (f x))
  let t' := (g.symmL ℝ (f x)).comp (g.continuousLinearMapAt ℝ (f y))
  have hDy : D y = t'.comp ((mfderiv I J f y).comp s) := by
    ext v
    rfl
  have hFy : mfderiv I J f y = t.comp ((D y).comp s') := by
    ext v
    simp only [D, A, t, s', ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hy.1,
      g.continuousLinearMapAt_symmL hfx, g.symmL_continuousLinearMapAt hy.2]
  exact ⟨hFy.symm ▸ norm_comp_comp_le s' (D y) t hsy'.le hty.le,
    hDy.symm ▸ norm_comp_comp_le s (mfderiv I J f y) t' hsy.le hty'.le⟩

end RenormalisationCLT.Manifold
