import RenormalisationCLT.Pesin.Defs.SRB
import RenormalisationCLT.Pesin.Unstable.ChartsTransition

/-! Reducing dynamical regularity to an exponent admissible in Pesin charts. -/

open Set Filter Metric Topology Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A local Hölder estimate can be read at any smaller exponent without
changing the underlying map or its differentiability. -/
theorem IsC1PlusHolder.mono_exponent {β β' : ℝ} {f : M → N}
    (hf : IsC1PlusHolder I J β f) (hβ : β' ≤ β) : IsC1PlusHolder I J β' f := by
  refine ⟨hf.1, fun x => ?_⟩
  obtain ⟨K, U, hU, h⟩ := hf.2 x
  let c := extChartAt I x x
  let V := U ∩ ball c (1 / 2)
  refine ⟨max K 0, V, inter_mem hU (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds _ (by norm_num))), ?_⟩
  intro a ha b hb
  rcases eq_or_ne a b with rfl | hab
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
  have hab₀ : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hab₁ : ‖a - b‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have h₁ := mem_ball.mp ha.2
    have h₂ := mem_ball.mp hb.2
    rw [dist_comm b c] at h₂
    linarith only [dist_triangle a c b, h₁, h₂]
  calc
    _ ≤ K * ‖a - b‖ ^ β := h a ha.1 b hb.1
    _ ≤ max K 0 * ‖a - b‖ ^ β :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hab₀.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hab₀ hab₁ hβ) (le_max_right _ _)

end Maps

section TwiceDifferentiableMaps

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A `C²` map is `C^{1+1}` in the local Hölder sense used
by the Lyapunov charts. -/
theorem isC1PlusHolder_one_of_contMDiff_two {T : M → N} (hT : ContMDiff I J 2 T) :
    IsC1PlusHolder I J 1 T := by
  refine ⟨hT.of_le (by decide), fun x => ?_⟩
  have hAt : ContDiffAt ℝ 2 (writtenInExtChartAt I J x T) (extChartAt I x x) :=
    by simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hT.contMDiffAt (x := x))).2
  obtain ⟨C, _, U, hU, hHold⟩ :=
    LocHolderAt.of_contDiffAt (hAt.fderiv_right (by decide)) (β := 1) le_rfl
  exact ⟨C, U, by simpa only [I.range_eq_univ, nhdsWithin_univ] using hU,
    by simpa only [HolderOn, I.range_eq_univ, fderivWithin_univ] using hHold⟩

end TwiceDifferentiableMaps

section Diffeomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A twice differentiable diffeomorphism gives the admissible endpoint
exponent (1) and the same underlying homeomorphism. -/
def C1PlusHolderDiffeo.ofContMDiffTwo (T : M ≃ₘ^2⟮I, I⟯ M) : C1PlusHolderDiffeo I M 1 where
  toDiffeomorph := ⟨T.toEquiv, T.contMDiff.of_le (by decide), T.symm.contMDiff.of_le (by decide)⟩
  β_pos := one_pos
  β_le_one := le_rfl
  holder := isC1PlusHolder_one_of_contMDiff_two T.contMDiff
  holder_symm := isC1PlusHolder_one_of_contMDiff_two T.symm.contMDiff

end Diffeomorphisms

section Leaves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {β β' : ℝ}

/-- The same immersed leaf with a weaker Hölder exponent. -/
def ImmersedLeaf.lowerExponent (L : ImmersedLeaf I M β) (hβ : β' ≤ β) : ImmersedLeaf I M β' :=
  ⟨L.dim, L.param, L.holder.mono_exponent hβ, L.injective, L.immersion⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- Lowering the Hölder exponent of the leaves preserves the SRB property. -/
theorem IsSRB.mono_exponent {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ]
    (h : IsSRB I β T μ) (hβ : β' ≤ β) : IsSRB I β' T μ := by
  obtain ⟨hPos, L, P, hSub, hAC⟩ := h
  exact ⟨hPos, fun x => (L x).lowerExponent hβ, P, hSub, hAC⟩

end Leaves

end RenormalisationCLT.Pesin
