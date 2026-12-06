import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! A finite Riemannian distance supplies paths between all points. -/

open Bundle Manifold
open scoped ContDiff ENNReal

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- The finite-distance Riemannian model is path connected. In the extended
model different components can instead be at distance `∞`. -/
theorem pathConnectedSpace_of_riemannian_metric : PathConnectedSpace M := by
  refine ⟨inferInstance, fun x y => ?_⟩
  have hxy : riemannianEDist I x y < (⊤ : ℝ≥0∞) := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_lt_top _ _
  obtain ⟨γ, hx, hy, hγ, _⟩ := exists_lt_of_riemannianEDist_lt hxy
  exact ⟨⟨⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn⟩, hx, hy⟩⟩

end RenormalisationCLT.Manifold
