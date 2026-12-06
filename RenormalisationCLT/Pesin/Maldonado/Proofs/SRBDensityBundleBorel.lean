import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Compactness.SigmaCompact

/-! The tangent-bundle charts of a compact base give a countable Borel atlas. -/

open Bundle Filter Manifold Set
open scoped Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Above a compact base, a countable cover by the charts at zero tangent
vectors makes the tangent bundle second countable. -/
theorem secondCountableTopology_tangentBundle : SecondCountableTopology (TangentBundle I M) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology (ModelProd H E) :=
    (inferInstance : SecondCountableTopology (H × E))
  let V (x : M) : Set M :=
    (trivializationAt E (fun y : M => TangentSpace I y) x).baseSet ∩ (chartAt H x).source
  have hV (x : M) : V x ∈ 𝓝 x :=
    inter_mem ((trivializationAt E (fun y : M => TangentSpace I y) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (fun y : M => TangentSpace I y) x))
      (chart_source_mem_nhds H x)
  obtain ⟨S, hS, hCov⟩ := countable_cover_nhds_of_sigmaCompact hV
  let zeroAt (x : M) : TangentBundle I M := ⟨x, 0⟩
  apply ChartedSpace.secondCountable_of_countable_cover (ModelProd H E) _ (hS.image zeroAt)
  apply eq_univ_of_forall
  intro p
  obtain ⟨x, hx, hxp⟩ := mem_iUnion₂.mp (show p.proj ∈ ⋃ x ∈ S, V x from
    hCov.symm ▸ mem_univ _)
  refine mem_iUnion₂.mpr ⟨zeroAt x, mem_image_of_mem _ hx, ?_⟩
  rw [FiberBundle.chartedSpace_chartAt]
  let t := trivializationAt E (fun y : M => TangentSpace I y) x
  have hpT : p ∈ t.source := t.mem_source.mpr hxp.1
  refine ⟨hpT, ?_⟩
  change (t p).1 ∈ (chartAt H x).source ∧ (t p).2 ∈ univ
  rw [t.coe_fst' hxp.1]
  exact ⟨hxp.2, mem_univ _⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
