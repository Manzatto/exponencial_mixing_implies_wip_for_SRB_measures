import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Boundary layers and restricted measures in a chart. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set Metric MeasureTheory

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Compactly contained open sets have their frontiers transported by an open chart. -/
theorem image_frontier_of_isCompact_closure (h : OpenPartialHomeomorph X Y)
    {A : Set X} (hA : IsOpen A) (hK : IsCompact (closure A)) (hU : closure A ⊆ h.source) :
    h '' frontier A = frontier (h '' A) := by
  have hOpen : IsOpen (h '' A) := h.isOpen_image_of_subset_source hA (subset_closure.trans hU)
  have hCont : ContinuousOn h (closure A) := h.continuousOn.mono hU
  have hClosure : h '' closure A = closure (h '' A) := by
    refine hCont.image_closure.antisymm ?_
    exact closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hCont).isClosed
  rw [hOpen.frontier_eq, ← hClosure, hA.frontier_eq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨x', hx', he⟩
    exact hx.2 ((h.injOn (hU (subset_closure hx')) (hU hx.1) he) ▸ hx')
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun hx' => hy ⟨x, hx', rfl⟩⟩, rfl⟩

/-- A Lipschitz chart sends a boundary layer to a layer with proportionally
increased width, provided the layer is inside the region with the Lipschitz bound. -/
theorem image_thickening_frontier_subset (h : OpenPartialHomeomorph X Y)
    {A U : Set X} (hA : IsOpen A) (hK : IsCompact (closure A)) (hU : closure A ⊆ h.source)
    (hFront : frontier A ⊆ U) {s L : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, dist (h x) (h y) ≤ L * dist x y) :
    h '' (thickening s (frontier A) ∩ U) ⊆ thickening (L * s) (frontier (h '' A)) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx.1
  refine mem_thickening_iff.mpr ⟨h y, ?_, ?_⟩
  · rw [← image_frontier_of_isCompact_closure h hA hK hU]
    exact mem_image_of_mem h hy
  · exact (hLip x hx.2 y (hFront hy)).trans_lt (mul_lt_mul_of_pos_left hxy hL)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Read the restriction of a measure on a chart neighborhood in its coordinates. -/
noncomputable def measureInChart (h : OpenPartialHomeomorph X Y) (μ : Measure Y)
    (V : Set Y) : Measure X :=
  (μ.restrict V).map h.symm

/-- Coordinate sets in the source are measured by their images in the chart.
The restriction keeps the irrelevant values of the partial inverse outside its
target out of the measure computation. -/
theorem measureInChart_apply (h : OpenPartialHomeomorph X Y) (μ : Measure Y)
    {V : Set Y} (hV : MeasurableSet V) (hVt : V ⊆ h.target) {S : Set X}
    (hS : MeasurableSet S) (hSs : S ⊆ h.source) :
    measureInChart h μ V S = μ (h '' S ∩ V) := by
  have hMeas : AEMeasurable h.symm (μ.restrict V) :=
    (h.symm.continuousOn.mono hVt).aemeasurable hV
  rw [measureInChart, Measure.map_apply_of_aemeasurable hMeas hS, Measure.restrict_apply' hV]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, hY⟩
    exact ⟨⟨h.symm y, hy, h.right_inv (hVt hY)⟩, hY⟩
  · rintro ⟨⟨x, hx, rfl⟩, hY⟩
    exact ⟨by change h.symm (h x) ∈ S; rw [h.left_inv (hSs hx)]; exact hx, hY⟩

end RenormalisationCLT.Pesin.Maldonado
