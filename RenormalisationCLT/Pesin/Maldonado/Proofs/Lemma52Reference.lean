import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Hausdorff measure on a reference graph for the subdivision in Lemma 5.2. -/

open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A graph over a nonempty open set has positive and finite dimensional Hausdorff
measure if the graph is Lipschitz on a compact neighbourhood and its inverse
coordinate is Lipschitz on the graph. Its restricted Hausdorff measure can be
used to subdivide the graph into cells of equal mass. -/
theorem referenceGraph_restrictedHausdorff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (hDim : 0 < Module.finrank ℝ E)
    {U K : Set E} (hU : IsOpen U) (hUNe : U.Nonempty) (hUK : U ⊆ K) (hK : IsCompact K)
    {f : E → X} {g : X → E} {L L' : ℝ≥0} (hf : LipschitzOnWith L f K)
    (hg : LipschitzOnWith L' g (f '' U)) (hInv : LeftInvOn g f U) :
    MeasurableSet (f '' U) ∧ IsCompact (closure (f '' U)) ∧
      let κ := (Measure.hausdorffMeasure (Module.finrank ℝ E) : Measure X).restrict (f '' U)
      IsFiniteMeasure κ ∧ NullSingletonClass κ ∧ κ (f '' U) ≠ 0 := by
  have hDimPos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hDim
  have hUPos := hU.measure_pos (μ := Measure.hausdorffMeasure (Module.finrank ℝ E)) hUNe
  have hULt := measure_lt_top_of_subset hUK
    (hK.measure_lt_top (μ := Measure.hausdorffMeasure (Module.finrank ℝ E))).ne
  have hfU := hf.mono hUK
  have hGraph := hU.measurableSet.image_of_continuousOn_injOn hfU.continuousOn hInv.injOn
  have hGraphCompact := hK.image_of_continuousOn hf.continuousOn
  have hGraphLt : (Measure.hausdorffMeasure (Module.finrank ℝ E) : Measure X) (f '' U) < ⊤ :=
    (hfU.hausdorffMeasure_image_le hDimPos.le).trans_lt
      (ENNReal.mul_lt_top (by simp [ENNReal.rpow_natCast]) hULt)
  have hGraphPos : 0 < (Measure.hausdorffMeasure (Module.finrank ℝ E) : Measure X) (f '' U) := by
    have hLower := hg.hausdorffMeasure_image_le hDimPos.le
    rw [hInv.image_image] at hLower
    exact (ENNReal.mul_pos_iff.mp (hUPos.trans_le hLower)).2
  have : NullSingletonClass (Measure.hausdorffMeasure (Module.finrank ℝ E) : Measure X) :=
    Measure.nullSingletonClass_hausdorff X hDimPos
  have hClose : closure (f '' U) ⊆ f '' K :=
    closure_minimal (image_mono hUK) hGraphCompact.isClosed
  refine ⟨hGraph, hGraphCompact.of_isClosed_subset isClosed_closure hClose,
    isFiniteMeasure_restrict.mpr hGraphLt.ne, inferInstance, ?_⟩
  rw [Measure.restrict_apply hGraph, inter_self]
  exact hGraphPos.ne'

end RenormalisationCLT.Pesin.Maldonado
