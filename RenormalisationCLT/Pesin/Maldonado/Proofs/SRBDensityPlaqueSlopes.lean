import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Hölder dependence of the differential in plaque coordinates. -/

open Set Filter Topology Metric
open scoped NNReal ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

/-- A function with a Hölder bound in the positions represented by its
parameters descends to a Hölder function of position. This applies to the
derivative of a plaque graph when two parameters represent the same point. -/
theorem exists_holder_on_range_of_dist_bound {A X V : Type*} [MetricSpace X] [MetricSpace V]
    (p : A → X) (D : A → V) {K α : ℝ≥0} (hα : 0 < α)
    (h : ∀ a b, dist (D a) (D b) ≤ K * dist (p a) (p b) ^ (α : ℝ)) :
    ∃ g : range p → V, HolderWith K α g ∧
      ∀ a, g ⟨p a, mem_range_self a⟩ = D a := by
  classical
  let q (x : range p) : A := x.property.choose
  have hq (x : range p) : p (q x) = x.val := x.property.choose_spec
  refine ⟨D ∘ q, ?_, ?_⟩
  · intro x y
    have hDist : dist (D (q x)) (D (q y)) ≤ K * dist x y ^ (α : ℝ) := by
      change dist (D (q x)) (D (q y)) ≤ K * dist x.val y.val ^ (α : ℝ)
      simpa only [hq] using h (q x) (q y)
    change edist (D (q x)) (D (q y)) ≤ _
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    exact ENNReal.ofReal_le_ofReal hDist
  · intro a
    let x : range p := ⟨p a, mem_range_self a⟩
    have hDist := h (q x) a
    have hqa : p (q x) = p a := hq x
    rw [hqa, dist_self, Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero] at hDist
    exact dist_eq_zero.mp (le_antisymm hDist dist_nonneg)

/-- Once the positions are jointly measurable, a Hölder bound of the slope
in those positions gives joint measurability of the slope. -/
theorem measurable_of_dist_bound_in_image {A X V : Type*} [MeasurableSpace A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {p : A → X} (hp : Measurable p) {D : A → V} {K α : ℝ≥0} (hα : 0 < α)
    (h : ∀ a b, dist (D a) (D b) ≤ K * dist (p a) (p b) ^ (α : ℝ)) :
    Measurable D := by
  obtain ⟨g, hg, hEq⟩ := exists_holder_on_range_of_dist_bound p D hα h
  let P : A → range p := fun a => ⟨p a, mem_range_self a⟩
  have hP : Measurable P := hp.subtype_mk
  have hD : D = g ∘ P := funext fun a => (hEq a).symm
  rw [hD]
  exact (hg.continuous hα).measurable.comp hP

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
