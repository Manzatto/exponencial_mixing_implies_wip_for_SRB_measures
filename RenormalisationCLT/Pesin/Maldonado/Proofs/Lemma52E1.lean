import Mathlib.Dynamics.Ergodic.MeasurePreserving
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Mass

/-! The fixed-time assembly of (E1) from the geometric comparisons for one
conditional probability. This does not construct the box families or the
fake foliation that provides these comparisons. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- The exceptional set at the intermediate time records failure to be in the
Pesin block at either endpoint or in the target plaque cover at the final point. -/
theorem lemma52_exceptional_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → X} (hf : MeasurePreserving f μ μ) (n : ℕ) {P Q : Set X}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    let H := Pᶜ ∪ (f^[n]) ⁻¹' Pᶜ ∪ (f^[n]) ⁻¹' Qᶜ
    MeasurableSet H ∧ μ H ≤ 2 * μ Pᶜ + μ Qᶜ := by
  have h := hf.iterate n
  refine ⟨(hP.compl.union (h.measurable hP.compl)).union (h.measurable hQ.compl), ?_⟩
  calc
    _ ≤ μ (Pᶜ ∪ (f^[n]) ⁻¹' Pᶜ) + μ ((f^[n]) ⁻¹' Qᶜ) := measure_union_le _ _
    _ ≤ (μ Pᶜ + μ ((f^[n]) ⁻¹' Pᶜ)) + μ ((f^[n]) ⁻¹' Qᶜ) :=
      add_le_add (measure_union_le _ _) le_rfl
    _ = _ := by rw [h.measure_preimage hP.compl.nullMeasurableSet,
      h.measure_preimage hQ.compl.nullMeasurableSet, two_mul]

/-- Assemble (E1) for a single retained plaque. The inputs respectively compare
the mixed intersections, the surviving good components, the good source mass,
and the conditional probability on saturated sets. -/
theorem lemma51_E1_of_good_component_comparisons
    {X ι : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → X) (hf : Measurable f) (s : Finset ι) (B Good : ι → Set X)
    (Source P : Set X) {ε a b c d : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hFactors : a * b * c * d ≤ 1 + ε ^ 2 / 32)
    (hSource : 0 < μ.real Source) (hP : 0 < μ.real P)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hBd : (s : Set ι).PairwiseDisjoint B)
    (hGood : ∀ i ∈ s, MeasurableSet (Good i)) (hSub : ∀ i ∈ s, Good i ⊆ f ⁻¹' B i)
    (hMix : ∀ i ∈ s,
      μ.real (Source ∩ f ⁻¹' B i) ≤ a * (μ.real Source * μ.real (B i)) ∧
      μ.real Source * μ.real (B i) ≤ a * μ.real (Source ∩ f ⁻¹' B i))
    (hSurvives : ∀ i ∈ s, μ.real (Good i ∩ P) ≤ b * μ.real (Source ∩ f ⁻¹' B i) ∧
      μ.real (Source ∩ f ⁻¹' B i) ≤ b * μ.real (Good i ∩ P))
    (hSourceP : μ.real P ≤ c * μ.real Source ∧ μ.real Source ≤ c * μ.real P)
    (hP8 : ∀ i ∈ s, ν.real (Good i) ≤ d * (μ.real (Good i ∩ P) / μ.real P) ∧
      μ.real (Good i ∩ P) / μ.real P ≤ d * ν.real (Good i))
    (hGoodCover : ENNReal.ofReal (1 - ε ^ 2 / 32) < ν (⋃ i ∈ s, Good i)) :
    ∃ s' ⊆ s, ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ s', B i) ∧
      ∀ i ∈ s', μ (B i) ≤ ENNReal.ofReal (1 + ε) * ν (f ⁻¹' B i) ∧
        ν (f ⁻¹' B i) ≤ ENNReal.ofReal (1 + ε) * μ (B i) := by
  have hAd : (s : Set ι).PairwiseDisjoint (fun i => f ⁻¹' B i) := by
    intro i hi j hj hij
    exact (hBd hi hj hij).preimage f
  have hBoth (i : ι) (hi : i ∈ s) :
      μ (B i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 32) * ν (Good i) ∧
        ν (Good i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 32) * μ (B i) := by
    obtain ⟨hUpper, hLower⟩ := compare_good_pullback_mass hSource hP
      (show 0 ≤ μ.real (B i) from ENNReal.toReal_nonneg)
      (show 0 ≤ ν.real (Good i) from ENNReal.toReal_nonneg) ha hb hd
      (hMix i hi).1 (hMix i hi).2 (hSurvives i hi).1 (hSurvives i hi).2
      hSourceP.1 hSourceP.2 (hP8 i hi).1 (hP8 i hi).2
    have h₁ := hLower.trans (mul_le_mul_of_nonneg_right hFactors
      (show 0 ≤ ν.real (Good i) from ENNReal.toReal_nonneg))
    have h₂ := hUpper.trans (mul_le_mul_of_nonneg_right hFactors
      (show 0 ≤ μ.real (B i) from ENNReal.toReal_nonneg))
    have hFactor : 0 ≤ 1 + ε ^ 2 / 32 := by positivity
    constructor
    · rw [← ofReal_measureReal (measure_ne_top μ (B i)),
        ← ofReal_measureReal (measure_ne_top ν (Good i)), ← ENNReal.ofReal_mul hFactor]
      exact ENNReal.ofReal_le_ofReal h₁
    · rw [← ofReal_measureReal (measure_ne_top μ (B i)),
        ← ofReal_measureReal (measure_ne_top ν (Good i)), ← ENNReal.ofReal_mul hFactor]
      exact ENNReal.ofReal_le_ofReal h₂
  exact select_lemma51_boxes_of_conditional_cover μ ν s B (fun i => f ⁻¹' B i) Good hε hε₁ hBd hAd
    hB (fun i hi => hf (hB i hi)) hGood hSub
    (fun i hi => (hBoth i hi).1) (fun i hi => (hBoth i hi).2) hGoodCover

end RenormalisationCLT.Pesin.Maldonado
