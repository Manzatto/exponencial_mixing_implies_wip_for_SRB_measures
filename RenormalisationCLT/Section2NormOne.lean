import RenormalisationCLT.Section2BL

/-! The exact bounded Lipschitz metric used in the manuscript. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace RenormalisationCLT

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem BLNormOne_subset_BL1 : BLNormOne X ⊆ BL1 X := by
  rintro F ⟨L, hLip, hNorm⟩
  refine ⟨fun x => (le_add_of_nonneg_right L.coe_nonneg).trans (hNorm x), ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact LipschitzWith.of_dist_le_mul fun y _ => isEmptyElim y
  · have hL : L ≤ 1 := by
      exact_mod_cast (show (L : ℝ) ≤ 1 from
        (le_add_of_nonneg_left (abs_nonneg (F x))).trans (hNorm x))
    exact hLip.weaken hL

theorem dBLNormOne_nonneg (P Q : Measure X) : 0 ≤ dBLNormOne P Q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem dBLNormOne_self (P : Measure X) : dBLNormOne P P = 0 := by
  simp only [dBLNormOne, sub_self, abs_zero]
  exact Real.iSup_const_zero

theorem dBLNormOne_comm (P Q : Measure X) : dBLNormOne P Q = dBLNormOne Q P := by
  unfold dBLNormOne
  congr 1
  funext F
  exact abs_sub_comm _ _

theorem dBLNormOne_triangle (P Q R : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure R] [OpensMeasurableSpace X] :
    dBLNormOne P R ≤ dBLNormOne P Q + dBLNormOne Q R := by
  let : Nonempty (BLNormOne X) :=
    ⟨⟨0, ⟨0, LipschitzWith.of_dist_le_mul fun _ _ => by simp, by simp⟩⟩⟩
  have hB (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B] :
      BddAbove (range fun F : BLNormOne X => |∫ x, (F : X → ℝ) x ∂A - ∫ x, (F : X → ℝ) x ∂B|) := by
    refine ⟨dBL A B, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact abs_integral_sub_le_dBL A B (BLNormOne_subset_BL1 F.2)
  refine ciSup_le fun F => (abs_sub_le _ (∫ x, (F : X → ℝ) x ∂Q) _).trans ?_
  exact add_le_add (le_ciSup (hB P Q) F) (le_ciSup (hB Q R) F)

theorem dBLNormOne_eq_zero_iff [BorelSpace X] (P Q : ProbabilityMeasure X) :
    dBLNormOne (P : Measure X) Q = 0 ↔ P = Q := by
  refine ⟨fun h => (dBL_eq_zero_iff P Q).mp ?_, fun h => h ▸ dBLNormOne_self _⟩
  have hh := (dBLNormOne_bounds (P : Measure X) (Q : Measure X)).2
  rw [h, mul_zero] at hh
  exact le_antisymm hh (dBL_nonneg _ _)

/-- **Theorem 2.1**, comparing weak convergence with the precise
normalization printed in the manuscript. -/
theorem Theorem_2_1_dBLNormOne [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) :
    Tendsto P atTop (𝓝 Q) ↔
      Tendsto (fun n => dBLNormOne (P n : Measure X) (Q : Measure X)) atTop (𝓝 0) := by
  rw [Theorem_2_1_dBL P Q]
  refine ⟨fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => dBLNormOne_nonneg _ _) (fun n => (dBLNormOne_bounds (P n : Measure X) Q).1), fun h => ?_⟩
  have h' := h.const_mul (2 : ℝ)
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n => dBL_nonneg _ _) (fun n => (dBLNormOne_bounds (P n : Measure X) Q).2)

end RenormalisationCLT
