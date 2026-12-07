import RenormalisationCLT.Section5
import RenormalisationCLT.Section2BL

/-! The independence estimate in the sum metric on the path product. -/

open MeasureTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace RenormalisationCLT

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Tests with supremum norm plus Lipschitz constant at most one for the
sum metric on a product. The measurable product remains the same. -/
def BLProdSumNormOne (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Set (X × Y → ℝ) :=
  {F | ∃ L : ℝ≥0, (∀ x, |F x| + (L : ℝ) ≤ 1) ∧
    (∀ x y, |F x - F y| ≤ (L : ℝ) * (dist x.1 y.1 + dist x.2 y.2))}

def dBLProdSum (P Q : Measure (X × Y)) : ℝ :=
  ⨆ F : BLProdSumNormOne X Y, |∫ x, (F : X × Y → ℝ) x ∂P - ∫ x, (F : X × Y → ℝ) x ∂Q|

/-- The manuscript's tests for the sum metric on the product. -/
def BLProdSum (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Set (X × Y → ℝ) :=
  {F | (∀ x, |F x| ≤ 1) ∧
    (∀ x y, |F x - F y| ≤ dist x.1 y.1 + dist x.2 y.2)}

/-- The bounded Lipschitz distance for the sum metric with separate bounds of one. -/
def dBLProdSumSeparate (P Q : Measure (X × Y)) : ℝ :=
  ⨆ F : BLProdSum X Y, |∫ x, (F : X × Y → ℝ) x ∂P - ∫ x, (F : X × Y → ℝ) x ∂Q|

theorem dBLProdSumSeparate_bounds (P Q : Measure (X × Y)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dBLProdSum P Q ≤ dBLProdSumSeparate P Q ∧
    dBLProdSumSeparate P Q ≤ 2 * dBLProdSum P Q := by
  let : Nonempty (BLProdSum X Y) := ⟨⟨0, by simp,
    fun _ _ => by simpa only [Pi.zero_apply, sub_self, abs_zero] using add_nonneg dist_nonneg dist_nonneg⟩⟩
  let : Nonempty (BLProdSumNormOne X Y) := ⟨⟨0, 0, by simp, by simp⟩⟩
  let A (F : X × Y → ℝ) := |∫ x, F x ∂P - ∫ x, F x ∂Q|
  have hIntegral (F : X × Y → ℝ) (hF : ∀ x, |F x| ≤ 1) (μ : Measure (X × Y))
      [IsFiniteMeasure μ] : |∫ x, F x ∂μ| ≤ μ.real univ := by
    simpa only [Real.norm_eq_abs, one_mul] using
      norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall fun x => show ‖F x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact hF x)
  have hBdd : BddAbove (range fun F : BLProdSum X Y => A F) := by
    refine ⟨P.real univ + Q.real univ, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hIntegral F F.2.1 P) (hIntegral F F.2.1 Q))
  have hSubset : BLProdSumNormOne X Y ⊆ BLProdSum X Y := by
    rintro F ⟨L, hNorm, hLip⟩
    refine ⟨fun x => (le_add_of_nonneg_right L.coe_nonneg).trans (hNorm x), fun x y => ?_⟩
    have hL : (L : ℝ) ≤ 1 := (le_add_of_nonneg_left (abs_nonneg (F x))).trans (hNorm x)
    exact (hLip x y).trans (mul_le_of_le_one_left (add_nonneg dist_nonneg dist_nonneg) hL)
  have hSmall (F : BLProdSum X Y) : (fun x => (F : X × Y → ℝ) x / 2) ∈ BLProdSumNormOne X Y := by
    refine ⟨1 / 2, fun x => ?_, fun x y => ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
      linarith [F.2.1 x]
    · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
      linarith [F.2.2 x y]
  have hBdd' : BddAbove (range fun F : BLProdSumNormOne X Y => A F) :=
    ⟨dBLProdSumSeparate P Q, fun _ ⟨F, e⟩ => e ▸ le_ciSup hBdd ⟨F, hSubset F.2⟩⟩
  refine ⟨ciSup_le fun F => le_ciSup hBdd ⟨F, hSubset F.2⟩, ciSup_le fun F => ?_⟩
  have h := le_ciSup hBdd' ⟨_, hSmall F⟩
  change |∫ x, (F : X × Y → ℝ) x / 2 ∂P - ∫ x, (F : X × Y → ℝ) x / 2 ∂Q| ≤ dBLProdSum P Q at h
  simp only [integral_div, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h]

theorem tendsto_dBLProdSumSeparate_iff (P Q : ℕ → Measure (X × Y))
    [∀ m, IsFiniteMeasure (P m)] [∀ m, IsFiniteMeasure (Q m)] :
    Tendsto (fun m => dBLProdSumSeparate (P m) (Q m)) atTop (𝓝 0) ↔
    Tendsto (fun m => dBLProdSum (P m) (Q m)) atTop (𝓝 0) := by
  refine ⟨fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) (fun m => (dBLProdSumSeparate_bounds (P m) (Q m)).1),
    fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul (2 : ℝ))
      (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
      (fun m => (dBLProdSumSeparate_bounds (P m) (Q m)).2)⟩

/-- With the same normalization of the tests, the distances for the max
and sum metrics differ by a factor of at most two. -/
theorem dBLProdSum_bounds [OpensMeasurableSpace (X × Y)] (P Q : Measure (X × Y))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dBLNormOne P Q ≤ dBLProdSum P Q ∧ dBLProdSum P Q ≤ 2 * dBLNormOne P Q := by
  let : Nonempty (BLNormOne (X × Y)) := ⟨⟨0,
    ⟨0, LipschitzWith.of_dist_le_mul fun _ _ => by simp, by simp⟩⟩⟩
  let : Nonempty (BLProdSumNormOne X Y) := ⟨⟨0, ⟨0, by simp, by simp⟩⟩⟩
  have hSmall {F : X × Y → ℝ} (hF : F ∈ BLProdSumNormOne X Y) :
      (fun x => F x / 2) ∈ BLNormOne (X × Y) := by
    rcases hF with ⟨L, hNorm, hLip⟩
    refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
    · have hDist : dist x.1 y.1 + dist x.2 y.2 ≤ 2 * dist x y := by
        rw [Prod.dist_eq]
        linarith only [le_max_left (dist x.1 y.1) (dist x.2 y.2),
          le_max_right (dist x.1 y.1) (dist x.2 y.2)]
      have hh := (hLip x y).trans (mul_le_mul_of_nonneg_left hDist L.coe_nonneg)
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).2
      nlinarith only [hh]
    · rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      linarith only [hNorm x, abs_nonneg (F x)]
  have hIn {F : X × Y → ℝ} (hF : F ∈ BLNormOne (X × Y)) : F ∈ BLProdSumNormOne X Y := by
    rcases hF with ⟨L, hLip, hNorm⟩
    refine ⟨L, hNorm, fun x y => ?_⟩
    have hd : dist x y ≤ dist x.1 y.1 + dist x.2 y.2 := by
      rw [Prod.dist_eq, max_le_iff]
      exact ⟨le_add_of_nonneg_right dist_nonneg, le_add_of_nonneg_left dist_nonneg⟩
    rw [← Real.dist_eq]
    exact (hLip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  let A (F : X × Y → ℝ) := |∫ x, F x ∂P - ∫ x, F x ∂Q|
  have hBdd : BddAbove (range fun F : BLNormOne (X × Y) => A F) := by
    refine ⟨P.real univ + Q.real univ, ?_⟩
    rintro _ ⟨⟨F, ⟨L, hLip, hNorm⟩⟩, rfl⟩
    have hBound (x : X × Y) : |F x| ≤ 1 :=
      (le_add_of_nonneg_right L.coe_nonneg).trans (hNorm x)
    have hInt (μ : Measure (X × Y)) [IsFiniteMeasure μ] : |∫ x, F x ∂μ| ≤ μ.real univ := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := 1)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBound x)
      simpa only [Real.norm_eq_abs, one_mul] using this
    exact (abs_sub _ _).trans (add_le_add (hInt P) (hInt Q))
  have hSup {F : X × Y → ℝ} (hF : F ∈ BLProdSumNormOne X Y) : A F ≤ 2 * dBLNormOne P Q := by
    have hh := le_ciSup hBdd ⟨(fun x => F x / 2), hSmall hF⟩
    change |∫ x, F x / 2 ∂P - ∫ x, F x / 2 ∂Q| ≤ dBLNormOne P Q at hh
    simp only [integral_div, ← sub_div, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hh
    change |∫ x, F x ∂P - ∫ x, F x ∂Q| ≤ _
    linarith only [hh]
  have hBdd' : BddAbove (range fun F : BLProdSumNormOne X Y => A F) :=
    ⟨2 * dBLNormOne P Q, fun _ ⟨F, heq⟩ => heq ▸ hSup F.2⟩
  exact ⟨ciSup_le fun F => le_ciSup hBdd' ⟨F, hIn F.2⟩, ciSup_le fun F => hSup F.2⟩

/-- **Proposition 6.1**, with the manuscript's sum metric and the equivalent
single bound on the sum of the supremum norm and Lipschitz constant. -/
theorem Proposition_6_1_prodSum {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (S : Standing M) (hSRB : SRBInput S.T S.μ) :
    Tendsto (fun m : ℕ => dBLProdSum (S.μ.map (fun x => (S.U m x, S.V m x)))
      ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))) atTop (𝓝 0) := by
  have h := (Proposition_6_1 S hSRB).const_mul (2 : ℝ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => Real.iSup_nonneg fun _ => abs_nonneg _) ?_
  intro m
  let P := S.μ.map (fun x => (S.U m x, S.V m x))
  let Q := (S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace)
  exact (dBLProdSum_bounds P Q).2.trans (mul_le_mul_of_nonneg_left (dBLNormOne_bounds P Q).1 (by norm_num))

end RenormalisationCLT
