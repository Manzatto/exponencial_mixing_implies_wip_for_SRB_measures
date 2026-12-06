import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52CoarseCells
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPrecision

/-! The measurable fine cells of a selected intermediate box. -/

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ ε D γ ξ r l ξb rb lb : ℝ} {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)}

/-- Inside a disjoint good-box family the plaque union in one box is Borel. -/
theorem BoxFamily.PlaqueDisintegration.measurableSet_plaqueUnion_in_box
    (P : PlaqueDisintegration C B ξ r l τ) (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (j : Fin B.N) :
    MeasurableSet (B.plaqueUnion C ξ r l τ j) := by
  have hSub (i : Fin B.N) : B.plaqueUnion C ξ r l τ i ⊆ B.box C ξ r i :=
    iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right
  have hEq : B.plaqueUnion C ξ r l τ j = B.box C ξ r j ∩ (⋃ i, B.plaqueUnion C ξ r l τ i) := by
    ext x
    constructor
    · exact fun hx => ⟨hSub j hx, mem_iUnion.mpr ⟨j, hx⟩⟩
    · rintro ⟨hx, hxU⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      have h : i = j := by
        by_contra hn
        exact (Set.disjoint_left.mp (hB.disjoint hn)) (hSub i hi) hx
      exact h ▸ hi
  rw [hEq]
  exact (hB.measurableSet_box j).inter P.measurableSet_union

/-- Relative mass of the plaque union of a good box. -/
theorem lemma52_measureReal_plaqueUnion_lower
    (P : PlaqueDisintegration C B ξ r l τ) (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hε : 0 ≤ ε) (j : Fin B.N) :
    (1 - ε) * μ.real (B.box C ξ r j) ≤ μ.real (B.plaqueUnion C ξ r l τ j) := by
  have hSub : B.plaqueUnion C ξ r l τ j ⊆ B.box C ξ r j :=
    iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right
  have hLoss := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
    (hB.plaques_cover j)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at hLoss
  change μ.real (B.box C ξ r j \ B.plaqueUnion C ξ r l τ j) ≤ ε * μ.real (B.box C ξ r j) at hLoss
  rw [measureReal_sdiff hSub (P.measurableSet_plaqueUnion_in_box hB j)] at hLoss
  linarith

variable [StandardBorelSpace M] [LocallyConnectedSpace M] [SeparableSpace M] [CompactSpace M]

set_option maxHeartbeats 550000 in
/-- Intersecting the refined saturated cells with the plaque union gives the
actual target cells. Their loss is the sum of the P7 loss, the F1–F3 selection
loss, and the loss in the fine reference partition. -/
theorem exists_lemma52_refined_box
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hr : 0 < r) (hξ : 0 < ξ) (hdu : 0 < du) (hD : 0 < D)
    {K : ℝ≥0} (hT : LipschitzWith K T) (hK : 1 ≤ K) (hδ : δ ≤ Real.log K)
    (hWidth : (2 * τ⁻¹ * r) * Real.exp (2 * Real.sqrt δ * n) ≤ Real.exp (-(δ * n)))
    {η θ t e : ℝ} (hη : 0 ≤ η) (hε : ε ∈ Ico 0 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (he : e ^ 2 < 1)
    (hLoss : ε + e ^ 2 + (1 + ε) ^ 2 * (1 + η) ^ 2 * θ ≤ t)
    (P : PlaqueDisintegration C B ξ r l τ) (hP8 : P8On P γ (1 / 2) η ε (du + ds))
    {Good : Set M} (hGood : IsOpen Good)
    (hGoodMass : (1 - e ^ 2) * μ.real (B.box C ξ r j) ≤ μ.real Good)
    (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hSat : ∀ x ∈ Good, connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆ Good)
    (hF1 : ∀ x ∈ Good, IsMostlyVertical γ 1 (B.c j) ξ r
      ((C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x))
    (hF2 : HolonomyJacBoundOn (B.inChart C j ((B.fakeCSLeaf C Bb ξ r ξb rb n j Ij) '' Good))
      (1 / 2) η (B.c j) ξ r)
    (hF3 : ∀ x ∈ Good, ∀ y ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x,
      ∀ z ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x, ∀ k ≤ n,
        dist ((⇑T)^[k] y) ((⇑T)^[k] z) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist y z)
    (hAmbient : ∀ S : Set M, MeasurableSet S → S ⊆ B.box C ξ r j →
      ApproxMul (1 + η) (μH[((du + ds : ℕ) : ℝ)] S / μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j))
        (volume ((C.chart (B.z j)).symm '' S) / volume (B.hat ξ r j))) :
    ∃ (N : ℕ) (Sat : Fin N → Set M), (∀ v, MeasurableSet (Sat v)) ∧
      Pairwise (Function.onFun Disjoint Sat) ∧ (∀ v, Sat v ⊆ B.box C ξ r j) ∧
      μ (B.plaqueUnion C ξ r l τ j) ≠ 0 ∧
      μ.real (B.box C ξ r j \ ⋃ v, Sat v ∩ B.plaqueUnion C ξ r l τ j) ≤ t * μ.real (B.box C ξ r j) ∧
      (∀ v, ∀ x ∈ Sat v, ∀ y ∈ Sat v, ∀ k ≤ n,
        dist ((⇑T)^[k] x) ((⇑T)^[k] y) ≤ (2 * τ⁻¹ ^ 2 + 1) * Real.exp (-(δ * n))) ∧
      (letI := P.mΞ; ∀ v, ∀ᵐ w ∂P.quotient, P.boxIndex w = j →
        ApproxMul (1 + ε) (P.kernel w (Sat v))
          (μ (Sat v ∩ B.plaqueUnion C ξ r l τ j) / μ (B.plaqueUnion C ξ r l τ j))) := by
  let Box := B.box C ξ r j
  let W := B.plaqueUnion C ξ r l τ j
  have hBoxPos : 0 < μ.real Box := by
    have h := (ENNReal.ofReal_pos.mpr (show 0 < D * ξ ^ (2 * (du + ds)) by positivity)).trans_le (hB.mass j)
    exact ENNReal.toReal_pos h.ne' (measure_ne_top μ _)
  have hWsub : W ⊆ Box := iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right
  have hWM := P.measurableSet_plaqueUnion_in_box hB j
  have hW := lemma52_measureReal_plaqueUnion_lower P hB hε.1 j
  have hWPos := (mul_pos (sub_pos.mpr hε.2) hBoxPos).trans_le hW
  have hGoodPos : 0 < μ.real Good := (mul_pos (sub_pos.mpr he) hBoxPos).trans_le hGoodMass
  have hNonempty : Good.Nonempty := by
    by_contra! h
    rw [h, measureReal_empty] at hGoodPos
    exact lt_irrefl _ hGoodPos
  obtain ⟨N, Sat, hSatMeas, hSd, hGood', hLoss', hSharp, hRat⟩ :=
    exists_lemma52_coarse_refined_cells hB hBb hτ hr hξ hdu hT hK hδ hWidth (by norm_num) hη
      hε.1 hθ hθ₁ P hP8 hGood hNonempty hGU hSat hF1 hF2 hF3 hAmbient
  have hGBox : Good ⊆ Box := hGU.trans inter_subset_left
  have hCellBox (v : Fin N) : Sat v ⊆ Box := (hGood' v).1.trans hGBox
  refine ⟨N, Sat, hSatMeas, hSd, hCellBox, (ENNReal.toReal_pos_iff.mp hWPos).1.ne', ?_, hSharp, hRat⟩
  let U := ⋃ v, Sat v
  have hUB : U ⊆ Good := iUnion_subset fun v => (hGood' v).1
  have hTarget : (⋃ v, Sat v ∩ W) = U ∩ W := (iUnion_inter W Sat).symm
  have hOutside : Box \ (U ∩ W) ⊆ (Box \ Good) ∪ (Box \ W) ∪ ((Good \ U) ∩ W) := by
    intro x
    simp only [Set.mem_sdiff, mem_inter_iff, Set.mem_union]
    tauto
  have hGoodLoss : μ.real (Box \ Good) ≤ e ^ 2 * μ.real Box := by
    rw [measureReal_sdiff hGBox hGood.measurableSet]
    linarith only [hGoodMass]
  have hWLoss : μ.real (Box \ W) ≤ ε * μ.real Box := by
    rw [measureReal_sdiff hWsub hWM]
    linarith only [hW]
  have hLPos : 0 ≤ (1 + ε) ^ 2 * (1 + η) ^ 2 * θ := by positivity
  have hFineLoss : μ.real ((Good \ U) ∩ W) ≤ (1 + ε) ^ 2 * (1 + η) ^ 2 * θ * μ.real Box :=
    hLoss'.trans (mul_le_mul_of_nonneg_left (measureReal_mono hWsub) hLPos)
  rw [hTarget]
  refine (measureReal_mono hOutside).trans ((measureReal_union_le _ _).trans ?_)
  have hSum := add_le_add (measureReal_union_le (μ := μ) (Box \ Good) (Box \ W)) (le_refl
    (μ.real ((Good \ U) ∩ W)))
  exact hSum.trans ((add_le_add (add_le_add hGoodLoss hWLoss) hFineLoss).trans
    (by convert mul_le_mul_of_nonneg_right hLoss hBoxPos.le using 1; ring))

end RenormalisationCLT.Pesin.Maldonado
