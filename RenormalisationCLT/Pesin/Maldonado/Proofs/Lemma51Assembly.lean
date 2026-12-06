import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52E1FromFoliation
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Pieces
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Plaques

/-! Assemble the selected unstable partition of Lemma 5.1 at a fixed time. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {τ e D γ ξ r l ρ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
/-- Retain whole plaques, preserving their original conditional measures.
The discarded source boxes may be included in the exceptional-set bound. -/
theorem exists_lemma51_pieces_of_selected_boxes
    (hB : IsGoodBoxFamily C τ (e ^ 1000) D γ l r ξ B)
    (he : e ∈ Ioo 0 (1 / 8 : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hBudget : 3 * e ^ 1000 + (2 * e ^ 80) / (ε / 2) < ε)
    (P : PlaqueDisintegration C B ξ r l τ)
    (hSize : ∀ i, ∀ z ∈ B.goodCenters C ξ r l τ i, B.plaqueOf C ξ r τ i z ⊆ C.localUnstable z ρ)
    (J : Finset (Fin B.N)) (hJ : 1 - e ^ 80 < μ.real (⋃ j ∈ J, B.box C ξ r j))
    {H : Set M} (hH : MeasurableSet H) (hExc : μ H < ENNReal.ofReal (e ^ 1000))
    {p : P.Ξ → Prop} (hp : ∀ᵐ w ∂P.quotient, P.boxIndex w ∈ J → p w) :
    ∃ (P' : UnstablePieces C τ ε ρ) (lift : P'.Ξ → P.Ξ) (q : P'.K → P'.Ξ),
      @Measurable _ _ _ P'.mΞ q ∧ (∀ w, P'.piece w = Subtype.val '' (q ⁻¹' {w})) ∧
      Function.Injective lift ∧
      (∀ w, P'.piece w = B.plaqueOf C ξ r τ (P.boxIndex (lift w)) (P.ctr (lift w))) ∧
      (∀ w, P'.cond w = P.kernel (lift w)) ∧
      ∀ w, P'.cond w H < ENNReal.ofReal ε ∧ p (lift w) := by
  generalize ha_eq : e ^ (1000 : ℕ) = a at hB hBudget hExc
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.kernel := P.isMarkovKernel_kernel
  let S := ⋃ i, B.plaqueUnion C ξ r l τ i
  let G := ⋃ j ∈ J, B.box C ξ r j
  let H' := H ∪ Gᶜ
  let W (a : P.Ξ) := B.plaqueOf C ξ r τ (P.boxIndex a) (P.ctr a)
  have he₁ : e ≤ 1 := he.2.le.trans (by norm_num)
  have ha : 0 < a := ha_eq ▸ pow_pos he.1 1000
  have ha80 : a ≤ e ^ 80 := ha_eq ▸
    pow_le_pow_of_le_one he.1.le he₁ (show 80 ≤ 1000 by decide)
  have hGoodMass : μ.real Sᶜ ≤ 2 * a := by
    apply measureReal_compl_biUnion_le hB ha.le (B.plaqueUnion C ξ r l τ)
    exact fun i => by simpa only [Set.sdiff_eq] using hB.plaques_cover i
  have hGmeas : MeasurableSet G :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ : i ∈ J => hB.measurableSet_box i
  have hH'meas : MeasurableSet H' := hH.union hGmeas.compl
  have hSpos : 1 - 3 * a < μ.real S := by
    rw [measureReal_compl P.measurableSet_union, probReal_univ] at hGoodMass
    linarith only [hGoodMass, ha]
  have hKpos : 0 < μ.real S := by
    have hb : 3 * a < ε := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity [he.1])) hBudget
    linarith only [hSpos, hb, hε₁]
  have hCarrier : ENNReal.ofReal (1 - 3 * a) < μ P.carrier := by
    rw [P.measure_carrier_eq, ← ofReal_measureReal (measure_ne_top μ S)]
    exact (ENNReal.ofReal_lt_ofReal_iff hKpos).mpr hSpos
  have hΞ : Nonempty P.Ξ := by
    by_contra! h
    have hEmpty : P.carrier = ∅ := by
      rw [P.carrier_eq]
      ext x
      simp only [mem_iUnion, mem_empty_iff_false, iff_false]
      rintro ⟨w, hw⟩
      exact h.false w
    have hpos : 0 < μ P.carrier := by
      rw [P.measure_carrier_eq]
      exact (ENNReal.toReal_pos_iff.mp hKpos).1
    simp only [hEmpty, measure_empty, lt_self_iff_false] at hpos
  have hGloss : μ Gᶜ < ENNReal.ofReal (e ^ 80) := by
    rw [← ofReal_measureReal (measure_ne_top μ Gᶜ)]
    apply (ENNReal.ofReal_lt_ofReal_iff (pow_pos he.1 80)).mpr
    rw [measureReal_compl hGmeas, probReal_univ]
    linarith only [hJ]
  have hH' : μ H' < ENNReal.ofReal (2 * e ^ 80) := by
    calc
      _ ≤ μ H + μ Gᶜ := measure_union_le _ _
      _ < ENNReal.ofReal (a) + ENNReal.ofReal (e ^ 80) :=
        ENNReal.add_lt_add hExc hGloss
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add ha.le (pow_nonneg he.1.le 80), two_mul]
        exact ENNReal.ofReal_le_ofReal (add_le_add ha80 le_rfl)
  obtain ⟨idx, hIdx, hIdxW⟩ := P.exists_ambientIndex hΞ
  obtain ⟨P', lift, q, hq, hFiber, hLift, hPiece, hCond, hTake⟩ :=
    exists_lemma51_unstablePieces_of_disintegration P.quotient P.kernel W P.ctr idx hIdx hIdxW
      P.disjoint (fun w => (P.centers w).1.1.2) (fun w => hSize _ _ (P.centers w).1.1) P.support
      P.measurableSet_carrier P.carrier_eq P.disintegration_carrier hH'meas (half_pos hε) (half_lt_self hε)
      hε₁ hBudget hCarrier hH' hp
  refine ⟨P', lift, q, hq, hFiber, hLift, hPiece, hCond, fun w => ?_⟩
  obtain ⟨hSmall, hProp⟩ := hTake w
  refine ⟨(measure_mono (subset_union_left : H ⊆ H')).trans_lt hSmall, hProp ?_⟩
  by_contra hOut
  have hOutside : H' ∈ ae (P.kernel (lift w)) := (P.support (lift w)).mono fun x hx =>
    Or.inr fun hxG => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxG
      have hne : P.boxIndex (lift w) ≠ j := fun heq => hOut (heq.symm ▸ hj)
      exact (Set.disjoint_left.mp (hB.disjoint hne)) hx.2 hxj
  have hEq : P'.cond w H' = 1 := by
    rw [hCond w]
    exact (mem_ae_iff_prob_eq_one hH'meas).mp hOutside
  exact (not_lt_of_ge (by rw [hEq, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε₁)) hSmall

end RenormalisationCLT.Pesin.Maldonado
