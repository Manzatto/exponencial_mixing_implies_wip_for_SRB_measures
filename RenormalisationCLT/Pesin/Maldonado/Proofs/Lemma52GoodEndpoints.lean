import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52CrossingComparisons
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents

/-! The exceptional set for choosing complete intermediate unstable plaques. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ s ε D γ ξ r l ξb rb lb ρ : ℝ}

theorem BoxFamily.PlaqueDisintegration.measureReal_compl_carrier_le
    (Q : PlaqueDisintegration C Bb ξb rb lb τ)
    (hBb : IsGoodBoxFamily C τ s D γ lb rb ξb Bb) (hs : 0 ≤ s) :
    μ.real Q.carrierᶜ ≤ 2 * s := by
  rw [measureReal_compl Q.measurableSet_carrier, probReal_univ, measureReal_def, Q.measure_carrier_eq,
    ← measureReal_def, ← probReal_univ (μ := μ), ← measureReal_compl Q.measurableSet_union]
  exact measureReal_compl_biUnion_le hBb hs _ (fun i => by simpa only [sdiff_eq] using hBb.plaques_cover i)

theorem BoxFamily.PlaqueDisintegration.nonempty_of_precision_lt_half
    (Q : PlaqueDisintegration C Bb ξb rb lb τ)
    (hBb : IsGoodBoxFamily C τ s D γ lb rb ξb Bb) (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    Nonempty Q.Ξ := by
  by_contra! h
  have hEmpty : Q.carrier = ∅ := by
    rw [Q.carrier_eq]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => h.false (mem_iUnion.mp hx).choose)
  have hBound := Q.measureReal_compl_carrier_le hBb hs
  rw [hEmpty, compl_empty, probReal_univ] at hBound
  linarith

/-- A crossing may fail because its source misses the core, or because its
endpoint misses the regular part of the terminal cores and plaque carrier. -/
def lemma52_badCrossingSet (B Bb : BoxFamily M du ds) (C : LyapunovCharts T μ lam δ du ds)
    (τ ξ r l ξb rb lb : ℝ) (Q : PlaqueDisintegration C Bb ξb rb lb τ) (n : ℕ) : Set M :=
  (⋃ i, B.coreBox C ξ r l i)ᶜ ∪
    ((⇑T)^[n]) ⁻¹' ((C.pesinSet τ)ᶜ ∪ (⋃ i, Bb.coreBox C ξb rb lb i)ᶜ ∪ Q.carrierᶜ)

theorem lemma52_badCrossingSet_bound (hT : MeasurePreserving T μ μ) (n : ℕ)
    (hB : IsGoodBoxFamily C τ s D γ l r ξ B) (hBb : IsGoodBoxFamily C τ s D γ lb rb ξb Bb)
    (hs : 0 ≤ s) (Q : PlaqueDisintegration C Bb ξb rb lb τ) :
    MeasurableSet (lemma52_badCrossingSet B Bb C τ ξ r l ξb rb lb Q n) ∧
    μ.real (lemma52_badCrossingSet B Bb C τ ξ r l ξb rb lb Q n) ≤ 8 * s := by
  let S := (⋃ i, B.coreBox C ξ r l i)ᶜ
  let V := (C.pesinSet τ)ᶜ ∪ (⋃ i, Bb.coreBox C ξb rb lb i)ᶜ ∪ Q.carrierᶜ
  have hS : MeasurableSet S := (MeasurableSet.iUnion (measurableSet_coreBox hB)).compl
  have hV : MeasurableSet V := ((C.measurableSet_pesinSet τ).compl.union
    (MeasurableSet.iUnion (measurableSet_coreBox hBb)).compl).union Q.measurableSet_carrier.compl
  have hmS := measureReal_compl_union_coreBox_le hB hs
  have hmR := measureReal_compl_pesinSet_le hBb hs
  have hmV := measureReal_compl_union_coreBox_le hBb hs
  have hmQ := Q.measureReal_compl_carrier_le hBb hs
  change MeasurableSet (S ∪ ((⇑T)^[n]) ⁻¹' V) ∧ μ.real (S ∪ ((⇑T)^[n]) ⁻¹' V) ≤ _
  refine ⟨hS.union ((hT.iterate n).measurable hV), (measureReal_union_le _ _).trans ?_⟩
  change μ.real S + (μ (((⇑T)^[n]) ⁻¹' V)).toReal ≤ _
  rw [(hT.iterate n).measure_preimage hV.nullMeasurableSet]
  have hμV := (measureReal_union_le (μ := μ) ((C.pesinSet τ)ᶜ ∪ (⋃ i, Bb.coreBox C ξb rb lb i)ᶜ)
    Q.carrierᶜ).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  change μ.real V ≤ _ at hμV
  change μ.real S + μ.real V ≤ 8 * s
  linarith only [hmS, hmR, hmV, hmQ, hμV]

set_option maxHeartbeats 650000 in
/-- Restrict to terminal plaques meeting a good source endpoint and transfer
the saturated-cell comparison. The loss in the pullback outside the
exceptional set is null on the source partition. -/
theorem exists_lemma52_crossing_comparison_of_good_endpoints
    (hT : MeasurePreserving T μ μ) (n : ℕ)
    (P : UnstablePieces C τ ε ρ) (hP : Nonempty P.Ξ)
    (q : P.K → P.Ξ) (hq : @Measurable _ _ _ P.mΞ q)
    (hFiber : ∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w}))
    (sourceIndex : P.Ξ → Fin B.N) (sourceCenter : P.Ξ → M)
    (hSourceCenter : ∀ w, sourceCenter w ∈ B.goodCenters C ξ r l τ (sourceIndex w))
    (hPiece : ∀ w, P.piece w = B.plaqueOf C ξ r τ (sourceIndex w) (sourceCenter w))
    (hB : IsGoodBoxFamily C τ s D γ l r ξ B) (hBb : IsGoodBoxFamily C τ s D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hξb : 0 < ξb)
    (Q : PlaqueDisintegration C Bb ξb rb lb τ) (hQ : Nonempty Q.Ξ)
    (hFull : ∀ (j : Fin B.N) (i : Fin Bb.N) (z x : M),
      z ∈ B.goodCenters C ξ r l τ j → x ∈ B.plaqueOf C ξ r τ j z → x ∈ B.coreBox C ξ r l j →
      (⇑T)^[n] x ∈ Bb.goodCenters C ξb rb lb τ i →
      Bb.plaqueOf C ξb rb τ i ((⇑T)^[n] x) ⊆ (⇑T)^[n] '' B.plaqueOf C ξ r τ j z)
    (j : Fin Bb.N) {ι : Type*} (Cell : ι → Set M) (hCell : ∀ i, MeasurableSet (Cell i))
    (ratio : ι → ℝ≥0∞) (hFinite : ∀ i, ratio i ≠ ∞) (a : ℝ)
    (hRatio : letI := Q.mΞ; ∀ i, ∀ᵐ w ∂Q.quotient,
      Q.boxIndex w = j → ApproxMul a (Q.kernel w (Cell i)) (ratio i)) :
    let H := lemma52_badCrossingSet B Bb C τ ξ r l ξb rb lb Q n
    ∃ V : Set M, MeasurableSet V ∧ V ⊆ Bb.box C ξb rb j ∧
      μ ((P.K \ H) ∩ (⇑T)^[n] ⁻¹' (Bb.box C ξb rb j \ V)) = 0 ∧
      (letI := P.mΞ; ∀ i, ∀ᵐ w ∂P.ζ,
        ApproxMul a (P.cond w ((⇑T)^[n] ⁻¹' (Cell i ∩ V))) (ratio i * P.cond w ((⇑T)^[n] ⁻¹' V))) := by
  let H := lemma52_badCrossingSet B Bb C τ ξ r l ξb rb lb Q n
  let E := (⇑T.symm)^[n] ⁻¹' (P.K \ H) ∩ Bb.box C ξb rb j
  have hH : MeasurableSet H := (MeasurableSet.iUnion (measurableSet_coreBox hB)).compl.union
    ((hT.iterate n).measurable (((C.measurableSet_pesinSet τ).compl.union
      (MeasurableSet.iUnion (measurableSet_coreBox hBb)).compl).union Q.measurableSet_carrier.compl))
  have hE : MeasurableSet E :=
    ((T.symm.continuous.measurable.iterate n) (P.measurableSet_K.diff hH)).inter (hBb.measurableSet_box j)
  have hInv := (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n
  have hInv' := (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n
  have hRegular (x : M) (hx : x ∉ H) :
      (x ∈ ⋃ i, B.coreBox C ξ r l i) ∧ (⇑T)^[n] x ∈ C.pesinSet τ ∧
        ((⇑T)^[n] x ∈ ⋃ i, Bb.coreBox C ξb rb lb i) ∧ (⇑T)^[n] x ∈ Q.carrier := by
    simpa only [H, lemma52_badCrossingSet, Set.mem_union, mem_compl_iff, mem_preimage, not_or, not_not,
      and_assoc] using hx
  have hCross (v : Q.Ξ) (hv : (E ∩ Bb.plaqueOf C ξb rb τ (Q.boxIndex v) (Q.ctr v)).Nonempty) :
      ∃ w, (⇑T.symm)^[n] '' Bb.plaqueOf C ξb rb τ (Q.boxIndex v) (Q.ctr v) ⊆ P.piece w := by
    obtain ⟨y, hyE, hyW⟩ := hv
    let x := (⇑T.symm)^[n] y
    have hxK : x ∈ P.K := hyE.1.1
    obtain ⟨hCore, hReg, hCore', _⟩ := hRegular x hyE.1.2
    let w := q ⟨x, hxK⟩
    have hxW : x ∈ P.piece w := by
      rw [hFiber w]
      exact ⟨⟨x, hxK⟩, mem_singleton w, rfl⟩
    have hxP : x ∈ B.plaqueOf C ξ r τ (sourceIndex w) (sourceCenter w) := hPiece w ▸ hxW
    obtain ⟨i, hi⟩ := mem_iUnion.mp hCore
    have hix : i = sourceIndex w := by
      by_contra hne
      exact (Set.disjoint_left.mp (hB.disjoint hne)) (coreBox_subset_box i hi) hxP.2
    obtain ⟨j', hj'⟩ := mem_iUnion.mp hCore'
    have hjv : j' = Q.boxIndex v := by
      by_contra hne
      exact (Set.disjoint_left.mp (hBb.disjoint hne)) (coreBox_subset_box j' hj')
        (show (⇑T)^[n] x ∈ Bb.box C ξb rb (Q.boxIndex v) by simpa only [x, hInv' y] using hyW.2)
    have hEnd : (⇑T)^[n] x ∈ Bb.goodCenters C ξb rb lb τ (Q.boxIndex v) := ⟨hjv ▸ hj', hReg⟩
    have hyEnd : y ∈ Bb.goodCenters C ξb rb lb τ (Q.boxIndex v) := by simpa only [x, hInv' y] using hEnd
    have hySelf : y ∈ Bb.plaqueOf C ξb rb τ (Q.boxIndex v) y := by
      refine ⟨⟨0, ⟨⟨0, fun k => by simp [bwd_zero_of_chart C y k]⟩, ?_⟩, C.chart_zero y hyEnd.2.1⟩, hyW.2⟩
      simpa using hτ
    have hEq : Bb.plaqueOf C ξb rb τ (Q.boxIndex v) (Q.ctr v) =
        Bb.plaqueOf C ξb rb τ (Q.boxIndex v) y :=
      (hBb.plaque_eq_or_disjoint _ _ (Q.centers v).1.1 _ hyEnd).resolve_right
        (fun hd => (Set.disjoint_left.mp hd) hyW hySelf)
    refine ⟨w, ?_⟩
    rintro u ⟨v', hv', rfl⟩
    rw [hEq] at hv'
    have hFin := hFull (sourceIndex w) (Q.boxIndex v) (sourceCenter w) x (hSourceCenter w) hxP (hix ▸ hi) hEnd
    obtain ⟨u, hu, huEq⟩ := hFin (by simpa only [x, hInv' y] using hv')
    rw [← huEq, hInv u, hPiece w]
    exact hu
  obtain ⟨V, hV, hVBox, hNull, hComp⟩ :=
    exists_lemma52_crossing_comparison hT n P hP q hq hFiber hBb hξb Q hQ j hE inter_subset_right
      hCross Cell hCell ratio hFinite a hRatio
  refine ⟨V, hV, hVBox, ?_, hComp⟩
  have hV' := (hE.inter Q.measurableSet_carrier).diff hV
  have hNull' : μ ((⇑T)^[n] ⁻¹' ((E ∩ Q.carrier) \ V)) = 0 := by
    rwa [(hT.iterate n).measure_preimage hV'.nullMeasurableSet]
  apply measure_mono_null ?_ hNull'
  intro x hx
  have hE' : (⇑T)^[n] x ∈ E :=
    ⟨show (⇑T.symm)^[n] ((⇑T)^[n] x) ∈ P.K \ H by
      rw [hInv x]
      exact hx.1, hx.2.1⟩
  exact ⟨⟨hE', (hRegular x hx.1.2).2.2.2⟩, hx.2.2⟩

end RenormalisationCLT.Pesin.Maldonado
