import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDisintegration
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Disintegration

/-! Retain terminal plaques by testing their conditional mass on good endpoints. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {τ ξ r l : ℝ}

/-- The terminal plaques that give positive conditional mass to the set of
good endpoints have measurable indices. Their union contains almost every
good endpoint in the disintegration carrier. -/
theorem PlaqueDisintegration.exists_crossing_carrier
    (P : PlaqueDisintegration C B ξ r l τ) (hΞ : Nonempty P.Ξ)
    {E : Set M} (hE : MeasurableSet E) :
    ∃ (G : Set P.Ξ) (V : Set M), @MeasurableSet _ P.mΞ G ∧ MeasurableSet V ∧
      V = ⋃ a : G, B.plaqueOf C ξ r τ (P.boxIndex a) (P.ctr a) ∧
      μ ((E ∩ P.carrier) \ V) = 0 ∧
      (∀ a ∈ G, (E ∩ B.plaqueOf C ξ r τ (P.boxIndex a) (P.ctr a)).Nonempty) ∧
      ∀ A, MeasurableSet A → μ (A ∩ V) =
        @lintegral G (MeasurableSpace.comap Subtype.val P.mΞ)
          (@Measure.comap G P.Ξ (MeasurableSpace.comap Subtype.val P.mΞ) P.mΞ Subtype.val P.quotient)
          (fun a => P.kernel (a : P.Ξ) A) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.kernel := P.isMarkovKernel_kernel
  obtain ⟨idx, hIdx, hIdxW⟩ := P.exists_ambientIndex hΞ
  let G := {a : P.Ξ | P.kernel a E ≠ 0}
  let V := P.carrier ∩ idx ⁻¹' G
  let W (a : P.Ξ) := B.plaqueOf C ξ r τ (P.boxIndex a) (P.ctr a)
  have hG : MeasurableSet G := (measurableSet_eq_fun (P.kernel.measurable_coe hE) measurable_const).compl
  obtain ⟨hV, _, hDisint⟩ := restrict_disintegration_to_indices μ P.quotient P.kernel W idx hIdx hIdxW
    P.support P.measurableSet_carrier P.disintegration_carrier hG
  refine ⟨G, V, hG, hV, ?_, ?_, ?_, hDisint⟩
  · ext x
    constructor
    · intro hx
      have hUnion : x ∈ ⋃ w, W w := by rw [← P.carrier_eq]; exact hx.1
      obtain ⟨w, hw⟩ := mem_iUnion.mp hUnion
      have hwG := hx.2
      change idx x ∈ G at hwG
      rw [hIdxW w x hw] at hwG
      exact mem_iUnion.mpr ⟨⟨w, hwG⟩, hw⟩
    · intro hx
      obtain ⟨w, hw⟩ := mem_iUnion.mp hx
      refine ⟨?_, ?_⟩
      · rw [P.carrier_eq]
        exact mem_iUnion.mpr ⟨(w : P.Ξ), hw⟩
      · change idx x ∈ G
        rw [hIdxW w x hw]
        exact w.2
  · have hEq : (E ∩ P.carrier) \ V = (idx ⁻¹' Gᶜ ∩ E) ∩ P.carrier := by
      ext x
      simp only [V, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    rw [hEq, P.disintegration_carrier _ ((hIdx hG.compl).inter hE)]
    simp_rw [SRBDensityAux.kernel_apply_preimage_inter W idx hIdxW P.kernel P.support Gᶜ E]
    have hZero (w : P.Ξ) : Gᶜ.indicator (fun a => P.kernel a E) w = 0 := by
      by_cases hw : w ∈ G
      · exact indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using hw) _
      · classical
        have hmeas : w ∈ Gᶜ := hw
        rw [indicator_of_mem hmeas]
        exact Classical.not_not.mp hw
    simp_rw [hZero, lintegral_zero]
  · intro a ha
    by_contra h
    have hAE : Eᶜ ∈ ae (P.kernel a) := by
      filter_upwards [P.support a] with x hx hxe
      exact h ⟨x, hxe, hx⟩
    have hNull := mem_ae_iff.mp hAE
    rw [compl_compl] at hNull
    exact ha hNull

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
