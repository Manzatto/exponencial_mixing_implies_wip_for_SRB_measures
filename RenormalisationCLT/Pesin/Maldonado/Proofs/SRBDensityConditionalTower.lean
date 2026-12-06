import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIdentification
import Mathlib.Probability.Kernel.CondDistrib

/-! Successive disintegration along two nested measurable partitions. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

set_option maxHeartbeats 5000000 in
/-- The conditional of a coarser partition is the integral of the finer
conditionals over that coarse conditional. -/
theorem ae_condMeasure_eq_bind_finer
    (P Q : MeasurablePartition X) (μ : Measure X) [IsFiniteMeasure μ]
    (hRefine : MeasurableSpace.comap P.index inferInstance ≤
      MeasurableSpace.comap Q.index inferInstance) :
    ∀ᵐ x ∂μ, P.condMeasure μ x = (P.condMeasure μ x).bind (Q.condMeasure μ) := by
  obtain ⟨r, hr, hRead⟩ := P.exists_reindex_of_comap_le Q hRefine
  let A := ℕ → Bool
  let p (x : X) : A × X := (P.index x, x)
  let q (x : X) : A × X := (Q.index x, x)
  have hp : Measurable p := P.measurable_index.prodMk measurable_id
  let ρ := μ.map p
  let σ := μ.map q
  let κ := ρ.condKernel
  let η := σ.condKernel
  let : IsMarkovKernel (κ.map Q.index) := Kernel.IsMarkovKernel.map κ Q.measurable_index
  let γ := η ∘ₖ (κ.map Q.index)
  let : IsMarkovKernel γ := inferInstanceAs (IsMarkovKernel (η ∘ₖ (κ.map Q.index)))
  have hρFst : ρ.fst = μ.map P.index := Measure.fst_map_prodMk P.measurable_index measurable_id
  have hComp : ρ.fst ⊗ₘ γ = ρ := by
    as_aux_lemma =>
      refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
      · rintro _ ⟨B, hB, S, hS, rfl⟩
        change MeasurableSet B at hB
        change MeasurableSet S at hS
        let k (b : A) := η b S
        have hk : Measurable k := η.measurable_coe hS
        have hQ : Measurable (fun z : A × X => k (Q.index z.2)) :=
          (hk.comp Q.measurable_index).comp measurable_snd
        have hpreP : p ⁻¹' (B ×ˢ (univ : Set X)) = P.index ⁻¹' B := by
          ext x
          simp [p]
        have hpreQ : P.index ⁻¹' B = Q.index ⁻¹' (r ⁻¹' B) := by
          ext x
          simp [hRead]
        rw [Measure.compProd_apply_prod hB hS]
        calc
          _ = ∫⁻ a in B, ∫⁻ x, k (Q.index x) ∂κ a ∂ρ.fst := by
            apply lintegral_congr
            intro a
            change ((η ∘ₖ (κ.map Q.index)) a) S = _
            rw [Kernel.comp_apply' _ _ _ hS, Kernel.map_apply _ Q.measurable_index,
              lintegral_map hk Q.measurable_index]
          _ = ∫⁻ z in B ×ˢ univ, k (Q.index z.2) ∂ρ :=
            Measure.setLIntegral_condKernel_univ_right hQ hB
          _ = ∫⁻ x in P.index ⁻¹' B, k (Q.index x) ∂μ := by
            change ∫⁻ z in B ×ˢ univ, k (Q.index z.2) ∂(μ.map p) = _
            rw [Measure.restrict_map hp (hB.prod MeasurableSet.univ), lintegral_map hQ hp, hpreP]
          _ = μ (P.index ⁻¹' B ∩ S) := by
            rw [hpreQ]
            have h := setLIntegral_preimage_condDistrib (μ := μ) (Y := id)
              Q.measurable_index measurable_id.aemeasurable hS (hr hB)
            change (∫⁻ x in Q.index ⁻¹' (r ⁻¹' B), k (Q.index x) ∂μ) =
              μ (Q.index ⁻¹' (r ⁻¹' B) ∩ S) at h
            exact h
          _ = ρ (B ×ˢ S) := by
            change _ = (μ.map p) (B ×ˢ S)
            rw [Measure.map_apply hp (hB.prod hS)]
            congr 1
      · rw [← univ_prod_univ, Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.univ]
        simp [Measure.fst_univ]
  have hEq : κ =ᵐ[ρ.fst] γ :=
    Kernel.ae_eq_of_compProd_eq ((ρ.disintegrate κ).trans hComp.symm)
  rw [hρFst] at hEq
  filter_upwards [ae_of_ae_map P.measurable_index.aemeasurable hEq] with x hx
  change κ (P.index x) = (κ (P.index x)).bind (fun y => η (Q.index y))
  calc
    _ = γ (P.index x) := hx
    _ = _ := by
      ext S hS
      change ((η ∘ₖ (κ.map Q.index)) (P.index x)) S =
        ((κ (P.index x)).bind (⇑η ∘ Q.index)) S
      rw [Measure.bind_apply hS (η.measurable.comp Q.measurable_index).aemeasurable,
        Kernel.comp_apply' _ _ _ hS, Kernel.map_apply _ Q.measurable_index,
        lintegral_map (η.measurable_coe hS) Q.measurable_index]
      rfl

/-- A property that holds almost everywhere for the original measure also holds
almost everywhere for almost every conditional measure. -/
theorem ae_ae_condMeasure_of_ae (P : MeasurablePartition X) (μ : Measure X) [IsFiniteMeasure μ]
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(P.condMeasure μ x), p y := by
  rw [ae_iff] at hp
  obtain ⟨S, hSub, hMeas, hNull⟩ := exists_measurable_superset_of_null hp
  have hCMeas : Measurable (fun x => P.condMeasure μ x S) :=
    ((μ.map fun y => (P.index y, y)).condKernel.measurable_coe hMeas).comp P.measurable_index
  have hInt : (∫⁻ x, P.condMeasure μ x S ∂μ) = 0 :=
    (P.lintegral_condMeasure_apply μ hMeas).trans hNull
  filter_upwards [(lintegral_eq_zero_iff hCMeas).mp hInt] with x hx
  exact ae_iff.mpr (measure_mono_null hSub hx)

/-- Absolute continuity of the finer conditionals transfers to the coarser
ones when the reference measures agree along almost every coarse atom. -/
theorem ae_condMeasure_absolutelyContinuous_of_finer
    (P Q : MeasurablePartition X) (μ : Measure X) [IsFiniteMeasure μ]
    (hRefine : MeasurableSpace.comap P.index inferInstance ≤
      MeasurableSpace.comap Q.index inferInstance)
    (vol : X → Measure X)
    (hAC : ∀ᵐ y ∂μ, Q.condMeasure μ y ≪ vol y)
    (hVol : ∀ᵐ x ∂μ, ∀ᵐ y ∂(P.condMeasure μ x), vol y = vol x) :
    ∀ᵐ x ∂μ, P.condMeasure μ x ≪ vol x := by
  have hMeas : Measurable (Q.condMeasure μ) :=
    ((μ.map fun y => (Q.index y, y)).condKernel.measurable).comp Q.measurable_index
  filter_upwards [P.ae_condMeasure_eq_bind_finer Q μ hRefine, P.ae_ae_condMeasure_of_ae μ hAC, hVol]
    with x hEq hx hSame
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hNull
  rw [hEq, Measure.bind_apply hS hMeas.aemeasurable]
  have hZero : (fun y => Q.condMeasure μ y S) =ᵐ[P.condMeasure μ x] fun _ => 0 := by
    filter_upwards [hx, hSame] with y hy hVoly
    exact hy (by rwa [hVoly])
  rw [lintegral_congr_ae hZero, lintegral_zero]

end RenormalisationCLT.Pesin.MeasurablePartition
