import RenormalisationCLT.Pesin.Defs.SRB

/-!
# Conditional measures on positive-mass subatoms

When a finer measurable partition refines a coarser one, the finer
conditionals are normalized restrictions of the coarser conditionals on
subatoms of positive conditional mass. This is the disintegration step
needed when applying the one-step Jacobian rule on an increasing partition.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

private theorem atom_of_kernel_disintegration {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace.CountableOrCountablyGenerated A B]
    (κ : Kernel A (B × Y)) [IsFiniteKernel κ] (a : A) (b : B)
    (hb : κ.fst a {b} ≠ 0) {S : Set Y} (hS : MeasurableSet S) :
    κ.condKernel (a, b) S = (κ.fst a {b})⁻¹ * κ a ({b} ×ˢ S) := by
  have h := ProbabilityTheory.setLIntegral_condKernel_eq_measure_prod (κ := κ)
    a (MeasurableSet.singleton b) hS
  rw [lintegral_singleton] at h
  rw [← h, mul_left_comm, ENNReal.inv_mul_cancel hb (measure_ne_top _ _), mul_one]

set_option maxHeartbeats 900000 in
/-- Reconditioning onto a positive conditional-mass subatom amounts to a
normalized restriction of the original conditional measure. -/
theorem ae_condMeasure_finer_eq_normalized_restrict
    (P Q : MeasurablePartition X) (μ : Measure X) [IsFiniteMeasure μ]
    {r : (ℕ → Bool) → (ℕ → Bool)} (hr : Measurable r)
    (href : ∀ x, r (Q.index x) = P.index x) :
    ∀ᵐ x ∂μ, P.condMeasure μ x (Q.atom x) ≠ 0 →
      Q.condMeasure μ x =
        (P.condMeasure μ x (Q.atom x))⁻¹ • (P.condMeasure μ x).restrict (Q.atom x) := by
  let A := ℕ → Bool
  let π := fun x : X => (P.index x, x)
  let ξ := fun x : X => (Q.index x, x)
  have hπ : Measurable π := P.measurable_index.prodMk measurable_id
  have hξ : Measurable ξ := Q.measurable_index.prodMk measurable_id
  let ν := μ.map P.index
  let η := μ.map Q.index
  let κ := (μ.map π).condKernel
  let γ := κ.map ξ
  let ℓ : Kernel A X := γ.condKernel.comap (fun b => (r b, b)) (hr.prodMk measurable_id)
  have hκ (a : A) (B : Set A) (hB : MeasurableSet B) :
      γ.fst a B = κ a (Q.index ⁻¹' B) := by
    rw [Kernel.fst_apply' _ _ hB, Kernel.map_apply κ hξ]
    change ((κ a).map ξ) (Prod.fst ⁻¹' B) = _
    rw [Measure.map_apply hξ (measurable_fst hB)]
    rfl
  have hfst : (μ.map π).fst = ν := Measure.fst_map_prodMk P.measurable_index measurable_id
  have hMarg : η = γ.fst ∘ₘ ν := by
    ext B hB
    change (μ.map Q.index) B = (γ.fst ∘ₘ ν) B
    rw [Measure.bind_apply hB γ.fst.aemeasurable, Measure.map_apply Q.measurable_index hB]
    simp_rw [hκ _ B hB]
    rw [lintegral_map (κ.measurable_coe (Q.measurable_index hB)) P.measurable_index]
    exact (P.lintegral_condMeasure_apply μ (Q.measurable_index hB)).symm
  have hGraph : ∀ᵐ ab ∂(μ.map π), P.index ab.2 = ab.1 :=
    (ae_map_iff hπ.aemeasurable
      (measurableSet_eq_fun (P.measurable_index.comp measurable_snd) measurable_fst)).2
      (Eventually.of_forall fun _ => rfl)
  have hSupp : ∀ᵐ a ∂ν, ∀ᵐ x ∂κ a, P.index x = a := by
    rw [← (μ.map π).disintegrate κ, hfst] at hGraph
    exact Measure.ae_ae_of_ae_compProd hGraph
  have hRel : ∀ᵐ a ∂ν, ∀ᵐ b ∂γ.fst a, r b = a := by
    filter_upwards [hSupp] with a ha
    have hmap : γ.fst a = (κ a).map Q.index := by
      ext B hB
      rw [hκ a B hB, Measure.map_apply Q.measurable_index hB]
    rw [hmap, ae_map_iff Q.measurable_index.aemeasurable
      (measurableSet_eq_fun hr measurable_const)]
    simpa only [href] using ha
  have hRect (B : Set A) (hB : MeasurableSet B) (S : Set X) (hS : MeasurableSet S) :
      (η ⊗ₘ ℓ) (B ×ˢ S) = (μ.map ξ) (B ×ˢ S) := by
    rw [Measure.compProd_apply_prod hB hS, ← lintegral_indicator hB, hMarg,
      Measure.lintegral_bind γ.fst.aemeasurable ((ℓ.measurable_coe hS).indicator hB).aemeasurable]
    calc
      _ = ∫⁻ a, ∫⁻ b in B, γ.condKernel (a, b) S ∂γ.fst a ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hRel] with a ha
        rw [← lintegral_indicator hB]
        refine lintegral_congr_ae ?_
        filter_upwards [ha] with b hb
        change B.indicator (fun b => γ.condKernel (r b, b) S) b =
          B.indicator (fun b => γ.condKernel (a, b) S) b
        by_cases h : b ∈ B <;> simp [h, hb]
      _ = ∫⁻ a, γ a (B ×ˢ S) ∂ν := by
        exact lintegral_congr (fun a => ProbabilityTheory.setLIntegral_condKernel_eq_measure_prod
          (κ := γ) a hB hS)
      _ = ∫⁻ a, κ a (Q.index ⁻¹' B ∩ S) ∂ν := by
        have hpre : ξ ⁻¹' (B ×ˢ S) = Q.index ⁻¹' B ∩ S := by
          ext x
          simp [ξ]
        simp_rw [γ, Kernel.map_apply κ hξ, Measure.map_apply hξ (hB.prod hS), hpre]
      _ = μ (Q.index ⁻¹' B ∩ S) := by
        rw [lintegral_map (κ.measurable_coe ((Q.measurable_index hB).inter hS))
          P.measurable_index]
        exact P.lintegral_condMeasure_apply μ ((Q.measurable_index hB).inter hS)
      _ = (μ.map ξ) (B ×ˢ S) := by
        rw [Measure.map_apply hξ (hB.prod hS)]
        rfl
  have hDis : η ⊗ₘ ℓ = μ.map ξ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨B, hB, S, hS, rfl⟩
      exact hRect B hB S hS
    · simpa only [univ_prod_univ] using hRect univ MeasurableSet.univ univ MeasurableSet.univ
  have hfst' : (μ.map ξ).fst = η := Measure.fst_map_prodMk Q.measurable_index measurable_id
  have heq : (μ.map ξ).condKernel =ᵐ[η] ℓ := by
    rw [← hfst'] at hDis ⊢
    exact Kernel.ae_eq_of_compProd_eq (((μ.map ξ).disintegrate _).trans hDis.symm)
  filter_upwards [ae_of_ae_map Q.measurable_index.aemeasurable heq] with x hx
  intro hxpos
  change (μ.map ξ).condKernel (Q.index x) = (κ (P.index x) (Q.atom x))⁻¹ •
    (κ (P.index x)).restrict (Q.atom x)
  rw [hx]
  ext S hS
  have ha : γ.fst (P.index x) {Q.index x} ≠ 0 := by
    rw [hκ _ _ (MeasurableSet.singleton _)]
    exact hxpos
  have hpre₁ : Q.index ⁻¹' {Q.index x} = Q.atom x := by
    ext y
    rfl
  have hpre₂ : ξ ⁻¹' ({Q.index x} ×ˢ S) = S ∩ Q.atom x := by
    ext y
    simp [ξ, MeasurablePartition.atom, and_comm]
  change γ.condKernel (r (Q.index x), Q.index x) S = _
  rw [href, atom_of_kernel_disintegration γ _ _ ha hS,
    hκ _ _ (MeasurableSet.singleton _), hpre₁, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply hS, Kernel.map_apply κ hξ,
    Measure.map_apply hξ ((MeasurableSet.singleton _).prod hS), hpre₂]

end RenormalisationCLT.Pesin.MeasurablePartition
