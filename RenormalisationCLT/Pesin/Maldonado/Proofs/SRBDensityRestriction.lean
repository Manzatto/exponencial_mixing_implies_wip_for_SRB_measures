import RenormalisationCLT.Pesin.Defs.SRB
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Restricting a conditional measure to a smaller plaque

When a measurable subset cuts across a partition, the conditional measures
for the restricted total measure are obtained by restriction and normalization.
This applies to intersections of two subordinate partitions, without assuming
that the restriction is a union of partition atoms.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

set_option maxHeartbeats 700000 in
/-- Restricting a finite measure to a measurable set restricts and normalizes
its conditional measures on each atom met with positive conditional mass. -/
theorem ae_condMeasure_restrict (P : MeasurablePartition X) (μ : Measure X)
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(μ.restrict S),
      P.condMeasure (μ.restrict S) x =
        (P.condMeasure μ x S)⁻¹ • (P.condMeasure μ x).restrict S := by
  classical
  let A := ℕ → Bool
  let g := fun x : X => (P.index x, x)
  have hg : Measurable g := P.measurable_index.prodMk measurable_id
  let joint := μ.map g
  let jointS := (μ.restrict S).map g
  let κ := joint.condKernel
  let p (a : A) := κ a S
  have hp : Measurable p := κ.measurable_coe hS
  have hpfin (a : A) : p a ≠ ∞ := measure_ne_top _ _
  let w (a : A) (b : X) : ℝ≥0∞ :=
    if p a = 0 then 1 else S.indicator (fun _ => (p a)⁻¹) b
  have hw : Measurable (Function.uncurry w) := by
    change Measurable (fun ab : A × X => if p ab.1 = 0 then (1 : ℝ≥0∞)
      else S.indicator (fun _ => (p ab.1)⁻¹) ab.2)
    have he : Measurable (fun ab : A × X => S.indicator (fun _ => (p ab.1)⁻¹) ab.2) := by
      change Measurable (fun ab : A × X => if ab.2 ∈ S then (p ab.1)⁻¹ else 0)
      exact Measurable.ite (measurable_snd hS) ((hp.comp measurable_fst).inv) measurable_const
    exact Measurable.ite (measurableSet_eq_fun (hp.comp measurable_fst) measurable_const)
      measurable_const he
  let κS := κ.withDensity w
  have hκ₀ (a : A) (ha : p a = 0) : κS a = κ a := by
    rw [Kernel.withDensity_apply _ hw]
    simp [w, ha]
  have hκ₁ (a : A) (ha : p a ≠ 0) : κS a = (p a)⁻¹ • (κ a).restrict S := by
    rw [Kernel.withDensity_apply _ hw]
    change (κ a).withDensity (fun b => if p a = 0 then 1 else
      S.indicator (fun _ => (p a)⁻¹) b) = _
    simp only [ite_eq_right ha]
    rw [withDensity_indicator hS, withDensity_const]
  have : IsMarkovKernel κS := ⟨fun a => ⟨by
    by_cases ha : p a = 0
    · rw [hκ₀ a ha, measure_univ]
    · rw [hκ₁ a ha, _root_.smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ, ENNReal.inv_mul_cancel ha (hpfin a)]⟩⟩
  have hrestrict : jointS = joint.restrict (Set.univ ×ˢ S) := by
    rw [Measure.restrict_map hg (MeasurableSet.univ.prod hS)]
    have hpre : g ⁻¹' (Set.univ ×ˢ S) = S := by
      ext x
      simp [g]
    rw [hpre]
  have hfstS : jointS.fst = joint.fst.withDensity p := by
    ext B hB
    rw [hrestrict, Measure.fst_apply hB, Measure.restrict_apply (measurable_fst hB),
      withDensity_apply _ hB]
    have he : Prod.fst ⁻¹' B ∩ Set.univ ×ˢ S = B ×ˢ S := by
      ext ab
      simp
    rw [he]
    simpa only [κ, p] using
      (Measure.setLIntegral_condKernel_eq_measure_prod (ρ := joint) hB hS).symm
  have hcomp : jointS.fst ⊗ₘ κS = jointS := by
    rw [hfstS, Measure.withDensity_compProd_withDensity hp hw, hrestrict,
      ← withDensity_indicator_one (MeasurableSet.univ.prod hS)]
    conv_rhs => rw [← joint.disintegrate κ]
    apply withDensity_congr_ae
    have hMeas : MeasurableSet {ab : A × X |
        p ab.1 * w ab.1 ab.2 = (Set.univ ×ˢ S).indicator (fun _ => 1) ab} :=
      measurableSet_eq_fun ((hp.comp measurable_fst).mul hw)
        (measurable_const.indicator (MeasurableSet.univ.prod hS))
    change ∀ᵐ ab ∂(joint.fst ⊗ₘ κ), p ab.1 * w ab.1 ab.2 =
      (Set.univ ×ˢ S).indicator (fun _ => 1) ab
    rw [Measure.ae_compProd_iff hMeas]
    refine Eventually.of_forall fun a => ?_
    by_cases ha : p a = 0
    · have he : ∀ᵐ b ∂κ a, b ∉ S := by
        simpa [ae_iff] using ha
      filter_upwards [he] with b hb
      simp [ha, hb]
    · refine Eventually.of_forall fun b => ?_
      by_cases hb : b ∈ S
      · simp [w, ha, hb, ENNReal.mul_inv_cancel ha (hpfin a)]
      · simp [w, ha, hb]
  have heq : jointS.condKernel =ᵐ[jointS.fst] κS :=
    Kernel.ae_eq_of_compProd_eq ((jointS.disintegrate jointS.condKernel).trans hcomp.symm)
  have hpos : ∀ᵐ a ∂jointS.fst, p a ≠ 0 := by
    rw [hfstS, ae_withDensity_iff hp]
    exact Eventually.of_forall fun _ h => h
  have hfsts : jointS.fst = (μ.restrict S).map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  rw [hfsts] at heq hpos
  filter_upwards [ae_of_ae_map P.measurable_index.aemeasurable heq,
    ae_of_ae_map P.measurable_index.aemeasurable hpos] with x hx hxpos
  change jointS.condKernel (P.index x) = (p (P.index x))⁻¹ • (κ (P.index x)).restrict S
  rw [hx, hκ₁ _ hxpos]

end RenormalisationCLT.Pesin.MeasurablePartition
