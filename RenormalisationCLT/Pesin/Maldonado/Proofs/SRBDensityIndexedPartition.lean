import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityKernel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Identify a given plaque disintegration with the conditionals of its Borel index. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X A : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace A] [StandardBorelSpace A]

/-- The measurable index of a supported Markov disintegration determines
an ordinary measurable partition. Its Rokhlin conditionals agree with the
given disintegration at almost every point. -/
theorem exists_condMeasure_eq_of_indexed_partition
    {idx : X → A} (hIdx : Measurable idx) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure A) (κ : Kernel A X) [IsMarkovKernel κ]
    (hSupp : ∀ a, ∀ᵐ x ∂κ a, idx x = a)
    (hDis : ∀ S, MeasurableSet S → μ S = ∫⁻ a, κ a S ∂ν) :
    ∃ P : MeasurablePartition X,
      (∀ x, P.atom x = idx ⁻¹' {idx x}) ∧
      μ = κ ∘ₘ ν ∧ ∀ᵐ x ∂μ, P.condMeasure μ x = κ (idx x) := by
  classical
  let enc := MeasurableSpace.mapNatBool A
  have hEncM : Measurable enc := MeasurableSpace.measurable_mapNatBool A
  have hEnc : MeasurableEmbedding enc := hEncM.measurableEmbedding
    (MeasurableSpace.injective_mapNatBool A)
  let a₀ := idx (Classical.choice (inferInstance : Nonempty X))
  let read : (ℕ → Bool) → A := Function.extend enc id (fun _ => a₀)
  have hRead : Measurable read := hEnc.measurable_extend measurable_id measurable_const
  have hDecode (a : A) : read (enc a) = a := hEnc.injective.extend_apply _ _ _
  let P : MeasurablePartition X := {
    gen n := {x | enc (idx x) n = true}
    measurableSet_gen n := measurableSet_eq_fun
      ((measurable_pi_apply n).comp (hEncM.comp hIdx)) measurable_const }
  have hCode (x : X) : P.index x = enc (idx x) := by
    funext n
    simp [P, index]
  have hFiber (x : X) : P.atom x = idx ⁻¹' {idx x} := by
    ext y
    change P.index y = P.index x ↔ idx y = idx x
    rw [hCode, hCode]
    exact hEnc.injective.eq_iff
  let κ' := κ.comap read hRead
  have hκ' (a : A) : κ' (enc a) = κ a := by
    change (κ.comap read hRead) (enc a) = κ a
    rw [Kernel.comap_apply, hDecode]
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have h := hDis univ MeasurableSet.univ
    simp only [measure_univ, lintegral_const, one_mul] at h
    exact h ▸ measure_lt_top μ univ
  have hμ : μ = κ ∘ₘ ν := by
    ext S hS
    rw [Measure.bind_apply hS κ.aemeasurable]
    exact hDis S hS
  have hμ' : μ = κ' ∘ₘ (ν.map enc) := by
    ext S hS
    rw [Measure.bind_apply hS κ'.aemeasurable,
      lintegral_map (κ'.measurable_coe hS) hEncM, hDis S hS]
    exact lintegral_congr fun a => congrArg (fun m : Measure X => m S) (hκ' a).symm
  have hκsupp : ∀ᵐ b ∂ν.map enc, ∀ᵐ x ∂κ' b, P.index x = b := by
    have hEq : MeasurableSet {z : (ℕ → Bool) × X | P.index z.2 = z.1} :=
      measurableSet_eq_fun (P.measurable_index.comp measurable_snd) measurable_fst
    have hGood : MeasurableSet {b | ∀ᵐ x ∂κ' b, P.index x = b} := by
      simp_rw [ae_iff]
      exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := κ') hEq.compl)
        measurable_const
    rw [ae_map_iff hEncM.aemeasurable hGood]
    exact Eventually.of_forall fun a => by
      rw [hκ' a]
      filter_upwards [hSupp a] with x hx
      rw [hCode, hx]
  obtain ⟨_, h⟩ := condMeasure_of_fiber_kernel P (ν.map enc) κ' hκsupp
  simp only [condMeasure, ← hμ'] at h
  refine ⟨P, hFiber, hμ, ?_⟩
  filter_upwards [h] with x hx
  change P.condMeasure μ x = κ' (P.index x) at hx
  rwa [hCode, hκ'] at hx

end RenormalisationCLT.Pesin.MeasurablePartition
