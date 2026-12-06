import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRefinedKernel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Read the past plaque label and restrict its transported volume to the join atom. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [StandardBorelSpace A] [Nonempty A]

/-- On the increasing atom, the kernel obtained from a marked seed visit is
the ambient reference measure restricted to that atom. The kernels supplied
at each time represent the actual reference measure on the transported cut. -/
theorem exists_backwardJoin_volumeKernel
    (P : MeasurablePartition X) (e : X ≃ᵐ X) {μ : Measure X} (m : Measure X)
    {U W : Set X} (idx : U → A) (L : A → Set X)
    (hMark : ∀ x, P.index x 0 = true ↔ x ∈ U ∩ W)
    (hAtom : ∀ x, ∀ hx : x ∈ U ∩ W, P.atom x = L (idx ⟨x, hx.1⟩) ∩ W)
    (hCode : ∀ x, ∀ hx : x ∈ U ∩ W,
      (fun k => P.index x (k + 1)) = MeasurableSpace.mapNatBool A (idx ⟨x, hx.1⟩))
    (hVisit : ∀ᵐ x ∂μ, ∃ n : ℕ, (⇑e.symm)^[n] x ∈ U ∩ W)
    (V : ℕ → Kernel A X) [∀ n, IsSFiniteKernel (V n)]
    (hV : ∀ n a, V n a = m.restrict ((⇑e)^[n] '' (L a ∩ W)))
    {base : A → X} (hBase : Measurable base) :
    ∃ (K : Kernel (ℕ → Bool) X) (b : (ℕ → Bool) → X) (past : (ℕ → Bool) → ℕ),
      IsSFiniteKernel K ∧ Measurable b ∧ Measurable past ∧
      ∀ᵐ x ∂μ, let J := P.backwardJoin e
        let n := past (J.index x)
        ∃ hx : (⇑e.symm)^[n] x ∈ U ∩ W,
          K (J.index x) = m.restrict (J.atom x) ∧
          b (J.index x) = (⇑e)^[n] (base (idx ⟨(⇑e.symm)^[n] x, hx.1⟩)) := by
  classical
  let enc := MeasurableSpace.mapNatBool A
  have hEnc : MeasurableEmbedding enc :=
    Measurable.measurableEmbedding (MeasurableSpace.measurable_mapNatBool A)
      (MeasurableSpace.injective_mapNatBool A)
  let decode : (ℕ → Bool) → A := Function.extend enc id (fun _ => Classical.choice inferInstance)
  have hDecode : Measurable decode := hEnc.measurable_extend measurable_id measurable_const
  let tail (a : ℕ → Bool) (k : ℕ) := a (k + 1)
  have hTail : Measurable tail := Measurable.of_eval fun _ => measurable_pi_apply _
  let read := decode ∘ tail
  have hRead : Measurable read := hDecode.comp hTail
  have hLabel (x : X) (hx : x ∈ U ∩ W) : read (P.index x) = idx ⟨x, hx.1⟩ := by
    change decode (tail (P.index x)) = _
    rw [show tail (P.index x) = enc (idx ⟨x, hx.1⟩) from hCode x hx]
    exact hEnc.injective.extend_apply _ _ _
  let V' (n : ℕ) : Kernel (ℕ → Bool) X := (V n).comap read hRead
  let _ (n : ℕ) : IsSFiniteKernel (V' n) := inferInstanceAs (IsSFiniteKernel ((V n).comap read hRead))
  let b' (n : ℕ) := (⇑e)^[n] ∘ base ∘ read
  obtain ⟨K, b, past, hK, hb, hpast, hAt⟩ :=
    P.exists_backwardJoin_referenceKernel_of_past e (mark := fun a => a 0)
      (measurable_pi_apply 0) V' (base := b')
      (fun n => (e.measurable.iterate n).comp (hBase.comp hRead))
  refine ⟨K, b, past, hK, hb, hpast, ?_⟩
  filter_upwards [hVisit] with x hx
  let J := P.backwardJoin e
  let n := past (J.index x)
  let y := (⇑e.symm)^[n] x
  have hPastMark : ∃ j : ℕ, P.index ((⇑e.symm)^[j] x) 0 = true := by
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, (hMark _).mpr hj⟩
  have hy : y ∈ U ∩ W := (hMark y).mp ((hAt x).2.2 hPastMark)
  refine ⟨hy, ?_, ?_⟩
  · have hSub : J.atom x ⊆ (⇑e)^[n] '' (L (idx ⟨y, hy.1⟩) ∩ W) := by
      intro z hz
      refine ⟨(⇑e.symm)^[n] z, ?_, e.right_inv.iterate n z⟩
      rw [← hAtom y hy]
      exact (P.mem_backwardJoin_atom_iff e x z).mp hz n
    have hMeas : MeasurableSet (J.atom x) :=
      measurableSet_eq_fun J.measurable_index measurable_const
    have hEq := (hAt x).1
    change K (J.index x) = (V' n (P.index y)).restrict (J.atom x) at hEq
    rw [hEq]
    change ((V n).comap read hRead (P.index y)).restrict (J.atom x) = _
    rw [Kernel.comap_apply, hLabel y hy, hV, Measure.restrict_restrict hMeas,
      inter_eq_left.mpr hSub]
  · have hEq := (hAt x).2.1
    change b (J.index x) = (⇑e)^[n] (base (read (P.index y))) at hEq
    rwa [hLabel y hy] at hEq

/-- Every forward translate of the join atom is carried by a forward
translate of one marked seed atom on almost every leaf. -/
theorem ae_backwardJoin_pullback_symm_subset_image_seed
    (P : MeasurablePartition X) (e : X ≃ᵐ X) {μ : Measure X}
    (hμ : MeasurePreserving e μ μ) {S : Set X}
    (hVisit : ∀ᵐ x ∂μ, ∃ n : ℕ, (⇑e.symm)^[n] x ∈ S) (i : ℕ) :
    ∀ᵐ x ∂μ, ∃ n : ℕ, let y := (⇑e.symm)^[n + i] x
      y ∈ S ∧ ((P.backwardJoin e).pullback (e.symm.measurable.iterate i)).atom x ⊆
        (⇑e)^[n + i] '' P.atom y := by
  filter_upwards [((hμ.symm e).iterate i).quasiMeasurePreserving.ae hVisit] with x hx
  obtain ⟨n, hn⟩ := hx
  let J := P.backwardJoin e
  refine ⟨n, by rwa [Function.iterate_add_apply], ?_⟩
  intro z hz
  have hz' : (⇑e.symm)^[i] z ∈ J.atom ((⇑e.symm)^[i] x) := hz
  have hInv : RightInverse (⇑e.symm) (⇑e) := e.apply_symm_apply
  refine ⟨(⇑e.symm)^[n + i] z, ?_, hInv.iterate (n + i) z⟩
  simpa only [Function.iterate_add_apply] using
    (P.mem_backwardJoin_atom_iff e ((⇑e.symm)^[i] x) ((⇑e.symm)^[i] z)).mp hz' n

end RenormalisationCLT.Pesin.MeasurablePartition
