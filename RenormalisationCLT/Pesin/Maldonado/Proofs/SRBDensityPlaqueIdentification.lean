import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityACTransfer
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityExhaustion

/-! Transfer the reference identity from an exhaustion of partition atoms to plaques. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

set_option maxHeartbeats 1200000 in
/-- If the restrictions of a weighted reference measure identify the
conditionals on a sequence of enlarging atoms, the same weighted measure
identifies the conditionals of any plaque partition exhausted by those
atoms. Positive volume of the common cuts is enough on the reference side. -/
theorem ae_condMeasure_eq_normalizeReference_of_atomExhaustion
    (Q : MeasurablePartition X) (R : ℕ → MeasurablePartition X)
    (μ : Measure X) [IsFiniteMeasure μ] (vol : Measure X)
    {w : X → X → ℝ≥0∞} (hw : ∀ x, Measurable (w x)) (hwpos : ∀ x y, w x y ≠ 0)
    (hCond : ∀ n, ∀ᵐ x ∂μ, let m := (vol.restrict ((R n).atom x)).withDensity (w x)
      m univ ≠ 0 ∧ m univ ≠ ∞ ∧ (R n).condMeasure μ x = normalizeReference m)
    (S : X → Set X) (hS : ∀ᵐ x ∂μ, MeasurableSet (S x) ∧ S x ⊆ Q.atom x ∧
      ∀ᵐ y ∂(Q.condMeasure μ x), y ∈ S x)
    (hCut : ∀ n, ∀ᵐ x ∂μ, vol (S x ∩ (R n).atom x) ≠ 0)
    (hExhaust : ∀ᵐ x ∂μ, Monotone (fun n => (R n).atom x) ∧
      S x ⊆ ⋃ n, (R n).atom x)
    (hMass : ∀ᵐ x ∂μ, let m := (vol.restrict (S x)).withDensity (w x)
      m univ ≠ 0 ∧ m univ ≠ ∞) :
    ∀ᵐ x ∂μ, Q.condMeasure μ x = normalizeReference ((vol.restrict (S x)).withDensity (w x)) := by
  have hMeas (P : MeasurablePartition X) (x : X) : MeasurableSet (P.atom x) :=
    measurableSet_eq_fun P.measurable_index measurable_const
  have hCompare (n : ℕ) : ∀ᵐ x ∂μ, Q.condMeasure μ x ((R n).atom x) ≠ 0 →
      normalizeReference ((Q.condMeasure μ x).restrict ((R n).atom x)) =
      normalizeReference (((vol.restrict (S x)).withDensity (w x)).restrict ((R n).atom x)) := by
    as_aux_lemma =>
      let C := Q.commonRefinement (R n)
      let left (s : ℕ → Bool) (k : ℕ) := s (Nat.pair 0 k)
      let right (s : ℕ → Bool) (k : ℕ) := s (Nat.pair 1 k)
      have hLeft : Measurable left := Measurable.of_eval fun _ => measurable_pi_apply _
      have hRight : Measurable right := Measurable.of_eval fun _ => measurable_pi_apply _
      have h0 (x : X) : left (C.index x) = Q.index x :=
        funext (commonRefinement_index_left Q (R n) x)
      have h1 (x : X) : right (C.index x) = (R n).index x :=
        funext (commonRefinement_index_right Q (R n) x)
      filter_upwards [Q.ae_condMeasure_finer_eq_normalized_restrict C μ hLeft h0,
        (R n).ae_condMeasure_finer_eq_normalized_restrict C μ hRight h1, hCond n, hCut n,
        hS, Q.ae_condMeasure_mem_atom μ] with x hL hR hx hCutx hSx hQsupport
      intro hQpos
      let B := Q.atom x ∩ (R n).atom x
      let m := (vol.restrict ((R n).atom x)).withDensity (w x)
      let v := (vol.restrict (S x)).withDensity (w x)
      have hB : C.atom x = B := commonRefinement_atom Q (R n) x
      have hRestrQ : (Q.condMeasure μ x).restrict (C.atom x) =
          (Q.condMeasure μ x).restrict ((R n).atom x) := by
        rw [hB]
        change (Q.condMeasure μ x).restrict (Q.atom x ∩ (R n).atom x) = _
        rw [inter_comm, ← Measure.restrict_restrict (hMeas (R n) x),
          Measure.restrict_eq_self_of_ae_mem hQsupport]
      have hQB : Q.condMeasure μ x (C.atom x) ≠ 0 := by
        rw [← Measure.restrict_apply_univ, hRestrQ, Measure.restrict_apply_univ]
        exact hQpos
      have hVolB : m.restrict (C.atom x) = (vol.restrict B).withDensity (w x) := by
        rw [hB, restrict_withDensity ((hMeas Q x).inter (hMeas (R n) x)),
          Measure.restrict_restrict_of_subset inter_subset_right]
      have hAlign : (m.restrict (C.atom x)).restrict (S x) = v.restrict ((R n).atom x) := by
        rw [hVolB, restrict_withDensity hSx.1, restrict_withDensity (hMeas (R n) x),
          Measure.restrict_restrict hSx.1, Measure.restrict_restrict (hMeas (R n) x)]
        congr 2
        ext y
        change (y ∈ S x ∧ y ∈ Q.atom x ∧ y ∈ (R n).atom x) ↔
          (y ∈ (R n).atom x ∧ y ∈ S x)
        exact ⟨fun hy => ⟨hy.2.2, hy.1⟩, fun hy => ⟨hy.2, hSx.2.1 hy.2, hy.1⟩⟩
      have hMpos : m (C.atom x) ≠ 0 := by
        rw [← Measure.restrict_apply_univ, hVolB]
        have hac : vol.restrict B ≪ (vol.restrict B).withDensity (w x) :=
          withDensity_absolutelyContinuous' (hw x).aemeasurable (Eventually.of_forall (hwpos x))
        intro hnull
        exact hCutx (measure_mono_null (inter_subset_inter_left _ hSx.2.1)
          (by simpa only [Measure.restrict_apply_univ] using hac hnull))
      have hRB : (R n).condMeasure μ x (C.atom x) ≠ 0 := by
        rw [hx.2.2, normalizeReference, _root_.smul_apply, smul_eq_mul]
        exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hx.2.1) hMpos
      let Qcut := (Q.condMeasure μ x).restrict ((R n).atom x)
      let Mcut := m.restrict (C.atom x)
      have hEq : normalizeReference Qcut = normalizeReference Mcut := by
        calc
          _ = C.condMeasure μ x := by
            change normalizeReference ((Q.condMeasure μ x).restrict ((R n).atom x)) = _
            rw [← hRestrQ]
            simpa only [normalizeReference, Measure.restrict_apply_univ] using (hL hQB).symm
          _ = normalizeReference (((R n).condMeasure μ x).restrict (C.atom x)) := by
            rw [hR hRB, normalizeReference, Measure.restrict_apply_univ]
          _ = _ := by
            rw [hx.2.2]
            exact normalizeReference_restrict_smul _ _ (ENNReal.inv_ne_zero.mpr hx.2.1)
              (ENNReal.inv_ne_top.mpr hx.1)
      have hQle : Qcut ≤ Q.condMeasure μ x := Measure.restrict_le_self
      have hQω : Qcut.restrict (S x) = Qcut :=
        Measure.restrict_eq_self_of_ae_mem (hQle.absolutelyContinuous.ae_le hSx.2.2)
      have hQzero : Qcut univ ≠ 0 := by rwa [Measure.restrict_apply_univ]
      have hQtop : Qcut univ ≠ ∞ := by
        have hOne : Q.condMeasure μ x univ = 1 := by simp [condMeasure]
        apply ne_top_of_le_ne_top ENNReal.one_ne_top
        rw [← hOne]
        exact hQle univ
      have hMzero : Mcut univ ≠ 0 := by rwa [Measure.restrict_apply_univ]
      have hMtop : Mcut univ ≠ ∞ := by
        exact ne_top_of_le_ne_top hx.2.1
          ((show Mcut ≤ m from Measure.restrict_le_self) univ)
      calc
        normalizeReference Qcut = normalizeReference ((normalizeReference Qcut).restrict (S x)) := by
          change _ = normalizeReference (((Qcut univ)⁻¹ • Qcut).restrict (S x))
          rw [normalizeReference_restrict_smul _ _ (ENNReal.inv_ne_zero.mpr hQtop)
            (ENNReal.inv_ne_top.mpr hQzero), hQω]
        _ = normalizeReference ((normalizeReference Mcut).restrict (S x)) := congrArg
          (fun η : Measure X => normalizeReference (η.restrict (S x))) hEq
        _ = _ := by
          change normalizeReference (((Mcut univ)⁻¹ • Mcut).restrict (S x)) = _
          rw [normalizeReference_restrict_smul _ _ (ENNReal.inv_ne_zero.mpr hMtop)
            (ENNReal.inv_ne_top.mpr hMzero), hAlign]
  filter_upwards [ae_all_iff.mpr hCompare, hExhaust, hMass, hS] with x h hx hMassx hSx
  let ν := (vol.restrict (S x)).withDensity (w x)
  let μx := Q.condMeasure μ x
  have hνsupport : ∀ᵐ y ∂ν, y ∈ S x :=
    (withDensity_absolutelyContinuous (vol.restrict (S x)) (w x)).ae_le (ae_restrict_mem hSx.1)
  have hν : ∀ᵐ y ∂ν, y ∈ ⋃ n, (R n).atom x := hνsupport.mono (fun _ hy => hx.2 hy)
  have hμx : ∀ᵐ y ∂μx, y ∈ ⋃ n, (R n).atom x := hSx.2.2.mono (fun _ hy => hx.2 hy)
  let : IsFiniteMeasure ν := ⟨hMassx.2.lt_top⟩
  let : IsProbabilityMeasure μx := inferInstanceAs (IsProbabilityMeasure
    ((μ.map fun y => (Q.index y, y)).condKernel (Q.index x)))
  have hμpos : μx univ ≠ 0 := by simp
  have hEx : ∃ n, μx ((R n).atom x) ≠ 0 := by
    by_contra! hn
    have hFull := Measure.restrict_eq_self_of_ae_mem hμx
    apply hμpos
    rw [← hFull, Measure.restrict_apply_univ]
    exact measure_iUnion_null hn
  obtain ⟨n, hn⟩ := hEx
  have hEv : ∀ᶠ k : ℕ in atTop, μx ((R k).atom x) ≠ 0 :=
    (eventually_ge_atTop n).mono fun k hk => (pos_iff_ne_zero.mp
      ((pos_iff_ne_zero.mpr hn).trans_le (measure_mono (hx.1 hk))))
  have hEq := normalizeReference_eq_of_exhaustion hμpos hMassx.1 hx.1 hμx hν
    (hEv.mono fun k hk => h k hk)
  have hNorm : normalizeReference μx = μx := by
    change (μx univ)⁻¹ • μx = μx
    simp
  rw [hNorm] at hEq
  exact hEq

end RenormalisationCLT.Pesin.MeasurablePartition
