import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityReferenceTrajectory
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition

/-! Transport the reference identity to the enlarging forward translates of the join. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

omit [StandardBorelSpace X] [Nonempty X] in
/-- Forgetting one of the past tests enlarges the increasing join atom. -/
theorem monotone_atom_backwardJoin_pullback_symm
    (P : MeasurablePartition X) (e : X ≃ᵐ X) (x : X) :
    Monotone (fun n : ℕ => ((P.backwardJoin e).pullback (e.symm.measurable.iterate n)).atom x) := by
  apply monotone_nat_of_le_succ
  intro n y hy
  have h := (P.mem_backwardJoin_atom_iff e ((⇑e.symm)^[n] x) ((⇑e.symm)^[n] y)).mp hy
  apply (P.mem_backwardJoin_atom_iff e ((⇑e.symm)^[n + 1] x) ((⇑e.symm)^[n + 1] y)).mpr
  intro j
  simpa only [Function.iterate_succ_apply' (f := ⇑e.symm) n,
    Function.iterate_succ_apply (f := ⇑e.symm) j] using h (j + 1)

/-- Conditional identities on the increasing join transport to its forward
translates. The one-step Jacobian rule and summability are used on every
translated atom. -/
theorem ae_condMeasure_backwardJoin_pullback_symm
    (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : MeasurePreserving e μ μ)
    (vol : Measure X) {φ : X → ℝ} (hφ : Measurable φ)
    (hξ : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, J.condMeasure μ x =
        normalizeReference ((vol.restrict (J.atom x)).withDensity (backwardJacWeight e.symm φ x)))
    (hJac : let J := P.backwardJoin e
      let R := fun i : ℕ => J.pullback (e.symm.measurable.iterate i)
      ∀ i, ∀ᵐ x ∂μ, ((vol.restrict ((R i).atom x)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e = vol.restrict (e '' (R i).atom x))
    (hSum : let J := P.backwardJoin e
      let R := fun i : ℕ => J.pullback (e.symm.measurable.iterate i)
      ∀ i, ∀ᵐ x ∂μ, ∀ᵐ y ∂(vol.restrict ((R i).atom x)),
        Summable (backwardLogJacTerm e.symm φ x y)) (n : ℕ) :
    let R := (P.backwardJoin e).pullback (e.symm.measurable.iterate n)
    ∀ᵐ x ∂μ, let m := (vol.restrict (R.atom x)).withDensity (backwardJacWeight e.symm φ x)
      m univ ≠ 0 ∧ m univ ≠ ∞ ∧ R.condMeasure μ x = normalizeReference m := by
  let J := P.backwardJoin e
  let R (i : ℕ) := J.pullback (e.symm.measurable.iterate i)
  have hCov := J.ae_condMeasure_map (e.symm.measurable.iterate n) μ
  simp only [condMeasure, (hμ.symm e |>.iterate n).map_eq] at hCov
  have hEvery : ∀ᵐ x ∂μ, ∀ i : ℕ,
      ((vol.restrict ((R i).atom ((⇑e)^[i] x))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          vol.restrict (e '' (R i).atom ((⇑e)^[i] x)) ∧
      ∀ᵐ y ∂(vol.restrict ((R i).atom ((⇑e)^[i] x))),
        Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y) :=
    ae_all_iff.mpr fun i => (hμ.iterate i).quasiMeasurePreserving.ae ((hJac i).and (hSum i))
  have hMove (i : ℕ) (x : X) : e '' (R i).atom ((⇑e)^[i] x) =
      (R (i + 1)).atom ((⇑e)^[i + 1] x) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change J.index ((⇑e.symm)^[i + 1] (e z)) =
        J.index ((⇑e.symm)^[i + 1] ((⇑e)^[i + 1] x))
      rw [Function.iterate_succ_apply (f := ⇑e.symm) i, e.symm_apply_apply,
        Function.iterate_succ_apply' (f := ⇑e) i, Function.iterate_succ_apply (f := ⇑e.symm) i,
        e.symm_apply_apply]
      exact hz
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change J.index ((⇑e.symm)^[i] (e.symm y)) = J.index ((⇑e.symm)^[i] ((⇑e)^[i] x))
      change J.index ((⇑e.symm)^[i + 1] y) =
        J.index ((⇑e.symm)^[i + 1] ((⇑e)^[i + 1] x)) at hy
      rwa [Function.iterate_succ_apply (f := ⇑e.symm) i,
        Function.iterate_succ_apply' (f := ⇑e) i, Function.iterate_succ_apply (f := ⇑e.symm) i,
        e.symm_apply_apply] at hy
  have hFwd : ∀ᵐ x ∂μ, (J.condMeasure μ x).map ((⇑e)^[n]) =
      normalizeReference ((vol.restrict ((R n).atom ((⇑e)^[n] x))).withDensity
        (backwardJacWeight e.symm φ ((⇑e)^[n] x))) := by
    filter_upwards [hξ, hEvery] with x hx h
    let m (i : ℕ) := vol.restrict ((R i).atom ((⇑e)^[i] x))
    have hPush (i : ℕ) (hi : i < n) :
        ((m i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e = m (i + 1) :=
      (h i).1.trans (congrArg vol.restrict (hMove i x))
    rw [hx]
    exact map_normalizeReference_backwardJacWeight_iterate e hφ x m n hPush (fun i _ => (h i).2)
  filter_upwards [hCov, (hμ.symm e |>.iterate n).quasiMeasurePreserving.ae hFwd] with x hx hF
  let m := (vol.restrict ((R n).atom x)).withDensity (backwardJacWeight e.symm φ x)
  have hInv : (⇑e)^[n] ((⇑e.symm)^[n] x) = x := (show LeftInverse (⇑e) (⇑e.symm) from e.apply_symm_apply).iterate n x
  have hId : (⇑e)^[n] ∘ (⇑e.symm)^[n] = id := funext fun x =>
    (show LeftInverse (⇑e) (⇑e.symm) from e.apply_symm_apply).iterate n x
  change J.condMeasure μ ((⇑e.symm)^[n] x) = ((R n).condMeasure μ x).map ((⇑e.symm)^[n]) at hx
  rw [hInv, hx, Measure.map_map (e.measurable.iterate n) (e.symm.measurable.iterate n),
    hId, Measure.map_id] at hF
  have hOne : normalizeReference m univ = 1 := by
    rw [← hF]
    simp [condMeasure]
  rw [normalizeReference, _root_.smul_apply, smul_eq_mul] at hOne
  exact ⟨fun hm => by rw [hm, mul_zero] at hOne; exact zero_ne_one hOne,
    fun hm => by rw [hm, ENNReal.inv_top, zero_mul] at hOne; exact zero_ne_one hOne, hF⟩

end RenormalisationCLT.Pesin.MeasurablePartition
