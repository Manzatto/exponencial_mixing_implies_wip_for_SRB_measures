import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityReference

/-! Restrict the change of variables on plaques to the iterated partition atoms. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MeasurableSpace X]

/-- Local Jacobians on the partition atoms give a trajectory of reference
volumes along any iterated refinement. The intermediate measure is the
reference volume restricted to the transported refinement atom. -/
theorem exists_reference_trajectory_of_atom_jacobian
    (P : MeasurablePartition X) (e : X ≃ᵐ X) (vol : Measure X)
    (φ : X → ℝ) (n : ℕ) (x : X)
    (hmono : Monotone (fun i : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate i)).index) inferInstance))
    (hJac : ∀ i < n,
      (((vol.restrict (P.atom ((⇑e)^[i] x))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e) =
          vol.restrict (e '' P.atom ((⇑e)^[i] x)))
    (hSum : ∀ i < n, ∀ᵐ y ∂(vol.restrict (P.atom ((⇑e)^[i] x))),
      Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y)) :
    ∃ w : ℕ → Measure X,
      w 0 = (vol.restrict (P.atom x)).restrict ((P.pullback (e.measurable.iterate n)).atom x) ∧
      w n = vol.restrict (P.atom ((⇑e)^[n] x)) ∧
      (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
        w (i + 1)) ∧
      (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y)) := by
  let Q (i : ℕ) := P.pullback (e.measurable.iterate i)
  let B (i : ℕ) := ((⇑e.symm)^[i]) ⁻¹' ((Q n).atom x)
  have hMeas (i : ℕ) : MeasurableSet (B i) := (e.symm.measurable.iterate i)
    (measurableSet_eq_fun (Q n).measurable_index measurable_const)
  have hLeft (i : ℕ) : LeftInverse ((⇑e)^[i]) ((⇑e.symm)^[i]) :=
    (show LeftInverse (⇑e) (⇑e.symm) from e.apply_symm_apply).iterate i
  have hSub (i : ℕ) (hi : i ≤ n) : B i ⊆ P.atom ((⇑e)^[i] x) := by
    obtain ⟨r, _, hr⟩ := (Q i).exists_reindex_of_comap_le (Q n) (hmono hi)
    intro y hy
    change (Q n).index ((⇑e.symm)^[i] y) = (Q n).index x at hy
    have h := congrArg r hy
    rw [hr, hr, index_pullback, index_pullback, hLeft i y] at h
    exact h
  have hImage (i : ℕ) : e '' B i = B (i + 1) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ((⇑e.symm)^[i]) z ∈ (Q n).atom x at hz
      change ((⇑e.symm)^[i + 1]) (e z) ∈ (Q n).atom x
      simpa only [Function.iterate_succ_apply, MeasurableEquiv.symm_apply_apply] using hz
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change ((⇑e.symm)^[i]) (e.symm y) ∈ (Q n).atom x
      change ((⇑e.symm)^[i + 1]) y ∈ (Q n).atom x at hy
      simpa only [Function.iterate_succ_apply] using hy
  have hFinal : B n = P.atom ((⇑e)^[n] x) := by
    ext y
    change P.index (((⇑e)^[n]) (((⇑e.symm)^[n]) y)) = P.index ((⇑e)^[n] x) ↔
      P.index y = P.index ((⇑e)^[n] x)
    rw [hLeft n y]
  refine ⟨fun i => vol.restrict (B i), ?_, congrArg vol.restrict hFinal, ?_, ?_⟩
  · change vol.restrict (B 0) = (vol.restrict (P.atom ((⇑e)^[0] x))).restrict (B 0)
    rw [Measure.restrict_restrict_of_subset (hSub 0 (Nat.zero_le _))]
  · intro i hi
    have hCut := congrArg (fun m : Measure X => m.restrict (e '' B i)) (hJac i hi)
    have hEmb := e.measurableEmbedding
    rw [Measure.restrict_map e.measurable (hEmb.measurableSet_image.mpr (hMeas i)),
      e.injective.preimage_image, restrict_withDensity (hMeas i),
      Measure.restrict_restrict_of_subset (hSub i hi.le),
      Measure.restrict_restrict_of_subset (image_mono (hSub i hi.le)), hImage] at hCut
    exact hCut
  · intro i hi
    have hLe : vol.restrict (B i) ≤ vol.restrict (P.atom ((⇑e)^[i] x)) :=
      Measure.restrict_mono (hSub i hi.le) le_rfl
    exact ae_mono hLe (hSum i hi)

end RenormalisationCLT.Pesin.MeasurablePartition
