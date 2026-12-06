import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIndexedDensity
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIndexedPartition
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueIdentification
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityReference

/-! Recover the indexed plaque density from the exhaustion by dynamic atoms. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {M A : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
  [MeasurableSpace A] [StandardBorelSpace A]

/-- The backward product formula on the exhausting dynamic atoms gives the
same formula for any indexed plaque disintegration. The ambient measure may
be restricted to a Borel carrier before taking its plaque conditionals. -/
theorem ae_indexed_plaque_density_of_atomExhaustion
    (R : ℕ → MeasurablePartition M) (μ : Measure M) [IsFiniteMeasure μ]
    (vol : Measure M) {X : Set M} (hX : MeasurableSet X)
    (ν : Measure A) (κ : Kernel A M) [IsMarkovKernel κ]
    (W : A → Set M) (idx : M → A) (hIdx : Measurable idx)
    (hW : ∀ a, MeasurableSet (W a)) (hWX : ∀ a, W a ⊆ X)
    (hOwn : ∀ a, ∀ y ∈ W a, idx y = a) (hSupp : ∀ a, ∀ᵐ y ∂κ a, y ∈ W a)
    (hDis : ∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ a, κ a S ∂ν)
    {g : M → M} (hg : Measurable g) {φ : M → ℝ} (hφ : Measurable φ)
    (hCond : ∀ n, ∀ᵐ x ∂μ,
      let m := (vol.restrict ((R n).atom x)).withDensity (backwardJacWeight g φ x)
      m univ ≠ 0 ∧ m univ ≠ ∞ ∧ (R n).condMeasure μ x = normalizeReference m)
    (hCut : ∀ n, ∀ᵐ x ∂μ.restrict X, vol (W (idx x) ∩ (R n).atom x) ≠ 0)
    (hExhaust : ∀ᵐ x ∂μ.restrict X, Monotone (fun n => (R n).atom x) ∧
      W (idx x) ⊆ ⋃ n, (R n).atom x)
    (hMass : ∀ᵐ x ∂μ.restrict X,
      let m := (vol.restrict (W (idx x))).withDensity (backwardJacWeight g φ x)
      m univ ≠ 0 ∧ m univ ≠ ∞)
    (hSum : ∀ᵐ a ∂ν, ∀ y ∈ W a, ∀ z ∈ W a, Summable (backwardLogJacTerm g φ y z)) :
    ∀ᵐ a ∂ν, ∃ ρ : M → ℝ≥0∞, κ a = (vol.restrict (W a)).withDensity ρ ∧
      ∀ y ∈ W a, ∀ z ∈ W a, ρ y = backwardJacWeight g φ z y * ρ z := by
  have hSupp' (a : A) : ∀ᵐ y ∂κ a, idx y = a := (hSupp a).mono (hOwn a)
  obtain ⟨Q, hAtom, hμ, hκ⟩ :=
    MeasurablePartition.exists_condMeasure_eq_of_indexed_partition hIdx (μ.restrict X) ν κ hSupp'
      (fun S hS => by rw [Measure.restrict_apply hS]; exact hDis S hS)
  let U (x : M) := W (idx x)
  have hU : ∀ᵐ x ∂μ.restrict X, MeasurableSet (U x) ∧ U x ⊆ Q.atom x ∧
      ∀ᵐ y ∂Q.condMeasure (μ.restrict X) x, y ∈ U x := by
    filter_upwards [hκ] with x hx
    refine ⟨hW _, ?_, hx ▸ hSupp (idx x)⟩
    intro y hy
    rw [hAtom]
    exact hOwn _ _ hy
  let volX := vol.restrict X
  have hWeight := measurable_backwardJacWeight hg hφ
  have hCondX (n : ℕ) : ∀ᵐ x ∂μ.restrict X,
      let m := (volX.restrict ((R n).atom x)).withDensity (backwardJacWeight g φ x)
      m univ ≠ 0 ∧ m univ ≠ ∞ ∧ (R n).condMeasure (μ.restrict X) x = normalizeReference m := by
    have h := ae_condMeasure_restrict_eq_normalizeReference (R n) μ hX g φ
      (fun x => vol.restrict ((R n).atom x)) (hCond n)
    filter_upwards [h, hCut n, Measure.restrict_le_self.absolutelyContinuous.ae_le (hCond n)]
      with x hx hPos hM
    have hAtomM : MeasurableSet ((R n).atom x) :=
      measurableSet_eq_fun (R n).measurable_index measurable_const
    have hEq : (vol.restrict ((R n).atom x)).restrict X = volX.restrict ((R n).atom x) := by
      change _ = (vol.restrict X).restrict ((R n).atom x)
      rw [Measure.restrict_restrict hX, Measure.restrict_restrict hAtomM, inter_comm]
    rw [hEq] at hx
    let m := (volX.restrict ((R n).atom x)).withDensity (backwardJacWeight g φ x)
    have hVol : (volX.restrict ((R n).atom x)) univ ≠ 0 := by
      change ((vol.restrict X).restrict ((R n).atom x)) univ ≠ 0
      rw [Measure.restrict_apply_univ, Measure.restrict_apply hAtomM]
      exact fun hn => hPos (measure_mono_null (by
        intro y hy
        exact ⟨hy.2, hWX _ hy.1⟩) hn)
    have hAC : (volX.restrict ((R n).atom x)) ≪ m :=
      withDensity_absolutelyContinuous' (hWeight x).aemeasurable
        (Eventually.of_forall (backwardJacWeight_ne_zero g φ x))
    have hLe : m ≤ (vol.restrict ((R n).atom x)).withDensity (backwardJacWeight g φ x) := by
      change (volX.restrict ((R n).atom x)).withDensity (backwardJacWeight g φ x) ≤ _
      rw [← hEq, ← restrict_withDensity hX]
      exact Measure.restrict_le_self
    exact ⟨fun he => hVol (hAC he), ne_top_of_le_ne_top hM.2.1 (hLe univ), hx⟩
  have hCutX (n : ℕ) : ∀ᵐ x ∂μ.restrict X, volX (U x ∩ (R n).atom x) ≠ 0 := by
    filter_upwards [hCut n] with x hx
    have hA : MeasurableSet ((R n).atom x) :=
      measurableSet_eq_fun (R n).measurable_index measurable_const
    change (vol.restrict X) (U x ∩ (R n).atom x) ≠ 0
    rwa [Measure.restrict_apply ((hW _).inter hA),
      inter_eq_left.mpr (inter_subset_left.trans (hWX _))]
  have hM (x : M) : volX.restrict (U x) = vol.restrict (W (idx x)) := by
    change (vol.restrict X).restrict (W (idx x)) = _
    rw [Measure.restrict_restrict (hW _), inter_eq_left.mpr (hWX _)]
  have hMassX : ∀ᵐ x ∂μ.restrict X, let m := (volX.restrict (U x)).withDensity (backwardJacWeight g φ x)
      m univ ≠ 0 ∧ m univ ≠ ∞ := by
    filter_upwards [hMass] with x hx
    simpa only [hM] using hx
  have hExact := Q.ae_condMeasure_eq_normalizeReference_of_atomExhaustion R (μ.restrict X) volX
    hWeight (backwardJacWeight_ne_zero g φ) hCondX U hU hCutX hExhaust hMassX
  apply ae_plaque_withDensity_of_normalizeReference ν κ hμ W idx
    (fun a => (hSupp a).mono fun y hy => ⟨hy, hOwn a y hy⟩) hg hφ ?_ hSum
  filter_upwards [hExact, hκ] with x hx hk
  exact hk.symm.trans (by simpa only [hM] using hx)

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
