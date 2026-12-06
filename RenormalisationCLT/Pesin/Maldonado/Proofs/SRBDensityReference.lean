import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIdentification
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityAEGeneration
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRefinement
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRestriction
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityKernel

/-!
# Identification of canonical unstable reference measures

Combines the Jacobian change of variables and the disintegration over nested
partitions with the martingale argument. The input is a leaf-volume reference
on the atoms of a generating increasing partition, with its geometric
Jacobian rule on the iterated subatoms.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

open MeasurablePartition

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

set_option maxHeartbeats 900000 in
/-- A reference measure with the target marginal and canonical unstable
conditionals coincides with the target measure, provided the reference leaf
volumes obey the change of variables along iterated subatoms. -/
theorem eq_of_canonical_reference_of_rnDeriv (P : MeasurablePartition X) (e : X ≃ᵐ X)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hμ : MeasurePreserving e μ μ) (hbase : μ.map P.index = ν.map P.index)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hgen : AEStronglyMeasurable[⨆ n : ℕ, MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance]
      (fun x => (μ.rnDeriv ν x).toReal) ν)
    {φ : X → ℝ} (hφ : Measurable φ) (m : X → Measure X)
    (h₀ : ∀ᵐ x ∂μ, let weighted := (m x).withDensity (backwardJacWeight e.symm φ x)
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ P.condMeasure ν x = normalizeReference weighted)
    (hpos : ∀ n : ℕ, ∀ᵐ x ∂μ,
      P.condMeasure ν x ((P.pullback (e.measurable.iterate n)).atom x) ≠ 0)
    (hJac : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ∃ w : ℕ → Measure X,
        w 0 = (m x).restrict ((P.pullback (e.measurable.iterate n)).atom x) ∧
        w n = m ((⇑e)^[n] x) ∧
        (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          w (i + 1)) ∧
        (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y))) :
    μ = ν := by
  apply P.eq_of_refinement_of_aestronglyMeasurable_rnDeriv e hμν hμ hbase hmono hgen
  intro n
  let Q := P.pullback (e.measurable.iterate n)
  have hle : MeasurableSpace.comap P.index inferInstance ≤
      MeasurableSpace.comap Q.index inferInstance := hmono (Nat.zero_le n)
  obtain ⟨r, hr, hrel⟩ := P.exists_reindex_of_comap_le Q hle
  have hRefine : ∀ᵐ x ∂μ, P.condMeasure ν x (Q.atom x) ≠ 0 →
      Q.condMeasure ν x =
        (P.condMeasure ν x (Q.atom x))⁻¹ • (P.condMeasure ν x).restrict (Q.atom x) :=
    hμν.ae_le (P.ae_condMeasure_finer_eq_normalized_restrict Q ν hr hrel)
  have hNext : ∀ᵐ x ∂μ, let y := (⇑e)^[n] x
      P.condMeasure ν y = normalizeReference ((m y).withDensity (backwardJacWeight e.symm φ y)) := by
    have hbase_ref : ∀ᵐ y ∂μ, P.condMeasure ν y =
        normalizeReference ((m y).withDensity (backwardJacWeight e.symm φ y)) :=
      h₀.mono fun _ h => h.2.2
    have hmap := (hμ.iterate n).map_eq
    rw [← hmap] at hbase_ref
    exact ae_of_ae_map (e.measurable.iterate n).aemeasurable hbase_ref
  filter_upwards [h₀, hpos n, hJac n, hRefine, hNext] with x hx hxp htrans hrefine hnext
  obtain ⟨w, hw₀, hwₙ, hwJac, hwSum⟩ := htrans
  let weighted := (m x).withDensity (backwardJacWeight e.symm φ x)
  have hweighted₀ : weighted univ ≠ 0 := hx.1
  have hweightedfin : weighted univ ≠ ∞ := hx.2.1
  have hatom : MeasurableSet (Q.atom x) := Q.measurable_index (MeasurableSet.singleton _)
  have hRestrict :
      Q.condMeasure ν x = normalizeReference ((w 0).withDensity (backwardJacWeight e.symm φ x)) := by
    calc
      Q.condMeasure ν x =
          normalizeReference ((P.condMeasure ν x).restrict (Q.atom x)) := by
        rw [hrefine hxp, normalizeReference, Measure.restrict_apply_univ]
      _ = normalizeReference (((weighted univ)⁻¹ • weighted).restrict (Q.atom x)) := by
        rw [hx.2.2]
        rfl
      _ = normalizeReference (weighted.restrict (Q.atom x)) :=
        normalizeReference_restrict_smul weighted _ (ENNReal.inv_ne_zero.mpr hweightedfin)
          (ENNReal.inv_ne_top.mpr hweighted₀)
      _ = _ := by
        rw [hw₀]
        change normalizeReference (((m x).withDensity (backwardJacWeight e.symm φ x)).restrict
          (Q.atom x)) = _
        rw [restrict_withDensity hatom]
  change (Q.condMeasure ν x).map ((⇑e)^[n]) = _
  rw [hRestrict, map_normalizeReference_backwardJacWeight_iterate e hφ x w n hwJac hwSum,
    hwₙ, hnext]


/-- The ambient generating property supplies measurable detection of the
target Radon–Nikodym derivative. -/
theorem eq_of_canonical_reference (P : MeasurablePartition X) (e : X ≃ᵐ X)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hμ : MeasurePreserving e μ μ) (hbase : μ.map P.index = ν.map P.index)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hgen : (⨆ n : ℕ, MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance) = mX)
    {φ : X → ℝ} (hφ : Measurable φ) (m : X → Measure X)
    (h₀ : ∀ᵐ x ∂μ, let weighted := (m x).withDensity (backwardJacWeight e.symm φ x)
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ P.condMeasure ν x = normalizeReference weighted)
    (hpos : ∀ n : ℕ, ∀ᵐ x ∂μ,
      P.condMeasure ν x ((P.pullback (e.measurable.iterate n)).atom x) ≠ 0)
    (hJac : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ∃ w : ℕ → Measure X,
        w 0 = (m x).restrict ((P.pullback (e.measurable.iterate n)).atom x) ∧
        w n = m ((⇑e)^[n] x) ∧
        (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          w (i + 1)) ∧
        (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y))) :
    μ = ν := by
  refine eq_of_canonical_reference_of_rnDeriv P e hμν hμ hbase hmono ?_ hφ m h₀ hpos hJac
  rw [hgen]
  exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable

omit [StandardBorelSpace X] [Nonempty X] in
/-- Changing the base point of a Jacobian-weighted leaf volume multiplies
it by the Jacobian weight between the two base points. -/
theorem withDensity_backwardJacWeight_changeBase {g : X → X} (hg : Measurable g)
    {φ : X → ℝ} (hφ : Measurable φ) (m : Measure X) (b x : X)
    (hbx : Summable (backwardLogJacTerm g φ b x))
    (hx : ∀ᵐ y ∂m, Summable (backwardLogJacTerm g φ x y)) :
    m.withDensity (backwardJacWeight g φ b) =
      backwardJacWeight g φ b x • m.withDensity (backwardJacWeight g φ x) := by
  rw [← withDensity_smul _ (measurable_backwardJacWeight hg hφ x)]
  apply withDensity_congr_ae
  filter_upwards [hx] with y hy
  exact (backwardJacWeight_mul hbx hy).symm

set_option maxHeartbeats 1000000 in
/-- Conditional densities of an invariant measure with absolutely continuous
conditionals equal the normalized backward Jacobian weights on the atoms of
an increasing generating partition with coherent leaf volumes. -/
theorem ae_condMeasure_eq_normalizeReference_of_rnDeriv (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : MeasurePreserving e μ μ)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hgen : ∀ (ν : Measure X) [IsFiniteMeasure ν],
      AEStronglyMeasurable[⨆ n : ℕ, MeasurableSpace.comap
        ((P.pullback (e.measurable.iterate n)).index) inferInstance]
        (fun x => (μ.rnDeriv ν x).toReal) ν)
    {φ : X → ℝ} (hφ : Measurable φ) (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K]
    {base : (ℕ → Bool) → X} (hb : Measurable base) (x₀ : X)
    (hK : ∀ᵐ a ∂μ.map P.index,
      let weighted := (K a).withDensity (backwardJacWeight e.symm φ (base a))
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ ∀ᵐ y ∂K a, P.index y = a)
    (hAC : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ K (P.index x))
    (hSum : ∀ᵐ x ∂μ, Summable (backwardLogJacTerm e.symm φ (base (P.index x)) x) ∧
      ∀ᵐ y ∂K (P.index x), Summable (backwardLogJacTerm e.symm φ x y))
    (hpos : ∀ n : ℕ, ∀ᵐ x ∂μ, K (P.index x) ((P.pullback (e.measurable.iterate n)).atom x) ≠ 0)
    (hJac : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ∃ w : ℕ → Measure X,
        w 0 = (K (P.index x)).restrict ((P.pullback (e.measurable.iterate n)).atom x) ∧
        w n = K (P.index ((⇑e)^[n] x)) ∧
        (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          w (i + 1)) ∧
        (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y))) :
    ∀ᵐ x ∂μ, P.condMeasure μ x =
      normalizeReference ((K (P.index x)).withDensity (backwardJacWeight e.symm φ x)) := by
  obtain ⟨ν, hν, hμν, hm, hCond⟩ :=
    exists_backwardReferenceMeasure P μ K e.symm.measurable hφ hb x₀ hK hAC
  let m (x : X) := K (P.index x)
  have hCanon : ∀ᵐ x ∂μ, let weighted := (m x).withDensity (backwardJacWeight e.symm φ x)
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ P.condMeasure ν x = normalizeReference weighted := by
    filter_upwards [ae_of_ae_map P.measurable_index.aemeasurable hK, hSum, hCond] with x hx hs hc
    let weighted := (m x).withDensity (backwardJacWeight e.symm φ x)
    let c := backwardJacWeight e.symm φ (base (P.index x)) x
    have hscale : (m x).withDensity (backwardJacWeight e.symm φ (base (P.index x))) = c • weighted :=
      withDensity_backwardJacWeight_changeBase e.symm.measurable hφ (m x) _ x hs.1 hs.2
    have hc₀ : c ≠ 0 := backwardJacWeight_ne_zero _ _ _ _
    have hctop : c ≠ ∞ := backwardJacWeight_ne_top _ _ _ _
    have hx₀ : (c • weighted) univ ≠ 0 := hscale ▸ hx.1
    have hxtop : (c • weighted) univ ≠ ∞ := hscale ▸ hx.2.1
    change weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro he
      exact hx₀ (by rw [_root_.smul_apply, smul_eq_mul, he, mul_zero])
    · intro he
      exact hxtop (by rw [_root_.smul_apply, smul_eq_mul, he, ENNReal.mul_top hc₀])
    · change P.condMeasure ν x = normalizeReference weighted
      change P.condMeasure ν x = normalizeReference
        ((m x).withDensity (backwardJacWeight e.symm φ (base (P.index x)))) at hc
      rw [hc, hscale, normalizeReference_smul _ hc₀ hctop]
  have hRefPos : ∀ n : ℕ, ∀ᵐ x ∂μ,
      P.condMeasure ν x ((P.pullback (e.measurable.iterate n)).atom x) ≠ 0 := by
    intro n
    filter_upwards [hCanon, hpos n] with x hx hxp
    have hf := measurable_backwardJacWeight e.symm.measurable hφ x
    have hzero : ∀ᵐ y ∂m x, backwardJacWeight e.symm φ x y ≠ 0 :=
      Eventually.of_forall (backwardJacWeight_ne_zero e.symm φ x)
    have hac : m x ≪ P.condMeasure ν x := by
      rw [hx.2.2, normalizeReference]
      refine (withDensity_absolutelyContinuous' hf.aemeasurable hzero).trans ?_
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hx.2.1)
    exact fun hn => hxp (hac hn)
  have heq := eq_of_canonical_reference_of_rnDeriv P e hμν hμ hm hmono (hgen ν) hφ m hCanon hRefPos hJac
  subst ν
  exact hCanon.mono fun _ hx => hx.2.2


/-- Identify the conditionals when the increasing refinement generates the
ambient sigma-algebra. -/
theorem ae_condMeasure_eq_normalizeReference (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : MeasurePreserving e μ μ)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hgen : (⨆ n : ℕ, MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance) = mX)
    {φ : X → ℝ} (hφ : Measurable φ) (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K]
    {base : (ℕ → Bool) → X} (hb : Measurable base) (x₀ : X)
    (hK : ∀ᵐ a ∂μ.map P.index,
      let weighted := (K a).withDensity (backwardJacWeight e.symm φ (base a))
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ ∀ᵐ y ∂K a, P.index y = a)
    (hAC : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ K (P.index x))
    (hSum : ∀ᵐ x ∂μ, Summable (backwardLogJacTerm e.symm φ (base (P.index x)) x) ∧
      ∀ᵐ y ∂K (P.index x), Summable (backwardLogJacTerm e.symm φ x y))
    (hpos : ∀ n : ℕ, ∀ᵐ x ∂μ, K (P.index x) ((P.pullback (e.measurable.iterate n)).atom x) ≠ 0)
    (hJac : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ∃ w : ℕ → Measure X,
        w 0 = (K (P.index x)).restrict ((P.pullback (e.measurable.iterate n)).atom x) ∧
        w n = K (P.index ((⇑e)^[n] x)) ∧
        (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          w (i + 1)) ∧
        (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y))) :
    ∀ᵐ x ∂μ, P.condMeasure μ x =
      normalizeReference ((K (P.index x)).withDensity (backwardJacWeight e.symm φ x)) := by
  refine ae_condMeasure_eq_normalizeReference_of_rnDeriv P e μ hμ hmono ?_ hφ K hb x₀
    hK hAC hSum hpos hJac
  intro ν _
  rw [hgen]
  exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable

/-- Identify the conditionals when the forward refinement atoms shrink at
almost every target point. -/
theorem ae_condMeasure_eq_normalizeReference_of_ae_shrinking [MetricSpace X]
    (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : MeasurePreserving e μ μ)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hShrink : ∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ,
      (P.pullback (e.measurable.iterate n)).atom x ⊆ Metric.ball x ε)
    {φ : X → ℝ} (hφ : Measurable φ) (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K]
    {base : (ℕ → Bool) → X} (hb : Measurable base) (x₀ : X)
    (hK : ∀ᵐ a ∂μ.map P.index,
      let weighted := (K a).withDensity (backwardJacWeight e.symm φ (base a))
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ ∀ᵐ y ∂K a, P.index y = a)
    (hAC : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ K (P.index x))
    (hSum : ∀ᵐ x ∂μ, Summable (backwardLogJacTerm e.symm φ (base (P.index x)) x) ∧
      ∀ᵐ y ∂K (P.index x), Summable (backwardLogJacTerm e.symm φ x y))
    (hpos : ∀ n : ℕ, ∀ᵐ x ∂μ, K (P.index x) ((P.pullback (e.measurable.iterate n)).atom x) ≠ 0)
    (hJac : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ∃ w : ℕ → Measure X,
        w 0 = (K (P.index x)).restrict ((P.pullback (e.measurable.iterate n)).atom x) ∧
        w n = K (P.index ((⇑e)^[n] x)) ∧
        (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          w (i + 1)) ∧
        (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y))) :
    ∀ᵐ x ∂μ, P.condMeasure μ x =
      normalizeReference ((K (P.index x)).withDensity (backwardJacWeight e.symm φ x)) := by
  refine ae_condMeasure_eq_normalizeReference_of_rnDeriv P e μ hμ hmono ?_ hφ K hb x₀
    hK hAC hSum hpos hJac
  intro ν _
  exact aestronglyMeasurable_rnDeriv_of_ae_shrinking
    (fun n => P.pullback (e.measurable.iterate n)) hShrink

/-- A conditional given by the canonical density on a partition atom keeps
that density, up to normalization, after cutting the atom by a measurable set. -/
theorem ae_condMeasure_restrict_eq_normalizeReference (P : MeasurablePartition X)
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S)
    (g : X → X) (φ : X → ℝ) (m : X → Measure X)
    (h : ∀ᵐ x ∂μ, let weighted := (m x).withDensity (backwardJacWeight g φ x)
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ P.condMeasure μ x = normalizeReference weighted) :
    ∀ᵐ x ∂μ.restrict S, P.condMeasure (μ.restrict S) x =
      normalizeReference (((m x).restrict S).withDensity (backwardJacWeight g φ x)) := by
  have hsub : μ.restrict S ≪ μ := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [P.ae_condMeasure_restrict μ hS, hsub.ae_le h] with x hr hx
  let weighted := (m x).withDensity (backwardJacWeight g φ x)
  calc
    _ = normalizeReference ((P.condMeasure μ x).restrict S) := by
      rw [hr, normalizeReference, Measure.restrict_apply_univ]
    _ = normalizeReference (((weighted univ)⁻¹ • weighted).restrict S) := by
      rw [hx.2.2]; rfl
    _ = normalizeReference (weighted.restrict S) :=
      normalizeReference_restrict_smul _ S (ENNReal.inv_ne_zero.mpr hx.2.1)
        (ENNReal.inv_ne_top.mpr hx.1)
    _ = _ := by
      dsimp only [weighted]
      rw [restrict_withDensity hS]

/-- The normalized reference identity implies the pairwise product formula
for a representative of the conditional density on each partition atom. -/
theorem ae_condMeasure_has_backwardJacWeight_density (P : MeasurablePartition X)
    (μ : Measure X) [IsFiniteMeasure μ] {g : X → X} (hg : Measurable g)
    {φ : X → ℝ} (hφ : Measurable φ) (m : X → Measure X)
    (hCond : ∀ᵐ x ∂μ, P.condMeasure μ x =
      normalizeReference ((m x).withDensity (backwardJacWeight g φ x)))
    (hSum : ∀ᵐ x ∂μ, ∀ y ∈ P.atom x, ∀ z ∈ P.atom x,
      Summable (backwardLogJacTerm g φ y z)) :
    ∀ᵐ x ∂μ, ∃ ρ : X → ℝ≥0∞, P.condMeasure μ x = (m x).withDensity ρ ∧
      ∀ y ∈ P.atom x, ∀ z ∈ P.atom x, ρ y = backwardJacWeight g φ z y * ρ z := by
  filter_upwards [hCond, hSum] with x hc hs
  rw [hc]
  exact normalizeReference_backwardJacWeight_hasDensity hg hφ (m x) (P.atom x) x hs
    (P.mem_atom_self x)

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
