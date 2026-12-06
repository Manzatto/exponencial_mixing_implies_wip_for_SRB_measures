import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityDynamics
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Martingale.Convergence

/-!
# Identifying invariant conditionals by backward refinement

A reference measure with absolutely continuous target measure can be reweighted
to have the right marginal at every refinement. On a generating filtration
these reweighted reference measures tend to the target measure uniformly on
measurable sets. If transporting the refined reference conditionals forward
recovers the original conditionals, this limit identifies them with the target
conditionals.

The geometric inputs are the generating property of the iterated partition
and the forward covariance of the reference conditionals. For unstable plaques
the latter uses the backward Jacobian weights.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

/-- Replace the marginal of the reference disintegration, keeping its conditional
measures along the partition. -/
def reweightPartition (P : MeasurablePartition X) (μ ν : Measure X) : Measure X :=
  ν.withDensity (((μ.map P.index).rnDeriv (ν.map P.index)) ∘ P.index)

theorem reweightPartition_apply (P : MeasurablePartition X) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) {S : Set X} (hS : MeasurableSet S) :
    P.reweightPartition μ ν S = ∫⁻ x, P.condMeasure ν x S ∂μ := by
  let g := fun x : X => (P.index x, x)
  have hg : Measurable g := P.measurable_index.prodMk measurable_id
  let joint := ν.map g
  let κ := joint.condKernel
  let r := (μ.map P.index).rnDeriv (ν.map P.index)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hmarg : joint.fst = ν.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have hμmarg : μ.map P.index = joint.fst.withDensity r := by
    rw [hmarg, Measure.withDensity_rnDeriv_eq _ _ (hμν.map P.measurable_index)]
  have hprod : (μ.map P.index) ⊗ₘ κ = joint.withDensity (r ∘ Prod.fst) := by
    rw [hμmarg, Measure.withDensity_compProd hr, joint.disintegrate κ]
    rfl
  calc
    P.reweightPartition μ ν S = joint.withDensity (r ∘ Prod.fst) (Set.univ ×ˢ S) := by
      change ν.withDensity (r ∘ P.index) S = _
      rw [withDensity_apply _ hS, withDensity_apply _ (MeasurableSet.univ.prod hS)]
      change (∫⁻ x in S, (r ∘ P.index) x ∂ν) =
        ∫⁻ ab, (r ∘ Prod.fst) ab ∂((ν.map g).restrict (Set.univ ×ˢ S))
      rw [Measure.restrict_map hg (MeasurableSet.univ.prod hS)]
      have hpre : g ⁻¹' (Set.univ ×ˢ S) = S := by
        ext x
        simp [g]
      rw [hpre, lintegral_map (hr.comp measurable_fst) hg]
      rfl
    _ = ∫⁻ a, κ a S ∂(μ.map P.index) := by
      rw [← hprod, Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ]
    _ = ∫⁻ x, P.condMeasure ν x S ∂μ :=
      lintegral_map (κ.measurable_coe hS) P.measurable_index

omit [StandardBorelSpace X] [Nonempty X] in
/-- If the reference already gives the correct marginal, reweighting leaves it unchanged. -/
theorem reweightPartition_eq_of_map_eq (P : MeasurablePartition X) (μ ν : Measure X)
    [IsFiniteMeasure ν] (h : μ.map P.index = ν.map P.index) :
    P.reweightPartition μ ν = ν := by
  unfold reweightPartition
  rw [h]
  calc
    _ = ν.withDensity 1 := by
      apply withDensity_congr_ae
      exact ae_of_ae_map P.measurable_index.aemeasurable (ν.map P.index).rnDeriv_self
    _ = ν := withDensity_one

omit [StandardBorelSpace X] [Nonempty X] in
/-- A uniform bound over all measurable sets for the error made by keeping the
reference conditionals and replacing their marginal. -/
theorem ofReal_abs_sub_reweightPartition_le (P : MeasurablePartition X) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {S : Set X} (hS : MeasurableSet S) :
    ENNReal.ofReal |(P.reweightPartition μ ν).real S - μ.real S| ≤
      eLpNorm (ν[(fun x => (μ.rnDeriv ν x).toReal) | MeasurableSpace.comap P.index inferInstance]
        - (fun x => (μ.rnDeriv ν x).toReal)) 1 ν := by
  let d (x : X) := (μ.rnDeriv ν x).toReal
  let r (x : X) := (μ.map P.index).rnDeriv (ν.map P.index) (P.index x)
  let r' (x : X) := (r x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).comp P.measurable_index
  have hrfin : ∀ᵐ x ∂ν, r x < ∞ :=
    ae_of_ae_map P.measurable_index.aemeasurable
      ((Measure.rnDeriv_ne_top (μ.map P.index) (ν.map P.index)).mono
        fun _ h => Ne.lt_top h)
  have hdr : Integrable d ν := Measure.integrable_toReal_rnDeriv
  have hrr : Integrable r' ν :=
    Measure.integrable_toReal_rnDeriv.comp_measurable P.measurable_index
  have hμS : μ.real S = ∫ x in S, d x ∂ν :=
    (Measure.setIntegral_toReal_rnDeriv hμν S).symm
  have hνS : (P.reweightPartition μ ν).real S = ∫ x in S, r' x ∂ν :=
    withDensity_real_apply_eq_integral hr.aemeasurable (hrfin.mono (fun _ h _ => h)) hS.nullMeasurableSet
  have heq : r' =ᵐ[ν]
      ν[d | MeasurableSpace.comap P.index inferInstance] :=
    toReal_rnDeriv_map hμν P.measurable_index
  have hLp :
      eLpNorm (r' - d) 1 ν = eLpNorm (ν[d | MeasurableSpace.comap P.index inferInstance] - d) 1 ν :=
    eLpNorm_congr_ae (heq.sub (EventuallyEq.rfl))
  rw [hνS, hμS, ← integral_sub hrr.integrableOn hdr.integrableOn]
  change ENNReal.ofReal |∫ x in S, (r' - d) x ∂ν| ≤ _
  rw [← Real.norm_eq_abs, ofReal_norm, ← hLp, eLpNorm_one_eq_lintegral_eNorm (hrr.sub hdr).aestronglyMeasurable]
  exact (eNorm_integral_le_lintegral_eNorm (μ := ν.restrict S) (r' - d)).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)

omit [Nonempty X] in
/-- A family of measurable partitions separating all points generates the
ambient Borel structure, by measurable embedding of the countable code. -/
theorem iSup_comap_index_eq_of_separates (P : ℕ → MeasurablePartition X)
    (h : ∀ x y, (∀ n, y ∈ (P n).atom x) → x = y) :
    (⨆ n : ℕ, MeasurableSpace.comap (P n).index inferInstance) = mX := by
  let code := fun x : X => fun n : ℕ => (P n).index x
  have hm : Measurable code := Measurable.of_eval (fun n => (P n).measurable_index)
  have hi : Injective code := by
    intro x y hxy
    apply h x y
    intro n
    exact (congrFun hxy n).symm
  rw [← MeasurableSpace.comap_process_pi (fun n : ℕ => (P n).index)]
  exact (hm.measurableEmbedding hi).comap_eq

omit [Nonempty X] in
/-- The joint code of shrinking partition atoms generates the ambient Borel
structure. The hypothesis is a pointwise intrinsic or ambient radius bound
expressed using the ambient metric. -/
theorem iSup_comap_index_eq_of_shrinking [MetricSpace X] (P : ℕ → MeasurablePartition X)
    (h : ∀ x ε, 0 < ε → ∃ n, (P n).atom x ⊆ Metric.ball x ε) :
    (⨆ n : ℕ, MeasurableSpace.comap (P n).index inferInstance) = mX := by
  apply iSup_comap_index_eq_of_separates P
  intro x y hxy
  by_contra hne
  obtain ⟨n, hn⟩ := h x (dist y x) (dist_pos.mpr (fun he => hne he.symm))
  exact (lt_irrefl (dist y x)) (hn (hxy n))

omit [StandardBorelSpace X] [Nonempty X] in
/-- Inclusion of the generated sigma-algebras allows recovery of the coarser
countable code by a measurable function of the finer code. -/
theorem exists_reindex_of_comap_le (P Q : MeasurablePartition X)
    (h : MeasurableSpace.comap P.index inferInstance ≤ MeasurableSpace.comap Q.index inferInstance) :
    ∃ r : (ℕ → Bool) → (ℕ → Bool), Measurable r ∧ ∀ x, r (Q.index x) = P.index x := by
  classical
  have hback (n : ℕ) : ∃ S : Set (ℕ → Bool), MeasurableSet S ∧
      Q.index ⁻¹' S = {x | P.index x n = true} := by
    apply h
    let t : Set Bool := {true}
    let e : (ℕ → Bool) → Bool := fun b => b n
    have ht : MeasurableSet t := MeasurableSet.singleton true
    have he : Measurable e := measurable_pi_apply n
    exact ⟨e ⁻¹' t, he ht, rfl⟩
  choose S hS hπ using hback
  let r (b : ℕ → Bool) (n : ℕ) := decide (b ∈ S n)
  refine ⟨r, Measurable.of_eval ?_, ?_⟩
  · intro n
    have hfun : (fun b => r b n) = (S n).piecewise (fun _ => true) (fun _ => false) := by
      funext b
      by_cases hb : b ∈ S n <;> simp [r, Set.piecewise, hb]
    rw [hfun]
    exact measurable_const.piecewise (hS n) measurable_const
  · intro x
    funext n
    have he : Q.index x ∈ S n ↔ P.index x n = true := by
      change x ∈ Q.index ⁻¹' S n ↔ _
      rw [hπ n]
      rfl
    change decide (Q.index x ∈ S n) = P.index x n
    cases hx : P.index x n <;> simp_all only [Bool.false_eq_true, iff_false, decide_false, decide_true]

/-- The reference measure equals the target when refined reference conditionals
transport to the original conditionals and the increasing sigma-algebras
detect the Radon–Nikodym derivative of the target. -/
theorem eq_of_refinement_of_aestronglyMeasurable_rnDeriv
    (P : MeasurablePartition X) (e : X ≃ᵐ X)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hμ : MeasurePreserving e μ μ) (hbase : μ.map P.index = ν.map P.index)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hRN : AEStronglyMeasurable[⨆ n : ℕ, MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance]
      (fun x => (μ.rnDeriv ν x).toReal) ν)
    (hcov : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ((P.pullback (e.measurable.iterate n)).condMeasure ν x).map ((⇑e)^[n]) =
        P.condMeasure ν ((⇑e)^[n] x)) :
    μ = ν := by
  let Q : ℕ → MeasurablePartition X := fun n => P.pullback (e.measurable.iterate n)
  let ℱ : Filtration ℕ mX :=
    ⟨fun n => MeasurableSpace.comap (Q n).index inferInstance, hmono,
      fun n => (Q n).measurable_index.comap_le⟩
  let d (x : X) := (μ.rnDeriv ν x).toReal
  have hd : Integrable d ν := Measure.integrable_toReal_rnDeriv
  change AEStronglyMeasurable[⨆ n, ℱ n] d ν at hRN
  let d' := hRN.mk d
  have hd' : Integrable d' ν := hd.congr hRN.ae_eq_mk
  have hlim : Tendsto (fun n => eLpNorm (ν[d | ℱ n] - d) 1 ν) atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (ν[d | ℱ n] - d) 1 ν = eLpNorm (ν[d' | ℱ n] - d') 1 ν :=
      eLpNorm_congr_ae ((condExp_congr_ae hRN.ae_eq_mk).sub hRN.ae_eq_mk)
    simp_rw [heq]
    exact hd'.tendsto_eLpNorm_condExp hRN.stronglyMeasurable_mk
  ext S hS
  have hval (n : ℕ) : (Q n).reweightPartition μ ν (((⇑e)^[n]) ⁻¹' S) = ν S := by
    have hn := hμ.iterate n
    have hm := e.measurable.iterate n
    calc
      _ = ∫⁻ x, (Q n).condMeasure ν x (((⇑e)^[n]) ⁻¹' S) ∂μ :=
        reweightPartition_apply (Q n) hμν (hm hS)
      _ = ∫⁻ x, P.condMeasure ν (((⇑e)^[n]) x) S ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hcov n] with x hx
        calc
          (Q n).condMeasure ν x (((⇑e)^[n]) ⁻¹' S) =
              ((Q n).condMeasure ν x).map ((⇑e)^[n]) S := (Measure.map_apply hm hS).symm
          _ = P.condMeasure ν (((⇑e)^[n]) x) S := by rw [hx]
      _ = ∫⁻ x, P.condMeasure ν x S ∂μ := by
        have hsm : Measurable (fun y => P.condMeasure ν y S) :=
          ((Measure.condKernel (ν.map fun y => (P.index y, y))).measurable_coe hS).comp
            P.measurable_index
        have he := (lintegral_map (μ := μ) hsm hm).symm
        rw [hn.map_eq] at he
        exact he
      _ = P.reweightPartition μ ν S := (P.reweightPartition_apply hμν hS).symm
      _ = ν S := congrArg (fun m : Measure X => m S) (P.reweightPartition_eq_of_map_eq μ ν hbase)
  have hle (n : ℕ) : ENNReal.ofReal |ν.real S - μ.real S| ≤ eLpNorm (ν[d | ℱ n] - d) 1 ν := by
    have h := (Q n).ofReal_abs_sub_reweightPartition_le hμν ((e.measurable.iterate n) hS)
    rw [measureReal_def, hval n, measureReal_def,
      (hμ.iterate n).measure_preimage hS.nullMeasurableSet] at h
    exact h
  have hz : ENNReal.ofReal |ν.real S - μ.real S| ≤ 0 := ge_of_tendsto' hlim hle
  have hr : ν.real S = μ.real S := by
    apply sub_eq_zero.mp
    exact abs_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp (le_antisymm hz bot_le)).antisymm (abs_nonneg _))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ S) (measure_ne_top ν S)).mp hr.symm

/-- The reference measure equals the target when the refined conditionals are
transported back to the original conditionals and the refinement generates
the ambient sigma-algebra. -/
theorem eq_of_generating_refinement (P : MeasurablePartition X) (e : X ≃ᵐ X)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hμ : MeasurePreserving e μ μ) (hbase : μ.map P.index = ν.map P.index)
    (hmono : Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance))
    (hgen : (⨆ n : ℕ, MeasurableSpace.comap
      ((P.pullback (e.measurable.iterate n)).index) inferInstance) = mX)
    (hcov : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ((P.pullback (e.measurable.iterate n)).condMeasure ν x).map ((⇑e)^[n]) =
        P.condMeasure ν ((⇑e)^[n] x)) :
    μ = ν := by
  refine P.eq_of_refinement_of_aestronglyMeasurable_rnDeriv e hμν hμ hbase hmono ?_ hcov
  rw [hgen]
  exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable

end RenormalisationCLT.Pesin.MeasurablePartition
