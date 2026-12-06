import RenormalisationCLT.Pesin.Defs.SRB
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Absolute continuity under disintegration along a partition

The measure-theoretic step used to pass from the Riemannian volume to an absolutely continuous
invariant measure. The geometry enters through the conditional measures of the reference measure.
-/

open MeasureTheory Filter Topology Bundle Set ProbabilityTheory
open scoped ProbabilityTheory
open scoped Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

namespace MeasurablePartition

variable {M : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]

/-- Absolute continuity of finite measures passes to their regular conditional measures
along the same measurable partition. -/
theorem ae_condMeasure_absolutelyContinuous (P : MeasurablePartition M)
    {μ ν : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) :
    ∀ᵐ x ∂μ, P.condMeasure μ x ≪ P.condMeasure ν x := by
  let graph := fun x : M => (P.index x, x)
  have hgraph : Measurable graph := P.measurable_index.prodMk measurable_id
  let jointμ := μ.map graph
  let jointν := ν.map graph
  have hJoint : jointμ ≪ jointν := h.map hgraph
  have hfst : jointμ.fst = μ.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  rw [← jointμ.disintegrate jointμ.condKernel, ← jointν.disintegrate jointν.condKernel] at hJoint
  have hcond := hJoint.kernel_of_compProd
  rw [hfst] at hcond
  exact ae_of_ae_map P.measurable_index.aemeasurable hcond

/-- Restricting the measure to a measurable union of atoms leaves its conditional measures
unchanged almost everywhere for the restricted measure. -/
theorem ae_condMeasure_restrict_preimage (P : MeasurablePartition M)
    (μ : Measure M) [IsFiniteMeasure μ] {s : Set (ℕ → Bool)} (hs : MeasurableSet s) :
    ∀ᵐ x ∂(μ.restrict (P.index ⁻¹' s)),
      P.condMeasure (μ.restrict (P.index ⁻¹' s)) x = P.condMeasure μ x := by
  let graph := fun x : M => (P.index x, x)
  have graph_meas : Measurable graph := P.measurable_index.prodMk measurable_id
  let joint := μ.map graph
  let μs := μ.restrict (P.index ⁻¹' s)
  let joint_s := μs.map graph
  have hfst : joint.fst = μ.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have hfst_s : joint_s.fst = μs.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have hrestrict : joint_s = joint.restrict (s ×ˢ univ) := by
    rw [Measure.restrict_map graph_meas (hs.prod MeasurableSet.univ)]
    have hpreimage : graph ⁻¹' (s ×ˢ univ) = P.index ⁻¹' s := by
      ext x
      simp [graph]
    rw [hpreimage]
  have hmarginal : joint_s.fst = joint.fst.restrict s := by
    rw [hfst_s, hfst, Measure.restrict_map P.measurable_index hs]
  have hcomp : joint_s.fst ⊗ₘ joint.condKernel = joint_s := by
    rw [hmarginal, hrestrict]
    ext t ht
    rw [Measure.compProd_apply ht, Measure.restrict_apply ht]
    have hdis := congrArg (fun ν : Measure ((ℕ → Bool) × M) => ν (t ∩ s ×ˢ univ))
      (joint.disintegrate joint.condKernel).symm
    change joint (t ∩ s ×ˢ univ) = (joint.fst ⊗ₘ joint.condKernel) (t ∩ s ×ˢ univ) at hdis
    rw [hdis, Measure.compProd_apply (ht.inter (hs.prod MeasurableSet.univ)), ← lintegral_indicator hs]
    congr 1
    funext a
    by_cases ha : a ∈ s
    · have hsec : Prod.mk a ⁻¹' (t ∩ s ×ˢ univ) = Prod.mk a ⁻¹' t := by
        ext b
        simp [ha]
      rw [Set.indicator_of_mem ha, hsec]
    · have hsec : Prod.mk a ⁻¹' (t ∩ s ×ˢ univ) = ∅ := by
        ext b
        simp [ha]
      rw [Set.indicator_of_notMem ha, hsec, measure_empty]
  have heq : joint_s.condKernel =ᵐ[joint_s.fst] joint.condKernel :=
    ProbabilityTheory.Kernel.ae_eq_of_compProd_eq
      ((joint_s.disintegrate joint_s.condKernel).trans hcomp.symm)
  rw [hfst_s] at heq
  exact ae_of_ae_map P.measurable_index.aemeasurable heq

/-- Verify a property of the conditional measures on a countable cover by measurable unions
of partition atoms. -/
theorem ae_condMeasure_of_countable_cover (P : MeasurablePartition M)
    (μ : Measure M) [IsFiniteMeasure μ] (s : ℕ → Set (ℕ → Bool))
    (hs : ∀ n, MeasurableSet (s n))
    (hcover : ∀ᵐ x ∂μ, ∃ n, P.index x ∈ s n)
    {Q : M → Measure M → Prop}
    (hlocal : ∀ n, ∀ᵐ x ∂(μ.restrict (P.index ⁻¹' s n)),
      Q x (P.condMeasure (μ.restrict (P.index ⁻¹' s n)) x)) :
    ∀ᵐ x ∂μ, Q x (P.condMeasure μ x) := by
  have h (n : ℕ) : ∀ᵐ x ∂μ, P.index x ∈ s n → Q x (P.condMeasure μ x) := by
    apply (ae_restrict_iff' (P.measurable_index (hs n))).mp
    filter_upwards [hlocal n, P.ae_condMeasure_restrict_preimage μ (hs n)] with x hx he
    exact he ▸ hx
  filter_upwards [ae_all_iff.mpr h, hcover] with x hx ⟨n, hn⟩
  exact hx n hn

end MeasurablePartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]

/-- Once the reference measure has absolutely continuous conditionals along the
chosen subordinate partition, the same partition proves the SRB condition for an absolutely continuous
invariant probability with a positive exponent. -/
theorem isSRB_of_absolutelyContinuous_reference {β : ℝ} {T : M ≃ₜ M}
    {μ ν : Measure M} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hpos : HasPositiveExponent I T μ) (L : M → ImmersedLeaf I M β) (P : MeasurablePartition M)
    (hsub : IsSubordinate I T μ L P) (hνcond : ∀ᵐ x ∂ν, P.condMeasure ν x ≪ (L x).volume) :
    IsSRB I β T μ := by
  have : Nonempty M := nonempty_of_isProbabilityMeasure μ
  refine ⟨hpos, L, P, hsub, ?_⟩
  filter_upwards [P.ae_condMeasure_absolutelyContinuous hμν, hμν.ae_le hνcond] with x hx hy
  exact hx.trans hy

/-- The reference measure can be restricted to a set of full measure for the invariant
probability. This allows the reference conditionals to be checked on the regular set. -/
theorem isSRB_of_absolutelyContinuous_restrict_reference {β : ℝ} {T : M ≃ₜ M}
    {μ ν : Measure M} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {R : Set M} (hR : ∀ᵐ x ∂μ, x ∈ R) (hpos : HasPositiveExponent I T μ)
    (L : M → ImmersedLeaf I M β) (P : MeasurablePartition M)
    (hsub : IsSubordinate I T μ L P)
    (hνcond : ∀ᵐ x ∂(ν.restrict R), P.condMeasure (ν.restrict R) x ≪ (L x).volume) :
    IsSRB I β T μ := by
  have h := hμν.restrict R
  rw [Measure.restrict_eq_self_of_ae_mem hR] at h
  exact isSRB_of_absolutelyContinuous_reference h hpos L P hsub hνcond

end RenormalisationCLT.Pesin
