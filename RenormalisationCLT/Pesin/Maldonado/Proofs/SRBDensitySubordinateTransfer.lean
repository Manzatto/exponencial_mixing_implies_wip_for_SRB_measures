import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityACTransfer
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityLeafDimension
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySubatomMass

/-! Transfer of absolute continuity between unstable subordinate partitions. -/

open Bundle Filter Manifold MeasureTheory Set
open scoped MeasureTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  [StandardBorelSpace M] [Nonempty M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ]

/-- For a subordinate partition, unstable volumes are constant almost
everywhere along almost every conditional. The leaf parameters may depend
on the base point. -/
theorem ae_ae_immersedLeaf_volume_eq_of_subordinate {β β' : ℝ}
    {L : M → ImmersedLeaf I M β} {L' : M → ImmersedLeaf I M β'}
    {Q : MeasurablePartition M} (hQ : IsSubordinate I T μ L' Q)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T x (L x)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(Q.condMeasure μ x), (L y).volume = (L x).volume := by
  filter_upwards [hQ, hL, Q.ae_ae_condMeasure_of_ae μ hL, Q.ae_condMeasure_mem_atom μ]
    with x hx hxL hLeaf hSupp
  filter_upwards [hLeaf, hSupp] with y hyL hy
  apply immersedLeaf_volume_eq_of_range_eq
  rw [hyL.2, hxL.2, globalUnstable_eq_of_mem (hx.2.1 hy)]

/-- Transfer absolute continuity to a second subordinate partition when
its intersection with the first has positive conditional mass. -/
theorem ae_condMeasure_absolutelyContinuous_of_subordinate_of_pos {β β' : ℝ}
    {L : M → ImmersedLeaf I M β} {L' : M → ImmersedLeaf I M β'}
    {P Q : MeasurablePartition M}
    (hP : IsSubordinate I T μ L P) (hQ : IsSubordinate I T μ L' Q)
    (hAC : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume)
    (hPos : ∀ᵐ x ∂μ, 0 < P.condMeasure μ x (P.atom x ∩ Q.atom x)) :
    ∀ᵐ x ∂μ, Q.condMeasure μ x ≪ (L' x).volume := by
  have hLeaf := hP.mono fun _ h => h.1
  have hVol := ae_ae_immersedLeaf_volume_eq_of_subordinate hQ hLeaf
  have h := P.ae_condMeasure_absolutelyContinuous_of_commonRefinement Q μ
    (fun x => (L x).volume) hAC hPos hVol
  filter_upwards [h, hP, hQ] with x hx hPx hQx
  have hEq : (L x).volume = (L' x).volume :=
    immersedLeaf_volume_eq_of_range_eq _ _ (hPx.1.2.trans hQx.1.2.symm)
  rwa [hEq] at hx

/-- Transfer the SRB absolute continuity from the partition that witnesses
it to a different subordinate partition using its leafwise neighborhoods. -/
theorem ae_condMeasure_absolutelyContinuous_of_subordinate_of_param_nhds {β β' : ℝ}
    {V : Type*} [TopologicalSpace V] [HereditarilyLindelofSpace V] [MeasurableSpace V]
    {L : M → ImmersedLeaf I M β} {L' : M → ImmersedLeaf I M β'}
    {P Q : MeasurablePartition M}
    (hP : IsSubordinate I T μ L P) (hQ : IsSubordinate I T μ L' Q)
    (hAC : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume)
    (hParam : ∀ᵐ x ∂μ, ∃ f : V → M, MeasurableEmbedding f ∧
      (∀ᵐ y ∂(P.condMeasure μ x), y ∈ range f) ∧
      ∀ᵐ v ∂((P.condMeasure μ x).comap f), f ⁻¹' (Q.atom (f v)) ∈ 𝓝 v) :
    ∀ᵐ x ∂μ, Q.condMeasure μ x ≪ (L' x).volume :=
  ae_condMeasure_absolutelyContinuous_of_subordinate_of_pos hP hQ hAC
    (P.ae_condMeasure_inter_atom_pos_of_ae_param_nhds Q μ hParam)

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
