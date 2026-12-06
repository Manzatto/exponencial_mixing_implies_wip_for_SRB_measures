import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIdentification
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityLocalLeafTopology
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySubordinateTransfer

/-! Transfer the SRB condition to the increasing partition built from local plaques. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped Manifold MeasureTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  [StandardBorelSpace M] [Nonempty M] [CompactSpace M] [ConnectedSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {du ds : ℕ} {lam δ γ β : ℝ}

include hRiem in
/-- The forward pullbacks of a partition with local unstable neighborhoods
cut positive mass from almost every conditional of a partition carried by
global unstable leaves. -/
theorem ae_condMeasure_inter_pullback_atom_pos_of_localUnstable_atoms
    (C : LyapunovCharts T μ lam δ du ds) (P Q : MeasurablePartition M)
    (hμ : MeasurePreserving T μ μ)
    (hP : ∀ᵐ x ∂μ, P.atom x ⊆ globalUnstable T x)
    (hQ : ∀ᵐ x ∂μ, ∃ r > 0, C.localUnstable x r ⊆ Q.atom x)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hAssemble : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      IsUnstableLeaf I M T x L ∧
      ∀ u, ∃ U ∈ 𝓝 u, ∃ K q : ℝ, γ - δ < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑T.symm)^[n] (L.param v)) ((⇑T.symm)^[n] (L.param u)) ≤
          K * Real.exp (-(q * n))) (j : ℕ) :
    ∀ᵐ x ∂μ, 0 < P.condMeasure μ x
      (P.atom x ∩ (Q.pullback (T.continuous.measurable.iterate j)).atom x) := by
  have hReg : ∀ᵐ x ∂μ, x ∈ C.reg := ae_iff.mpr C.measure_reg_compl
  have hRegAtom : ∀ᵐ x ∂μ, (⇑T)^[j] x ∈ C.reg ∧
      ∃ r > 0, C.localUnstable ((⇑T)^[j] x) r ⊆ Q.atom ((⇑T)^[j] x) :=
    (hμ.iterate j).quasiMeasurePreserving.ae (hReg.and hQ)
  apply P.ae_condMeasure_inter_atom_pos_of_ae_param_nhds (V := Eu du) _ μ
  filter_upwards [hP, hAssemble, P.ae_condMeasure_mem_atom μ, P.ae_ae_condMeasure_of_ae μ hRegAtom]
    with x hx hAssembled hSupp hLocal
  obtain ⟨Lx, hDim, hLeaf, hUniform⟩ := hAssembled
  subst du
  have hCont : Continuous Lx.param := Lx.holder.contMDiff.continuous
  have hEmb : MeasurableEmbedding Lx.param := hCont.measurableEmbedding Lx.injective
  refine ⟨Lx.param, hEmb, hSupp.mono (fun y hy => hLeaf.2.symm ▸ hx hy), ?_⟩
  obtain ⟨Z, hZsub, hZ, hZnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hLocal)
  have hPull : ∀ᵐ u ∂((P.condMeasure μ x).comap Lx.param), Lx.param u ∉ Z := by
    rw [ae_iff, show {u | ¬Lx.param u ∉ Z} = Lx.param ⁻¹' Z by ext u; simp]
    rw [Measure.comap_preimage Lx.param _ hEmb.injective hEmb.measurable
      (fun _ hs => (hEmb.measurableSet_image.mpr hs).nullMeasurableSet) hZ]
    exact measure_mono_null inter_subset_left hZnull
  filter_upwards [hPull] with u hu
  let f : Eu Lx.dim → M := (⇑T)^[j] ∘ Lx.param
  have hLoc : f u ∈ C.reg ∧ ∃ r > 0, C.localUnstable (f u) r ⊆ Q.atom (f u) := by
    by_contra hn
    exact hu (hZsub hn)
  obtain ⟨r, hr, hrSub⟩ := hLoc.2
  obtain ⟨U, hU, K, q, hq, hTail⟩ := hUniform u
  have hNear := preimage_localUnstable_mem_nhds_of_locally_uniform_backward (I := I)
    C hδ hGap hRate hBack ((T.continuous.iterate j).comp hCont).continuousAt hLoc.1 hU hq
    (eventually_locally_uniform_backward_forward_iterate hTail j) hr
  exact mem_of_superset hNear (preimage_mono hrSub)

include hRiem in
/-- The conditional measures of an SRB measure are absolutely continuous on
a partition whose atoms lie in single unstable leaves and contain local
unstable discs almost everywhere. The assembled global parametrizations
are used to identify those local discs as intrinsic neighborhoods. -/
theorem ae_condMeasure_absolutelyContinuous_of_localUnstable_atoms
    (C : LyapunovCharts T μ lam δ du ds) (Q : MeasurablePartition M)
    (hμ : MeasurePreserving T μ μ) (hSRB : IsSRB I β T μ)
    (hAtoms : ∀ᵐ x ∂μ, Q.atom x ⊆ globalUnstable T x ∧
      ∃ r > 0, C.localUnstable x r ⊆ Q.atom x)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hAssemble : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      IsUnstableLeaf I M T x L ∧
      ∀ u, ∃ U ∈ 𝓝 u, ∃ K q : ℝ, γ - δ < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑T.symm)^[n] (L.param v)) ((⇑T.symm)^[n] (L.param u)) ≤
          K * Real.exp (-(q * n))) :
    ∀ᵐ x ∂μ, Q.condMeasure μ x ≪ (μH[(du : ℝ)]).restrict (globalUnstable T x) := by
  obtain ⟨_, L, P, hP, hAC⟩ := hSRB
  have hPos : ∀ᵐ x ∂μ, 0 < P.condMeasure μ x (P.atom x ∩ Q.atom x) := by
    have h := ae_condMeasure_inter_pullback_atom_pos_of_localUnstable_atoms (I := I)
      C P Q hμ (hP.mono fun _ hx => hx.2.1) (hAtoms.mono fun _ hx => hx.2)
      hδ hGap hRate hBack hAssemble 0
    filter_upwards [h] with x hx
    exact hx
  have hLeaf := hP.mono fun _ hx => hx.1
  have hVol : ∀ᵐ x ∂μ, ∀ᵐ y ∂(Q.condMeasure μ x), (L y).volume = (L x).volume := by
    filter_upwards [hAtoms, hLeaf, Q.ae_ae_condMeasure_of_ae μ hLeaf, Q.ae_condMeasure_mem_atom μ]
      with x hx hxL hLeaves hSupp
    filter_upwards [hLeaves, hSupp] with y hyL hy
    apply immersedLeaf_volume_eq_of_range_eq
    rw [hyL.2, hxL.2, globalUnstable_eq_of_mem (hx.1 hy)]
  have h := P.ae_condMeasure_absolutelyContinuous_of_commonRefinement Q μ
    (fun x => (L x).volume) hAC hPos hVol
  filter_upwards [h, hLeaf, hAssemble] with x hx hxL hAssembled
  obtain ⟨Lx, hDim, hRange, _⟩ := hAssembled
  have hEq := immersedLeaf_volume_eq_of_range_eq (L x) Lx (hxL.2.trans hRange.2.symm)
  have hEq' : Lx.volume = (μH[(du : ℝ)]).restrict (globalUnstable T x) := by
    rw [ImmersedLeaf.volume, hRange.2, hDim]
  rwa [hEq.trans hEq'] at hx

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
