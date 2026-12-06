import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityDynamicAC
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityJoinIdentification
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityForwardExhaustion
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityTransportedAtom
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityTransportedCocycle

/-! Identify all dynamically enlarged unstable conditionals from the seed. -/

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory ProbabilityTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsFiniteMeasure μ]
  {du ds : ℕ} {lam δ γ κ τ β : ℝ}

set_option maxHeartbeats 1000000 in
/-- The SRB condition, the geometric logarithm, and the bound on backward
distortion identify the conditionals on every forward translate of the
increasing partition. Every such atom lies in a transported seed plaque. -/
theorem ae_referenceFormula_of_transported_seed
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (P : MeasurablePartition M) (hμ : MeasurePreserving T μ μ) (hSRB : IsSRB I β T.toHomeomorph μ)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hAssemble : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      IsUnstableLeaf I M T.toHomeomorph x L ∧
      ∀ u, ∃ U ∈ 𝓝 u, ∃ K q : ℝ, γ - δ < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑T.toHomeomorph.symm)^[n] (L.param v)) ((⇑T.toHomeomorph.symm)^[n] (L.param u)) ≤
          K * Real.exp (-(q * n)))
    (hPair : ∀ x ∈ C.reg, ∀ y ∈ C.localUnstable x (C.rad x),
      ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    (hPar : ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds, ContDiff ℝ 1 η ∧ LipschitzWith 1 η ∧
      ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    {φ : M → ℝ} (hφ : Measurable φ) (Z : Set M) (hZ : ∀ x, T x ∈ Z ↔ x ∈ Z)
    (hRead : ∀ (f : Eu du → M) (u : Eu du), f u ∈ Z →
      MDifferentiableAt 𝓘(ℝ, Eu du) I f u → Injective (mfderiv 𝓘(ℝ, Eu du) I f u) →
      HasLocalBackwardBound T.toHomeomorph κ f u →
      φ (f u) = Real.log (plaqueTransportJacobian I I f T u))
    {K₀ ζ L : ℝ} (hζ : 0 < ζ) (hL : 0 ≤ L) (hGlobal : ∀ x, |φ x| ≤ L)
    (hHol : ∀ z ∈ C.pesinSet τ, ∀ x ∈ C.localUnstable z (C.rad z) ∩ Z,
      ∀ y ∈ C.localUnstable z (C.rad z) ∩ Z, ∀ n : ℕ,
        |backwardLogJacTerm T.toHomeomorph.symm φ x y n| ≤ K₀ * Real.exp (-ζ * n))
    (V : Kernel (ℕ → Bool) M) [IsSFiniteKernel V] {base : (ℕ → Bool) → M} (hb : Measurable base)
    (hAtoms : let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ∀ᵐ x ∂μ, J.atom x ⊆ globalUnstable T.toHomeomorph x ∧
        ∃ r > 0, C.localUnstable x r ⊆ J.atom x)
    (hShrink : let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ, ((⇑T)^[n]) ⁻¹' J.atom ((⇑T)^[n] x) ⊆ ball x ε)
    (hKernel : let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ∀ᵐ x ∂μ, V (J.index x) = (μH[(du : ℝ)] : Measure M).restrict (J.atom x))
    (hBase : let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ∀ᵐ x ∂μ, ∃ k : ℕ, ∃ z ∈ C.pesinSet τ,
        C.localUnstable z (C.rad z) ⊆ Z ∧
        J.atom x ⊆ (⇑T)^[k] '' C.localUnstable z (C.rad z) ∧
        base (J.index x) ∈ (⇑T)^[k] '' C.localUnstable z (C.rad z))
    (hCover : let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ∀ i : ℕ, ∀ᵐ x ∂μ, ∃ k : ℕ, ∃ z ∈ C.pesinSet τ,
        C.localUnstable z (C.rad z) ⊆ Z ∧
        (J.pullback (T.toHomeomorph.toMeasurableEquiv.symm.measurable.iterate i)).atom x ⊆
          (⇑T)^[k] '' C.localUnstable z (C.rad z)) :
    let e := T.toHomeomorph.toMeasurableEquiv
    let J := P.backwardJoin e
    ∀ n : ℕ, let R := J.pullback (e.symm.measurable.iterate n)
      ∀ᵐ x ∂μ,
        let m := ((μH[(du : ℝ)] : Measure M).restrict (R.atom x)).withDensity (backwardJacWeight e.symm φ x)
        m univ ≠ 0 ∧ m univ ≠ ⊤ ∧ R.condMeasure μ x = normalizeReference m := by
  let e := T.toHomeomorph.toMeasurableEquiv
  let J := P.backwardJoin e
  let vol := (μH[(du : ℝ)] : Measure M)
  let R (i : ℕ) := J.pullback (e.symm.measurable.iterate i)
  have hμ' : MeasurePreserving e μ μ := hμ
  have hAbs : ∀ᵐ x ∂μ, J.condMeasure μ x ≪ vol :=
    (ae_condMeasure_absolutelyContinuous_of_localUnstable_atoms (I := I)
      C J hμ hSRB hAtoms hδ hGap hRate hBack hAssemble).mono fun _ hx =>
        hx.trans Measure.restrict_le_self.absolutelyContinuous
  have hPos (n : ℕ) : ∀ᵐ x ∂μ,
      (vol.restrict (J.atom x)) ((J.pullback (e.measurable.iterate n)).atom x) ≠ 0 := by
    have hP := ae_condMeasure_inter_pullback_atom_pos_of_localUnstable_atoms (I := I)
      C J J hμ (hAtoms.mono fun _ hx => hx.1) (hAtoms.mono fun _ hx => hx.2)
      hδ hGap hRate hBack hAssemble n
    filter_upwards [hAbs, hP] with x hx hp
    have hMeas : MeasurableSet ((J.pullback (e.measurable.iterate n)).atom x) :=
      measurableSet_eq_fun (J.pullback (e.measurable.iterate n)).measurable_index measurable_const
    rw [Measure.restrict_apply hMeas, inter_comm]
    exact fun hn => hp.ne' (hx hn)
  have hInvariant (k : ℕ) (x : M) (hx : x ∈ Z) : (⇑T)^[k] x ∈ Z := by
    induction k with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hZ _).mpr ih
  have hTransport (i : ℕ) : ∀ᵐ x ∂μ, vol ((R i).atom x) < ⊤ ∧
      ((vol.restrict ((R i).atom x)).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
        vol.restrict (e '' (R i).atom x) := by
    filter_upwards [hCover i] with x hx
    obtain ⟨k, z, hz, hZz, hSub⟩ := hx
    obtain ⟨η, hη, hηLip, hηG⟩ := hPar z hz.1
    exact transported_localUnstable_volume_and_jacobian C hAffine hz.1 hη hηLip hηG
      (hNorm z hz.1) (hPair z hz.1) hφ hRead k
      (by rintro _ ⟨y, hy, rfl⟩; exact hInvariant k _ (hZz hy))
      (measurableSet_eq_fun (R i).measurable_index measurable_const) hSub
  have hSummable (z : M) (hz : z ∈ C.pesinSet τ)
      (hZz : C.localUnstable z (C.rad z) ⊆ Z)
      (k : ℕ) (x y : M) (hx : x ∈ (⇑T)^[k] '' C.localUnstable z (C.rad z))
      (hy : y ∈ (⇑T)^[k] '' C.localUnstable z (C.rad z)) :
      Summable (backwardLogJacTerm e.symm φ x y) := by
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    apply summable_backwardLogJacTerm_iterate_of_summable e φ x y k
    exact (backwardJacWeight_comparison (g := ⇑e.symm) (φ := φ) (x := x) (y := y)
      (K := K₀) (D := 1) hζ (fun n => by
        change |backwardLogJacTerm T.toHomeomorph.symm φ x y n| ≤ _
        rw [mul_one]
        exact hHol z hz x ⟨hx, hZz hx⟩ y ⟨hy, hZz hy⟩ n)).1
  have hSumR (i : ℕ) : ∀ᵐ x ∂μ, ∀ᵐ y ∂(vol.restrict ((R i).atom x)),
      Summable (backwardLogJacTerm e.symm φ x y) := by
    filter_upwards [hCover i] with x hx
    obtain ⟨k, z, hz, hZz, hSub⟩ := hx
    have hm : MeasurableSet ((R i).atom x) :=
      measurableSet_eq_fun (R i).measurable_index measurable_const
    exact (ae_restrict_mem hm).mono fun y hy =>
      hSummable z hz hZz k x y (hSub ((R i).mem_atom_self _)) (hSub hy)
  have hSum : ∀ᵐ x ∂μ, Summable (backwardLogJacTerm e.symm φ (base (J.index x)) x) ∧
      ∀ y ∈ J.atom x, Summable (backwardLogJacTerm e.symm φ x y) := by
    filter_upwards [hBase] with x hx
    obtain ⟨k, z, hz, hZz, hSub, hB⟩ := hx
    have hX := hSub (J.mem_atom_self x)
    exact ⟨hSummable z hz hZz k _ _ hB hX, fun y hy => hSummable z hz hZz k _ _ hX (hSub hy)⟩
  have hBound : ∀ᵐ x ∂μ, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ y ∈ J.atom x,
      backwardJacWeight e.symm φ (base (J.index x)) y ≤ B := by
    filter_upwards [hBase] with x hx
    obtain ⟨k, z, hz, hZz, hSub, hB⟩ := hx
    obtain ⟨B, hBfin, hBx⟩ := exists_upper_backwardJacWeight_image_of_decay e φ k hL hζ hGlobal
      (S := C.localUnstable z (C.rad z))
      (fun x hx y hy n => hHol z hz x ⟨hx, hZz hx⟩ y ⟨hy, hZz hy⟩ n)
    exact ⟨B, hBfin, fun y hy => hBx _ hB _ (hSub hy)⟩
  have hMass : ∀ᵐ x ∂μ, vol (J.atom x) ≠ 0 ∧ vol (J.atom x) ≠ ⊤ := by
    filter_upwards [hPos 0, hTransport 0] with x hx ht
    have hMeas : MeasurableSet ((J.pullback (e.measurable.iterate 0)).atom x) :=
      measurableSet_eq_fun (J.pullback (e.measurable.iterate 0)).measurable_index measurable_const
    rw [Measure.restrict_apply hMeas] at hx
    exact ⟨fun he => hx (measure_mono_null inter_subset_right he), ht.1.ne⟩
  have hJac (i : ℕ) := (hTransport i).mono fun _ hx => hx.2
  have hId := P.ae_condMeasure_eq_normalizeReference_of_backwardJoin e μ hμ' vol hφ V hb
    (Classical.choice inferInstance) hShrink hKernel hAbs hMass hBound hSum hPos (hJac 0)
  exact P.ae_condMeasure_backwardJoin_pullback_symm e μ hμ' vol hφ hId hJac hSumR

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
