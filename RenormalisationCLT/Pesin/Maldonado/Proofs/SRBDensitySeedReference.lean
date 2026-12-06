import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPositiveSeed
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedAssembly
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityDynamicFormula

/-! A positive good box supplies the dynamic reference measure on unstable leaves. -/

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory ProbabilityTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M]
  [SecondCountableTopology M] [Nonempty M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ]
  {du ds : ℕ} {lam δ γ κ β : ℝ}

set_option maxHeartbeats 1500000 in
/-- The geometric and measure-theoretic constructions on a positive seed
give normalized reference measures on the exhausting dynamic partition. -/
theorem exists_referenceFormula_of_positiveSRBSeed
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (S : PositiveSRBSeed C)
    (herg : Ergodic T μ) (hSRB : IsSRB I β T.toHomeomorph μ)
    (hAffine : HasAffineCharts (I := I) C)
    (hδ : 0 < δ) (hGap : 4 * δ < γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hκ : γ - δ < κ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hMap : ∀ x ∈ C.reg, ∀ q ≤ C.rad x, ∀ n : ℕ,
      (⇑T.toHomeomorph.symm)^[n] '' C.localUnstable x q ⊆
        C.localUnstable ((⇑T.toHomeomorph.symm)^[n] x) (Real.exp (-κ * n) * q))
    (hPair : ∀ x ∈ C.reg, ∀ y ∈ C.localUnstable x (C.rad x),
      ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hPar : ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds, ContDiff ℝ 1 η ∧ LipschitzWith 1 η ∧
      ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hAssemble : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      IsUnstableLeaf I M T.toHomeomorph x L ∧
      ∀ u, ∃ U ∈ 𝓝 u, ∃ K q : ℝ, γ - δ < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑T.toHomeomorph.symm)^[n] (L.param v)) ((⇑T.toHomeomorph.symm)^[n] (L.param u)) ≤
          K * Real.exp (-(q * n)))
    (hDecay : ∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T.toHomeomorph x, ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop,
      dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] x) ≤
        D * Real.exp (-(γ - δ) * n))
    (hβ : 0 < β)
    (hDistortion : ∀ (φ : M → ℝ) (Z : Set M), (∀ x, T x ∈ Z ↔ x ∈ Z) →
      (∀ x ∈ C.reg, ∀ η : Eu du → Eu ds, ContDiff ℝ 1 η →
        C.chartUnstable x = {p | p.2 = η p.1} →
        ∀ a, (a, η a) ∈ ball 0 (C.rad x) → C.chart x (a, η a) ∈ Z →
          φ (C.chart x (a, η a)) =
            Real.log (plaqueTransportJacobian I I (fun u : Eu du => C.chart x (u, η u)) T a)) →
      ∃ ζ > 0, ∀ τ > 0, ∃ K ≥ (0 : ℝ), ∀ x ∈ C.pesinSet τ,
        ∀ y ∈ C.localUnstable x (C.rad x) ∩ Z, ∀ z ∈ C.localUnstable x (C.rad x) ∩ Z, ∀ n : ℕ,
          |φ ((⇑T.toHomeomorph.symm)^[n + 1] y) - φ ((⇑T.toHomeomorph.symm)^[n + 1] z)| ≤
            K * Real.exp (-ζ * n) * dist y z ^ β) :
    ∃ (φ : M → ℝ) (Z : Set M) (P : MeasurablePartition M),
      let e := T.toHomeomorph.toMeasurableEquiv
      let J := P.backwardJoin e
      let R (n : ℕ) := J.pullback (e.symm.measurable.iterate n)
      Measurable φ ∧ MeasurableSet Z ∧ μ Zᶜ = 0 ∧ (∀ x, T x ∈ Z ↔ x ∈ Z) ∧
      (∀ x ∈ Z, globalUnstable T.toHomeomorph x ⊆ Z) ∧
      (∀ x ∈ C.reg, ∀ η : Eu du → Eu ds, ContDiff ℝ 1 η →
        C.chartUnstable x = {p | p.2 = η p.1} →
        ∀ a, (a, η a) ∈ ball 0 (C.rad x) → C.chart x (a, η a) ∈ Z →
          φ (C.chart x (a, η a)) =
            Real.log (plaqueTransportJacobian I I (fun u : Eu du => C.chart x (u, η u)) T a)) ∧
      (∃ ζ > 0, ∀ τ > 0, ∃ K ≥ (0 : ℝ), ∀ x ∈ C.pesinSet τ,
        ∀ y ∈ C.localUnstable x (C.rad x) ∩ Z, ∀ z ∈ C.localUnstable x (C.rad x) ∩ Z, ∀ n : ℕ,
          |φ ((⇑T.toHomeomorph.symm)^[n + 1] y) - φ ((⇑T.toHomeomorph.symm)^[n + 1] z)| ≤
            K * Real.exp (-ζ * n) * dist y z ^ β) ∧
      (∀ᵐ x ∂μ, ∃ r > 0, C.localUnstable x r ⊆ J.atom x) ∧
      (∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T.toHomeomorph x, y ∈ ⋃ n, (R n).atom x) ∧
      ∀ n, ∀ᵐ x ∂μ,
        let m := ((μH[(du : ℝ)] : Measure M).restrict ((R n).atom x)).withDensity (backwardJacWeight e.symm φ x)
        m univ ≠ 0 ∧ m univ ≠ ⊤ ∧ (R n).condMeasure μ x = normalizeReference m := by
  let e := T.toHomeomorph.toMeasurableEquiv
  have hPar' : ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds, ContDiff ℝ 1 η ∧
      ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1 := by
    intro x hx
    obtain ⟨η, hη, _, hG⟩ := hPar x hx
    exact ⟨η, hη, hG⟩
  obtain ⟨P, c, s, φ, Z, _, hPos, _, hAtom, _, hJ, hShrink, hExhaust,
    hZ, hZnull, hZinv, hZsat, hφ, _, hGlobal, hRead, V, base, past, hV, hb, _, hKernel⟩ :=
    BoxFamily.exists_srbSeed_of_goodBox (B := S.box) (i := S.i) herg hAffine S.center_mem S.τ_pos S.ξ_pos S.ρ_pos
      S.ρ_le S.ρ_small S.width S.hat_source S.base_small S.measurable_union S.positive_union
      S.measurable_index S.index_range S.index_fiber S.graphs S.graph S.graph_eq S.contDiff_graph
      S.α_pos S.slope hδ hGap hRate hκ hBack hMap hPair hNorm hPar' hDecay
  let : IsSFiniteKernel V := hV
  let U := S.box.plaqueUnion C S.ξ S.r S.l S.τ S.i
  let cut := U ∩ ball c s
  let J := P.backwardJoin e
  let R (i : ℕ) := J.pullback (e.symm.measurable.iterate i)
  have hCut : MeasurableSet cut := S.measurable_union.inter isOpen_ball.measurableSet
  have hEqvol : ∀ᵐ x ∂μ, V (J.index x) = (μH[(du : ℝ)] : Measure M).restrict (J.atom x) :=
    hKernel.mono fun _ hx => by obtain ⟨_, he, _⟩ := hx; exact he
  have hPast : ∀ᵐ x ∂μ, ∃ k : ℕ, (⇑e.symm)^[k] x ∈ cut := by
    have hInv : Ergodic e.symm μ := (show Ergodic e μ from herg).symm
    exact (ae_frequently_iterate_mem_of_ergodic hInv hCut hPos).mono fun _ hx => hx.exists
  have hChartRead := read_chartGraphLogJacobian_of_contracting_germs C hAffine hPair φ Z hRead
  obtain ⟨ζ, hζ, hHol⟩ := hDistortion φ Z hZinv hChartRead
  obtain ⟨K, hK, hHolS⟩ := hHol S.τ S.τ_pos
  let D := diam (univ : Set M)
  let K₀ := K * D ^ β
  have hHolS' (x : M) (hx : x ∈ C.pesinSet S.τ)
      (y : M) (hy : y ∈ C.localUnstable x (C.rad x) ∩ Z)
      (z : M) (hz : z ∈ C.localUnstable x (C.rad x) ∩ Z) (n : ℕ) :
      |backwardLogJacTerm T.toHomeomorph.symm φ y z n| ≤ K₀ * Real.exp (-ζ * n) := by
    refine (hHolS x hx y hy z hz n).trans ?_
    calc
      K * Real.exp (-ζ * n) * dist y z ^ β ≤ K * Real.exp (-ζ * n) * D ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
          (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) hβ.le) (by positivity)
      _ = K₀ * Real.exp (-ζ * n) := by dsimp [K₀]; ring
  obtain ⟨_, _, center, hCenter, _, _, _, _⟩ :=
    BoxFamily.exists_measurable_seed_graph (B := S.box) (i := S.i) S.ξ_pos S.hat_source S.measurable_union S.measurable_index
      S.index_range S.index_fiber S.graph S.graph_eq
  have hSeed (w : M) (hw : w ∈ cut) :
      ∃ z ∈ C.pesinSet S.τ, P.atom w ⊆ C.localUnstable z (C.rad z) ∧
        S.index ⟨w, hw.1⟩ ∈ C.localUnstable z (C.rad z) := by
    let a : range S.index := ⟨S.index ⟨w, hw.1⟩, mem_range_self (⟨w, hw.1⟩ : U)⟩
    have hz : center a ∈ C.pesinSet S.τ := (hCenter a).1.1.2
    have hSub : S.box.plaqueOf C S.ξ S.r S.τ S.i (center a) ⊆
        C.localUnstable (center a) (C.rad (center a)) := by
      rintro _ ⟨⟨p, hp, rfl⟩, _⟩
      exact ⟨p, ⟨hp.1, hp.2.trans_le hz.2⟩, rfl⟩
    refine ⟨center a, hz, ?_, hSub (hCenter a).2.2⟩
    rw [hAtom w hw, S.index_fiber _ (hCenter a).1 _ (hCenter a).2]
    exact inter_subset_left.trans hSub
  have hZiff (k : ℕ) (x : M) : (⇑T)^[k] x ∈ Z ↔ x ∈ Z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hZinv, ih]
  have hSat (x z : M) (hx : x ∈ Z) (hz : z ∈ C.reg) (n : ℕ)
      (hxY : x ∈ (⇑T)^[n] '' C.localUnstable z (C.rad z)) :
      C.localUnstable z (C.rad z) ⊆ Z := by
    obtain ⟨w, hw, rfl⟩ := hxY
    intro y hy
    have hκpos : 0 < κ := hδ.trans_le (by linarith)
    apply hZsat w ((hZiff n w).mp hx)
    refine ⟨κ / 2, half_pos hκpos, ?_⟩
    filter_upwards [PesinUnstable.eventually_mul_exp_le
      (C := (C.rad z)⁻¹ ^ 2 * dist w y) hκpos] with j hj
    exact (hPair _ hz _ hw _ hy j).trans (by simpa only [neg_mul, mul_right_comm] using hj)
  have hBase : ∀ᵐ x ∂μ, ∃ k : ℕ, ∃ z ∈ C.pesinSet S.τ,
      C.localUnstable z (C.rad z) ⊆ Z ∧
      J.atom x ⊆ (⇑T)^[k] '' C.localUnstable z (C.rad z) ∧
      base (J.index x) ∈ (⇑T)^[k] '' C.localUnstable z (C.rad z) := by
    filter_upwards [hKernel, ae_iff.mpr hZnull] with x hx hXZ
    let k := past (J.index x)
    let w := (⇑e.symm)^[k] x
    obtain ⟨hw, _, hBaseEq⟩ := hx
    obtain ⟨z, hz, hSub, hPt⟩ := hSeed w hw
    have hJSub : J.atom x ⊆ (⇑T)^[k] '' C.localUnstable z (C.rad z) := by
      intro y hy
      exact ⟨(⇑e.symm)^[k] y, hSub ((P.mem_backwardJoin_atom_iff e x y).mp hy k),
        e.right_inv.iterate k y⟩
    exact ⟨k, z, hz, hSat x z hXZ hz.1 k (hJSub (J.mem_atom_self _)), hJSub, by
      rw [hBaseEq]; exact mem_image_of_mem _ hPt⟩
  have hCover (i : ℕ) : ∀ᵐ x ∂μ, ∃ k : ℕ, ∃ z ∈ C.pesinSet S.τ,
      C.localUnstable z (C.rad z) ⊆ Z ∧
      (R i).atom x ⊆ (⇑T)^[k] '' C.localUnstable z (C.rad z) := by
    have hAtoms := P.ae_backwardJoin_pullback_symm_subset_image_seed e
      (show MeasurePreserving e μ μ from herg.toMeasurePreserving) hPast i
    filter_upwards [hAtoms, ae_iff.mpr hZnull] with x hx hXZ
    obtain ⟨n, hW, hWsub⟩ := hx
    obtain ⟨z, hz, hSub, _⟩ := hSeed _ hW
    have hInc := hWsub.trans (image_mono hSub)
    exact ⟨n + i, z, hz, hSat x z hXZ hz.1 _ (hInc ((R i).mem_atom_self _)), hInc⟩
  obtain ⟨L, hL, hBound⟩ := hGlobal
  have hFormula := ae_referenceFormula_of_transported_seed C hAffine P herg.toMeasurePreserving hSRB
    hδ.le (by linarith) hRate hBack hAssemble hPair hPar hNorm hφ Z hZinv hRead hζ hL hBound
    hHolS' V hb hJ hShrink hEqvol hBase hCover
  exact ⟨φ, Z, P, hφ, hZ, hZnull, hZinv, hZsat, hChartRead, ⟨ζ, hζ, hHol⟩, hJ.mono (fun _ hx => hx.2),
    hExhaust.mono (fun _ hx y hy => mem_iUnion.mpr (hx y hy).exists), hFormula⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
