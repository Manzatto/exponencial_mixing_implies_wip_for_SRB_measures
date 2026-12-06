import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedBoxJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityLeafExhaustion
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedVolume
import RenormalisationCLT.Pesin.PlaqueDisintegration

/-! One positive seed box produces the increasing partition and the saturated Jacobian domain. -/

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory NNReal ProbabilityTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

open SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [SecondCountableTopology M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsFiniteMeasure μ]
  {du ds : ℕ} {lam δ γ κ τ ρ ξ r l : ℝ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {B : BoxFamily M du ds} {i : Fin B.N}

set_option maxHeartbeats 1000000 in
/-- The unstable charts of a positive seed box provide the increasing
partition, its forward exhaustion, and a Borel saturated region where the
unstable Jacobian is represented by a measurable function. -/
theorem exists_srbSeed_of_goodBox
    (herg : Ergodic T μ) (hAffine : HasAffineCharts (I := I) C) (hz : B.z i ∈ C.pesinSet τ)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hρ : 0 < ρ) (hρBound : ρ ≤ 5 / 7)
    (hρSmall : 2 * ρ < τ ^ 2 / 4) (hWidth : 4 * ξ ≤ ρ * τ)
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hSmall : ∀ a ∈ chartCube (B.c i).1 ξ, ‖a‖ < τ / 2)
    (hU : MeasurableSet (B.plaqueUnion C ξ r l τ i))
    (hPos : μ (B.plaqueUnion C ξ r l τ i) ≠ 0)
    {idx : B.plaqueUnion C ξ r l τ i → M} (hIdx : Measurable idx)
    (hLabels : range idx = B.transversal C ξ r l τ i)
    (hFiber : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∀ t ∈
      B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y,
        Subtype.val '' (idx ⁻¹' {t}) = B.plaqueOf C ξ r τ i y)
    (hGraphs : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∃ g, PlaqueChartData C B ξ r τ i y g)
    (g : M → Eu du → Eu ds)
    (hEqGraph : ∀ y ∈ B.plaqueCenters C ξ r l τ i,
      (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ (g y))
    (hDiff : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ContDiff ℝ 1 (g y))
    {K α : ℝ≥0} (hα : 0 < α)
    (hSlope : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∀ y' ∈ B.plaqueCenters C ξ r l τ i,
      ∀ a ∈ chartCube (B.c i).1 ξ, ∀ a' ∈ chartCube (B.c i).1 ξ,
        dist (fderiv ℝ (g y) a) (fderiv ℝ (g y') a') ≤
          K * dist ((a, g y a) : Coord du ds) (a', g y' a') ^ (α : ℝ))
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
    (hPar : ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds, ContDiff ℝ 1 η ∧
      ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hDecay : ∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T.toHomeomorph x, ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop,
      dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] x) ≤
        D * Real.exp (-(γ - δ) * n)) :
    ∃ (P : MeasurablePartition M) (c : M) (s : ℝ) (φ : M → ℝ) (Z : Set M),
      let U := B.plaqueUnion C ξ r l τ i
      let e := T.toHomeomorph.toMeasurableEquiv
      let J := P.backwardJoin e
      ball c s ⊆ B.box C ξ r i ∧ μ (U ∩ ball c s) ≠ 0 ∧
      (∀ x, P.index x 0 = true ↔ x ∈ U ∩ ball c s) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c s,
        P.atom x = Subtype.val '' (idx ⁻¹' {idx ⟨x, hx.1⟩}) ∩ ball c s) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c s,
        (fun n => P.index x (n + 1)) =
          MeasurableSpace.mapNatBool (range idx)
            ⟨idx ⟨x, hx.1⟩, mem_range_self (⟨x, hx.1⟩ : U)⟩) ∧
      (∀ᵐ x ∂μ, J.atom x ⊆ globalUnstable T.toHomeomorph x ∧
        ∃ r > 0, C.localUnstable x r ⊆ J.atom x) ∧
      (∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ, ((⇑T)^[n]) ⁻¹' J.atom ((⇑T)^[n] x) ⊆ ball x ε) ∧
      (∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
        y ∈ (J.pullback (e.symm.measurable.iterate n)).atom x) ∧
      MeasurableSet Z ∧ μ Zᶜ = 0 ∧ (∀ x, T x ∈ Z ↔ x ∈ Z) ∧
      (∀ x ∈ Z, globalUnstable T.toHomeomorph x ⊆ Z) ∧
      Measurable φ ∧ (∀ x ∉ Z, φ x = 0) ∧
      (∃ L ≥ 0, ∀ x, |φ x| ≤ L) ∧
      (∀ (f : Eu du → M) (u : Eu du), f u ∈ Z →
        MDifferentiableAt 𝓘(ℝ, Eu du) I f u → Injective (mfderiv 𝓘(ℝ, Eu du) I f u) →
        HasLocalBackwardBound T.toHomeomorph κ f u →
        φ (f u) = Real.log (plaqueTransportJacobian I I f T u)) ∧
      ∃ (V : Kernel (ℕ → Bool) M) (base : (ℕ → Bool) → M) (past : (ℕ → Bool) → ℕ),
        IsSFiniteKernel V ∧ Measurable base ∧ Measurable past ∧
        ∀ᵐ x ∂μ, let n := past (J.index x)
          ∃ hx : (⇑e.symm)^[n] x ∈ U ∩ ball c s,
            V (J.index x) = (μH[(du : ℝ)] : Measure M).restrict (J.atom x) ∧
            base (J.index x) = (⇑e)^[n] (idx ⟨(⇑e.symm)^[n] x, hx.1⟩) := by
  classical
  let U := B.plaqueUnion C ξ r l τ i
  let e := T.toHomeomorph.toMeasurableEquiv
  have hμ : MeasurePreserving e μ μ := herg.toMeasurePreserving
  have hGap' : 3 * δ ≤ γ := by linarith
  obtain ⟨P, c, s, hW, hSpos, hMark, hAtom, hCode, hJ, hShrink, hTempered⟩ :=
    exists_backwardJoin_of_goodBox herg hτ hξ hρ hρBound hρSmall hWidth hSrc hSmall hU
      hPos hIdx hFiber hGraphs hδ.le hGap' hRate (by linarith) hNorm hBack hMap hPair
  let J := P.backwardJoin e
  let S := U ∩ ball c s
  have hS : MeasurableSet S := hU.inter isOpen_ball.measurableSet
  have hExhaust := ae_globalUnstable_exhaust_of_tempered_atoms (I := I)
    C J hδ.le (by linarith) hRate hBack (ε := δ + δ) (by linarith)
    le_rfl (by simpa only [neg_mul] using hDecay) (hTempered δ hδ (by linarith))
  have hPast : ∀ᵐ x ∂μ, ∃ n : ℕ, (⇑e.symm)^[n] x ∈ S := by
    have hInv : Ergodic e.symm μ := (show Ergodic e μ from herg).symm
    exact (ae_frequently_iterate_mem_of_ergodic hInv hS hSpos).mono fun _ h => h.exists
  obtain ⟨label, hLabelM, hLabelEq⟩ :=
    (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hIdx (fun _ => inferInstance)
  have hLabel (x : U) : label x.val = idx x := congrFun hLabelEq x
  have hSeed (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ P.atom x) :
      y ∈ S ∧ label x = label y := by
    rw [hAtom x hx] at hy
    obtain ⟨⟨w, hw⟩, hwEq, rfl⟩ := hy.1
    exact ⟨⟨hw, hy.2⟩, by rw [hLabel ⟨x, hx.1⟩, hLabel ⟨w, hw⟩]; exact hwEq.symm⟩
  have hMatched := ae_exists_common_past_seed P e hμ S label (globalUnstable T.toHomeomorph)
    hSeed hPast (hExhaust.mono fun x hx y hy => (hx y hy).exists)
  obtain ⟨η, hη, hSupp, hDis⟩ := MeasurablePartition.exists_index_disintegration μ hS hLabelM
  let : IsMarkovKernel η := hη
  let ν := (μ.restrict S).map label
  have hBind : μ.restrict S = η ∘ₘ ν := by
    ext X hX
    rw [Measure.restrict_apply hX, Measure.bind_apply hX η.aemeasurable]
    exact hDis X hX
  obtain ⟨hA, _, center, hCenter, _, _, _, _⟩ :=
    exists_measurable_seed_graph hξ hSrc hU hIdx hLabels hFiber g hEqGraph
  have hSame (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S) (he : label x = label y) :
      globalUnstable T.toHomeomorph x = globalUnstable T.toHomeomorph y := by
    let a : range idx := ⟨idx ⟨x, hx.1⟩, mem_range_self (⟨x, hx.1⟩ : U)⟩
    have hEq := he
    rw [hLabel ⟨x, hx.1⟩, hLabel ⟨y, hy.1⟩] at hEq
    have hFiber' := hFiber _ (hCenter a).1 _ (hCenter a).2
    have hxP : x ∈ B.plaqueOf C ξ r τ i (center a) := by
      rw [← hFiber']
      exact ⟨⟨x, hx.1⟩, rfl, rfl⟩
    have hyP : y ∈ B.plaqueOf C ξ r τ i (center a) := by
      rw [← hFiber']
      exact ⟨⟨y, hy.1⟩, hEq.symm, rfl⟩
    have hc : center a ∈ C.pesinSet τ := (hCenter a).1.1.2
    have hSub : B.plaqueOf C ξ r τ i (center a) ⊆ C.localUnstable (center a) (C.rad (center a)) := by
      rintro v ⟨⟨p, hp, he⟩, _⟩
      exact ⟨p, ⟨hp.1, hp.2.trans_le hc.2⟩, he⟩
    have hκpos : 0 < κ := by linarith
    have hyLeaf : y ∈ globalUnstable T.toHomeomorph x := by
      refine ⟨κ / 2, half_pos hκpos, ?_⟩
      filter_upwards [PesinUnstable.eventually_mul_exp_le
        (C := (C.rad (center a))⁻¹ ^ 2 * dist x y) hκpos] with n hn
      exact (hPair _ hc.1 _ (hSub hxP) _ (hSub hyP) n).trans (by
        simpa only [neg_mul, mul_right_comm] using hn)
    exact (globalUnstable_eq_of_mem hyLeaf).symm
  obtain ⟨A₀, _, hZ, hZnull, hZinv, hZsat⟩ :=
    exists_invariant_leafHull e μ hμ hS label hLabelM ν η hBind hSupp
      (globalUnstable T.toHomeomorph) (mem_globalUnstable_self _) hSame
      (fun _ _ => apply_mem_globalUnstable_iff) hMatched
  let Z := orbitHull e (S ∩ label ⁻¹' A₀)
  obtain ⟨ψ, hψ, hRead, hAbsψ, hVolume⟩ := exists_measurable_box_seed_logJacobian hAffine hz hτ hξ hρ.le
    hρBound hWidth hSrc hSmall hU hIdx hLabels hFiber hGraphs g hEqGraph hDiff hα hSlope
    hδ.le hGap' hRate hκ hBack hPair hNorm hPar
  have hZSub : Z ⊆ orbitHull e U := by
    rintro x ⟨n, hx | hx⟩
    · exact ⟨n, Or.inl hx.1.1⟩
    · exact ⟨n, Or.inr hx.1.1⟩
  refine ⟨P, c, s, Z.indicator ψ, Z, hW, hSpos, hMark, hAtom, hCode, hJ, hShrink, hExhaust,
    hZ, hZnull, hZinv, hZsat, hψ.indicator hZ, fun x hx => indicator_of_notMem hx _, ?_, ?_, ?_⟩
  · obtain ⟨L, hL, hBound⟩ := hAbsψ
    refine ⟨L, hL, fun x => ?_⟩
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx]
      exact hBound x (hZSub hx)
    · simpa only [indicator_of_notMem hx, abs_zero] using hL
  · intro f u hu hd hi hl
    rw [indicator_of_mem hu]
    exact hRead f u (hZSub hu) hd hi hl
  · let A := range idx
    let : StandardBorelSpace A := hA.standardBorel
    have hSNonempty : S.Nonempty := by
      by_contra! hn
      apply hSpos
      change μ S = 0
      rw [hn, measure_empty]
    obtain ⟨x, hx⟩ := hSNonempty
    let : Nonempty A := ⟨⟨idx ⟨x, hx.1⟩, mem_range_self (⟨x, hx.1⟩ : U)⟩⟩
    choose K hK hKVol using hVolume (ball c s) isOpen_ball
    let : ∀ n, IsSFiniteKernel (K n) := hK
    let read (x : U) : A := ⟨idx x, mem_range_self x⟩
    let L (a : A) := Subtype.val '' (idx ⁻¹' {a.val})
    exact P.exists_backwardJoin_volumeKernel e (μH[(du : ℝ)] : Measure M) read L
      hMark hAtom hCode hPast K hKVol (base := Subtype.val) measurable_subtype_coe

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
