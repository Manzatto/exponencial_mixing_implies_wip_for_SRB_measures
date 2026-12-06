import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedGraph
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedGoodBox
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityTransportKernel

/-! Read the geometric unstable Jacobian from the orbit of a genuine good box. -/

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold NNReal ProbabilityTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

open SRBDensityAux PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsFiniteMeasure μ]
  {du ds : ℕ} {lam δ γ κ τ ρ ξ r l : ℝ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {B : BoxFamily M du ds} {i : Fin B.N}

set_option maxHeartbeats 3000000 in
/-- A sufficiently narrow good box with the joint a4 graph estimate gives
the geometric log Jacobian on its orbit. The volume change of every
contracting plaque represented there uses this same measurable function. -/
theorem exists_measurable_box_seed_logJacobian
    (hAffine : HasAffineCharts (I := I) C) (hz : B.z i ∈ C.pesinSet τ)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 5 / 7)
    (hWidth : 4 * ξ ≤ ρ * τ) (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hSmall : ∀ a ∈ chartCube (B.c i).1 ξ, ‖a‖ < τ / 2)
    (hU : MeasurableSet (B.plaqueUnion C ξ r l τ i))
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
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ) (hκ : γ - δ < κ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hPair : ∀ x ∈ C.reg, ∀ y ∈ C.localUnstable x (C.rad x),
      ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hPar : ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds, ContDiff ℝ 1 η ∧
      ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1) :
    let Z := orbitHull T.toHomeomorph.toMeasurableEquiv (B.plaqueUnion C ξ r l τ i)
    ∃ φ : M → ℝ, Measurable φ ∧ (∀ (f : Eu du → M) (u : Eu du), f u ∈ Z →
      MDifferentiableAt 𝓘(ℝ, Eu du) I f u → Injective (mfderiv 𝓘(ℝ, Eu du) I f u) →
      HasLocalBackwardBound T.toHomeomorph κ f u →
      φ (f u) = Real.log (plaqueTransportJacobian I I f T u)) ∧
      (∃ L ≥ 0, ∀ x ∈ Z, |φ x| ≤ L) ∧
      ∀ V : Set M, IsOpen V → ∀ n : ℕ, ∃ K : Kernel (range idx) M, IsSFiniteKernel K ∧
        ∀ a, K a = (μH[(du : ℝ)] : Measure M).restrict
          ((⇑T)^[n] '' ((Subtype.val '' (idx ⁻¹' {a.val})) ∩ V)) := by
  obtain ⟨hA, hD, z, hzData, hPos, hEmb, hHat, hOwn⟩ :=
    exists_measurable_seed_graph hξ hSrc hU hIdx hLabels hFiber g hEqGraph
  let A := range idx
  let D := {p : A × Eu du | p.2 ∈ chartCube (B.c i).1 ξ}
  let ψ := C.chart (B.z i)
  let graph (a : A) := g (z a)
  let f (a : A) (u : Eu du) := ψ (u, graph a u)
  have hC (p : Coord du ds) (hp : p ∈ ψ.source) :
      ContMDiffAt 𝓘(ℝ, Coord du ds) I 1 ψ p ∧ Injective (mfderiv 𝓘(ℝ, Coord du ds) I ψ p) := by
    obtain ⟨c, L, hEq⟩ := hAffine _ hz.1
    change p ∈ (C.chart (B.z i)).source at hp
    change ContMDiffAt 𝓘(ℝ, Coord du ds) I 1 (C.chart (B.z i)) p ∧
      Injective (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart (B.z i)) p)
    rw [hEq] at hp ⊢
    exact ⟨(contMDiffAt_affineChart hp).of_le (by simp), injective_mfderiv_affineChart hp⟩
  have hImm (p : D) : Injective (plaqueTangentMap I (f p.val.1) p.val.2) := by
    let a := p.val.1
    let u := p.val.2
    have hFg : HasFDerivAt (fun t : Eu du => (t, g (z a) t))
        ((ContinuousLinearMap.id ℝ (Eu du)).prod (fderiv ℝ (g (z a)) u)) u :=
      (hasFDerivAt_id u).prodMk ((hDiff _ (hzData a).1).differentiable one_ne_zero u).hasFDerivAt
    have hP := hC _ (hSrc (hHat p))
    unfold plaqueTangentMap
    rw [show f a = ψ ∘ (fun t => (t, g (z a) t)) from rfl,
      mfderiv_comp u (hP.1.mdifferentiableAt one_ne_zero) hFg.hasMFDerivAt.mdifferentiableAt,
      hFg.hasMFDerivAt.mfderiv]
    refine hP.2.comp ((show Injective (fun t : Eu du => (t, fderiv ℝ (g (z a)) u t)) from
      fun _ _ he => congrArg Prod.fst he).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective)
  have hReg (a : A) : z a ∈ C.pesinSet τ := (hzData a).1.1.2
  have hDisk (a : A) : B.plaqueOf C ξ r τ i (z a) ⊆ C.localUnstable (z a) (ρ * C.rad (z a)) := by
    obtain ⟨ga, hga⟩ := hGraphs _ (hzData a).1
    exact plaqueOf_subset_small_localUnstable hτ hξ hρ hWidth hSrc hSmall (hReg a) hga
  have hLocal (p : D) : HasLocalBackwardBound T.toHomeomorph κ (f p.val.1) p.val.2 := by
    let a := p.val.1
    let u := p.val.2
    have hP := hC _ (hSrc (hHat p))
    have hG : ContinuousAt (fun t : Eu du => (t, g (z a) t)) u :=
      continuousAt_id.prodMk (hDiff _ (hzData a).1).continuous.continuousAt
    have hCont : ContinuousAt (f a) u := by
      change ContinuousAt (⇑ψ ∘ (fun t : Eu du => (t, g (z a) t))) u
      exact ContinuousAt.comp (f := fun t : Eu du => (t, g (z a) t)) (g := ⇑ψ)
        hP.1.continuousAt hG
    have hNear : f a ⁻¹' C.localUnstable (z a) (C.rad (z a)) ∈ 𝓝 u := by
      refine mem_of_superset ((isOpen_chartCube _ _).mem_nhds p.property) ?_
      intro b hb
      have hB : f a b ∈ B.plaqueOf C ξ r τ i (z a) := by
        rw [← hOwn a]; exact mem_image_of_mem _ hb
      obtain ⟨q, hq, he⟩ := hDisk a hB
      have hrad : ρ * C.rad (z a) ≤ C.rad (z a) :=
        mul_le_of_le_one_left (C.rad_pos _ (hReg a).1).le (by linarith)
      exact ⟨q, ⟨hq.1, hq.2.trans_le hrad⟩, he⟩
    obtain ⟨V, hV, hCon⟩ := exists_locallyUniform_backward_of_localUnstable C
      (hPair _ (hReg a).1) hCont hNear
    exact ⟨V, hV, (C.rad (z a))⁻¹ ^ 2,
      Eventually.of_forall fun n v hv => by simpa only [neg_mul] using hCon n v hv⟩
  have hRange : range (fun p : D => f p.val.1 p.val.2) = B.plaqueUnion C ξ r l τ i := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      refine mem_iUnion₂.mpr ⟨z p.val.1, (hzData p.val.1).1, ?_⟩
      refine mem_iUnion.mpr ⟨⟨p.val.1.val, (hzData p.val.1).2.2, (hzData p.val.1).2.1⟩, ?_⟩
      rw [← hOwn p.val.1]
      exact mem_image_of_mem _ p.property
    · intro hy
      let a : A := ⟨idx ⟨y, hy⟩, mem_range_self (⟨y, hy⟩ : B.plaqueUnion C ξ r l τ i)⟩
      have hYa : y ∈ B.plaqueOf C ξ r τ i (z a) := by
        rw [← hFiber _ (hzData a).1 _ (hzData a).2]
        exact ⟨⟨y, hy⟩, rfl, rfl⟩
      rw [← hOwn a] at hYa
      obtain ⟨u, hu, he⟩ := hYa
      exact ⟨⟨(a, u), hu⟩, he⟩
  have hSmall' (p : D) : ∃ x : M, ∃ t > 0, x ∈ C.pesinSet t ∧
      ∃ η : Eu du → Eu ds, ∃ a : Eu du, DifferentiableAt ℝ η a ∧
        (∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1) ∧ ‖(a, η a)‖ ≤ 5 * t / 7 ∧
        f p.val.1 p.val.2 = C.chart x (a, η a) := by
    let a := p.val.1
    have hp : f a p.val.2 ∈ B.plaqueOf C ξ r τ i (z a) := by
      rw [← hOwn a]
      exact mem_image_of_mem _ p.property
    obtain ⟨q, hq, hEq⟩ := hDisk a hp
    obtain ⟨η, hη, hGraph⟩ := hPar (z a) (hReg a).1
    have hqa : (q.1, η q.1) = q := Prod.ext rfl ((hGraph q).mp hq.1).symm
    refine ⟨z a, C.rad (z a), C.rad_pos _ (hReg a).1, ⟨(hReg a).1, le_rfl⟩, η, q.1,
      hη.differentiable one_ne_zero _, hGraph, ?_, ?_⟩
    · rw [hqa, hNorm _ (hReg a).1 _ hq.1]
      exact hq.2.le.trans ((mul_le_mul_of_nonneg_right hρSmall
        (C.rad_pos _ (hReg a).1).le).trans_eq (by ring))
    · rw [hqa]
      exact hEq.symm
  have hDiff' (p : D) : DifferentiableAt ℝ (g (z p.val.1)) p.val.2 :=
    (hDiff _ (hzData p.val.1).1).differentiable one_ne_zero _
  have hSlope' (p q : D) :
      dist (fderiv ℝ (graph p.val.1) p.val.2) (fderiv ℝ (graph q.val.1) q.val.2) ≤
        K * dist (p.val.2, graph p.val.1 p.val.2) (q.val.2, graph q.val.1 q.val.2) ^ (α : ℝ) :=
    hSlope _ (hzData p.val.1).1 _ (hzData q.val.1).1 _ p.property _ q.property
  have hChart : ContMDiffOn 𝓘(ℝ, Coord du ds) I 1 ψ ψ.source :=
    fun p hp => (hC p hp).1.contMDiffWithinAt
  have hInside (p : D) : (p.val.2, graph p.val.1 p.val.2) ∈ ψ.source := hSrc (hHat p)
  obtain ⟨φ, hφ, hRead, hBound⟩ := exists_measurable_plaqueJacobian_of_seed_graphs
    C hAffine hδ hGap hRate hκ hBack (g := graph) (ψ := ⇑ψ) (D := D)
    ψ.open_source hChart hPos hDiff' hInside hImm (K := K) hα hSlope' hEmb hLocal hSmall'
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · rw [← hRange]
    exact hRead
  · rw [← hRange]
    exact hBound
  · intro V hV n
    let : StandardBorelSpace A := hA.standardBorel
    have hOpen (a : A) : IsOpen {u | (a, u) ∈ D} := isOpen_chartCube _ _
    have hSmooth (a : A) : ContMDiffOn 𝓘(ℝ, Eu du) I 1 (f a) {u | (a, u) ∈ D} := by
      intro u hu
      have hg : ContMDiffAt 𝓘(ℝ, Eu du) 𝓘(ℝ, Coord du ds) 1
          (fun t : Eu du => (t, g (z a) t)) u :=
        contMDiffAt_iff_contDiffAt.mpr
          (contDiff_id.prodMk (hDiff _ (hzData a).1)).contDiffAt
      change ContMDiffWithinAt 𝓘(ℝ, Eu du) I 1
        (⇑ψ ∘ (fun t : Eu du => (t, g (z a) t))) _ u
      exact (ContMDiffAt.comp (f := fun t : Eu du => (t, g (z a) t)) (g := ⇑ψ)
        u (hC _ (hSrc (hHat ⟨(a, u), hu⟩))).1 hg).contMDiffWithinAt
    have hInj (a : A) : InjOn (f a) {u | (a, u) ∈ D} := fun u hu v hv he =>
      congrArg Prod.fst (ψ.injOn (hSrc (hHat ⟨(a, u), hu⟩)) (hSrc (hHat ⟨(a, v), hv⟩)) he)
    obtain ⟨κ₀, hκ₀, hVolume⟩ := exists_riemannian_plaqueVolumeKernel_iterate_inter
      (g := graph) (C := ⇑ψ) (D := D)
      ψ.open_source hChart hD hPos hDiff' hInside hOpen hSmooth hInj
      (fun a u hu => hImm ⟨(a, u), hu⟩) (K := K) hα hSlope' T.contMDiff T.injective
      (injective_mfderiv_diffeo T) hV n
    refine ⟨κ₀, hκ₀, fun a => ?_⟩
    have hv := hVolume a
    change κ₀ a = (μH[(Module.finrank ℝ (Eu du) : ℝ)] : Measure M).restrict
      ((⇑T)^[n] '' ((f a '' chartCube (B.c i).1 ξ) ∩ V)) at hv
    rw [hOwn, ← hFiber _ (hzData a).1 _ (hzData a).2] at hv
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hv

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
