import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueMass
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityLocalLeafTopology
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth

/-! Relative openness of target plaques, and positivity of cuts by local unstable discs. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold MeasureTheory NNReal Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {du ds : ℕ} {lam δ γ κ : ℝ}

/-- A relatively open part of a local Lyapunov plaque has an open
parametrization by an injective immersion and is a Borel subset of the manifold. -/
theorem exists_open_param_of_localUnstable_cut
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    {x : M} (hx : x ∈ C.reg)
    {η : Eu du → Eu ds} (hη : ContDiff ℝ 1 η)
    (hGraph : ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hNorm : ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    {W : Set M} (hW : W ⊆ C.localUnstable x (C.rad x))
    (hOpen : ∀ y ∈ W, ∃ ρ > 0, C.localUnstable x (C.rad x) ∩ ball y ρ ⊆ W) :
    let f := fun u : Eu du => C.chart x (u, η u)
    ∃ U ⊆ ball (0 : Eu du) (C.rad x), IsOpen U ∧
      ContMDiffOn 𝓘(ℝ, Eu du) I 1 f U ∧ InjOn f U ∧
      (∀ u ∈ U, Injective (plaqueTangentMap I f u)) ∧ f '' U = W ∧ MeasurableSet W := by
  let f (u : Eu du) := C.chart x (u, η u)
  let source := ball (0 : Eu du) (C.rad x)
  let U := source ∩ f ⁻¹' W
  have hPut (u : Eu du) : (u, η u) ∈ C.chartUnstable x := (hGraph _).mpr rfl
  have hSrc (u : Eu du) (hu : u ∈ source) : (u, η u) ∈ (C.chart x).source := by
    apply C.ball_subset_source x hx
    rwa [mem_ball_zero_iff, hNorm _ (hPut u), ← mem_ball_zero_iff]
  have hFull (u : Eu du) (hu : u ∈ source) : f u ∈ C.localUnstable x (C.rad x) :=
    ⟨(u, η u), ⟨hPut u, mem_ball_zero_iff.mp hu⟩, rfl⟩
  have hDiff (u : Eu du) (hu : u ∈ source) : ContMDiffAt 𝓘(ℝ, Eu du) I 1 f u := by
    obtain ⟨c, L, hEq⟩ := hAffine x hx
    have hC : ContMDiffAt 𝓘(ℝ, Coord du ds) I 1 (C.chart x) (u, η u) := by
      have hp := hSrc u hu
      rw [hEq] at hp ⊢
      exact (contMDiffAt_affineChart hp).of_le (by simp)
    exact hC.comp u (contMDiffAt_iff_contDiffAt.mpr (contDiff_id.prodMk hη).contDiffAt)
  have hO : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨r, hr, hBall⟩ := hOpen (f u) hu.2
    exact mem_of_superset (inter_mem (isOpen_ball.mem_nhds hu.1)
      ((hDiff u hu.1).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)))
      (fun v hv => ⟨hv.1, hBall ⟨hFull v hv.1, hv.2⟩⟩)
  have hInj : InjOn f U := fun u hu v hv he =>
    congrArg Prod.fst ((C.chart x).injOn (hSrc u hu.1) (hSrc v hv.1) he)
  have hImm (u : Eu du) (hu : u ∈ U) : Injective (plaqueTangentMap I f u) := by
    obtain ⟨c, L, hEq⟩ := hAffine x hx
    have hChart : MDifferentiableAt 𝓘(ℝ, Coord du ds) I (C.chart x) (u, η u) ∧
        Injective (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) (u, η u)) := by
      have hp := hSrc u hu.1
      rw [hEq] at hp ⊢
      exact ⟨(contMDiffAt_affineChart hp).mdifferentiableAt (by simp),
        injective_mfderiv_affineChart hp⟩
    have hg : HasFDerivAt (fun t : Eu du => (t, η t))
        ((ContinuousLinearMap.id ℝ (Eu du)).prod (fderiv ℝ η u)) u :=
      (hasFDerivAt_id u).prodMk ((hη.differentiable one_ne_zero u).hasFDerivAt)
    unfold plaqueTangentMap
    rw [show f = C.chart x ∘ (fun t => (t, η t)) from rfl,
      mfderiv_comp u hChart.1 hg.hasMFDerivAt.mdifferentiableAt, hg.hasMFDerivAt.mfderiv]
    exact hChart.2.comp ((show Injective (fun t : Eu du => (t, fderiv ℝ η u t)) from
      fun _ _ he => congrArg Prod.fst he).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective)
  have hRange : f '' U = W := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu.2
    · intro hy
      obtain ⟨p, hp, rfl⟩ := hW hy
      have hEq : (p.1, η p.1) = p := Prod.ext rfl ((hGraph p).mp hp.1).symm
      refine ⟨p.1, ⟨mem_ball_zero_iff.mpr hp.2, ?_⟩, ?_⟩
      · change C.chart x (p.1, η p.1) ∈ W
        rwa [hEq]
      · change C.chart x (p.1, η p.1) = C.chart x p
        rw [hEq]
  have hf : ContMDiffOn 𝓘(ℝ, Eu du) I 1 f U := fun u hu => (hDiff u hu.1).contMDiffWithinAt
  have hMeas : MeasurableSet W := by
    rw [← hRange, ← Set.range_domRestrict]
    exact (hf.continuousOn.measurableEmbedding hO.measurableSet hInj).measurableSet_range
  exact ⟨U, inter_subset_left, hO, hf, hInj, hImm, hRange, hMeas⟩

/-- The full chart plaque has finite leaf volume. This follows from chart
metric distortion and the Lipschitz graph parametrization on a bounded ball. -/
theorem hausdorffMeasure_localUnstable_lt_top
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) {x : M} (hx : x ∈ C.reg)
    {η : Eu du → Eu ds} (hLip : LipschitzWith 1 η)
    (hGraph : ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hNorm : ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖) :
    (μH[(du : ℝ)] : Measure M) (C.localUnstable x (C.rad x)) < ⊤ := by
  let f (u : Eu du) := C.chart x (u, η u)
  let U := ball (0 : Eu du) (C.rad x)
  have hCoord (a : Eu du) (ha : a ∈ U) : (a, η a) ∈ ball (0 : Coord du ds) (C.rad x) := by
    rw [mem_ball_zero_iff, hNorm _ ((hGraph _).mpr rfl)]
    exact mem_ball_zero_iff.mp ha
  have hL : LipschitzOnWith ((C.rad x)⁻¹.toNNReal) f U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have hDist : dist ((a, η a) : Coord du ds) (b, η b) ≤ dist a b := by
      rw [Prod.dist_eq]
      exact max_le le_rfl (by simpa using hLip.dist_le_mul a b)
    have hnon := inv_nonneg.mpr (C.rad_pos _ hx).le
    rw [Real.coe_toNNReal _ hnon]
    exact (C.dist_chart_le x hx _ (hCoord a ha) _ (hCoord b hb)).trans
      (mul_le_mul_of_nonneg_left hDist hnon)
  have hEq : C.localUnstable x (C.rad x) = f '' U := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.1, mem_ball_zero_iff.mpr hp.2, ?_⟩
      change C.chart x (p.1, η p.1) = C.chart x p
      rw [show (p.1, η p.1) = p from Prod.ext rfl ((hGraph p).mp hp.1).symm]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u, η u), ⟨(hGraph _).mpr rfl, mem_ball_zero_iff.mp hu⟩, rfl⟩
  rw [hEq]
  refine (hL.hausdorffMeasure_image_le (Nat.cast_nonneg du)).trans_lt ?_
  have hBall : (μH[(du : ℝ)] : Measure (Eu du)) U < ⊤ := by
    have h : (Module.finrank ℝ (Eu du) : ℝ) = (du : ℝ) := by
      simp [finrank_euclideanSpace]
    rw [← h]
    exact measure_ball_lt_top
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
    hBall

include hRiem in
/-- A local unstable disc around a regular point cuts positive leaf volume
from any relatively open target plaque containing that point. -/
theorem hausdorffMeasure_inter_localUnstable_pos_of_open_param
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hκ : γ - δ < κ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {x : M}
    (hPair : ∀ y ∈ C.localUnstable x (C.rad x), ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
      dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    {f : Eu du → M} {U : Set (Eu du)} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, Eu du) I 1 f U)
    (hInj : InjOn f U) (hImm : ∀ u ∈ U, Injective (plaqueTangentMap I f u))
    (hSub : f '' U ⊆ C.localUnstable x (C.rad x))
    {y : M} (hy : y ∈ f '' U) (hyReg : y ∈ C.reg) {r : ℝ} (hr : 0 < r) :
    0 < (μH[(du : ℝ)] : Measure M) ((f '' U) ∩ C.localUnstable y r) := by
  obtain ⟨a, ha, rfl⟩ := hy
  have hCont := (hf.contMDiffAt (hU.mem_nhds ha)).continuousAt
  have hNear : f ⁻¹' C.localUnstable x (C.rad x) ∈ 𝓝 a :=
    mem_of_superset (hU.mem_nhds ha) (fun _ hp => hSub (mem_image_of_mem _ hp))
  obtain ⟨V, hV, hAll⟩ := exists_locallyUniform_backward_of_localUnstable C hPair hCont hNear
  have hCut := preimage_localUnstable_mem_nhds_of_locally_uniform_backward (I := I)
    C hδ hGap hRate hBack hCont hyReg hV hκ
    (Eventually.of_forall fun n z hz => by simpa only [neg_mul] using hAll n z hz) hr
  have hImage : f ⁻¹' (f '' U) ∈ 𝓝 a :=
    mem_of_superset (hU.mem_nhds ha) (fun _ hp => mem_image_of_mem f hp)
  have hBoth : f ⁻¹' ((f '' U) ∩ C.localUnstable (f a) r) ∈ 𝓝 a := inter_mem hImage hCut
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hausdorffMeasure_pos_of_preimage_mem_nhds
    hU hf hInj hImm ha hBoth

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
