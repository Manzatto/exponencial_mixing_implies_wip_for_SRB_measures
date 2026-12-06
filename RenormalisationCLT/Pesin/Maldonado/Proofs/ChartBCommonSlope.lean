import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBPlaqueCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBFiniteComparison

/-! Carrying a comparison of tangent graphs back to the common chart. -/

open Set Filter Metric MeasureTheory Topology Bundle
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  {T' : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T'.toHomeomorph μ lam δ du ds}
  {x y : M} {τ : ℝ} {g : Eu du → Eu ds}

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A residual estimate in the first plaque's chart transfers to the two
slopes in the common chart. Both derivatives are transported by the first
plaque's linear coordinate change. -/
theorem norm_slope_sub_le_of_residual {y₁ y₂ : M} {g₁ g₂ : Eu du → Eu ds} {a₁ a₂ : Eu du}
    (W₁ : UnstablePlaqueInChart C x y₁ τ g₁) (W₂ : UnstablePlaqueInChart C x y₂ τ g₂)
    (hτ : 0 < τ) (hy₁ : y₁ ∈ C.pesinSet τ) (hy₂ : y₂ ∈ C.pesinSet τ)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) (ha₂ : ‖a₂‖ < τ / 2)
    (hSmooth : ContDiffOn ℝ 1 ((C.chart y₁).symm ∘ C.chart y₂)
      ((C.chart y₂).source ∩ (C.chart y₂) ⁻¹' (C.chart y₁).target))
    (hRead : C.chart y₂ (W₂.sourceParam a₂) ∈ C.chart y₁ '' ball 0 (C.rad y₁))
    {K R : ℝ} (hK : ‖fderiv ℝ g₁ a₁‖ ≤ K) (hR : 0 ≤ R)
    (hErr : ∀ u : Eu du,
      ‖slopeResidual (fderiv ℝ W₁.η (W₁.e.symm a₁))
        (fderiv ℝ ((C.chart y₁).symm ∘ C.chart y₂ ∘ W₂.sourceParam) a₂ u)‖ ≤ R * ‖u‖) :
    ‖fderiv ℝ g₁ a₁ - fderiv ℝ g₂ a₂‖ ≤ (1 + K) * 2 * R := by
  let V := (C.chart y₁).symm ∘ C.chart y₂ ∘ W₂.sourceParam
  let L := fderiv ℝ W₁.η (W₁.e.symm a₁)
  let G₁ := fderiv ℝ g₁ a₁
  let G₂ := fderiv ℝ g₂ a₂
  let A := (W₁.A : Coord du ds →L[ℝ] Coord du ds)
  obtain ⟨hV, _, hNear⟩ := fderiv_read_chart_le C hy₁.1 hy₂.1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun u => by simpa only [NNReal.coe_ofNat] using W₂.sourceParam_lipschitz.dist_le_mul u a₂)
    W₂.sourceParam_contDiff.contDiffAt (W₂.sourceParam_in_ball hτ hy₂ ha₂) hRead hSmooth
  have hEq : (fun t => W₁.A (V t) + W₁.b) =ᶠ[𝓝 a₂] fun t => (t, g₂ t) := by
    filter_upwards [hNear] with t ht
    obtain ⟨hp, hv, he⟩ := ht
    have h₁ := W₁.chart_eq _ (C.ball_subset_source _ hy₁.1 hv)
    have h₂ := W₂.chart_eq _ (C.ball_subset_source _ hy₂.1 hp)
    rw [W₂.affine_sourceParam] at h₂
    exact (C.chart x).injOn h₁.1 h₂.1 (h₁.2.trans (he.trans h₂.2.symm))
  have hD : A.comp (fderiv ℝ V a₂) = graphCLM G₂ := by
    let F (t : Eu du) := W₁.A (V t) + W₁.b
    have hDF : HasFDerivAt F (A.comp (fderiv ℝ V a₂)) a₂ :=
      (A.hasFDerivAt.comp a₂ (hV.differentiableAt one_ne_zero).hasFDerivAt).add_const _
    have hDG : HasFDerivAt (fun t => (t, g₂ t)) (graphCLM G₂) a₂ :=
      (hasFDerivAt_id a₂).prodMk (hg₂.differentiable one_ne_zero a₂).hasFDerivAt
    exact hDF.fderiv.symm.trans (hEq.fderiv_eq.trans hDG.fderiv)
  have hInv (u : Eu du) : slopeResidual G₁ (A (u, L u)) = 0 := by
    let F (p : Coord du ds) := W₁.A p + W₁.b
    have hF : ContDiff ℝ 1 F := W₁.A.contDiff.add contDiff_const
    have hGraph (t : Eu du) : (F (t, W₁.η t)).2 = g₁ (F (t, W₁.η t)).1 := by
      change (W₁.A (t, W₁.η t) + W₁.b).2 = g₁ (W₁.A (t, W₁.η t) + W₁.b).1
      rw [W₁.graph_eq]
    have hF₁ : (F (W₁.e.symm a₁, W₁.η (W₁.e.symm a₁))).1 = a₁ := by
      exact congrArg Prod.fst (W₁.affine_sourceParam a₁)
    have hFD (p : Coord du ds) : fderiv ℝ F p = A :=
      (A.hasFDerivAt.add_const W₁.b).fderiv
    have hh := slopeResidual_fderiv_graph_eq_zero W₁.η_smooth hg₁ (W₁.e.symm a₁) u
      hF.contDiffAt hGraph
    rw [hF₁, hFD] at hh
    exact hh
  have hPoint (u : Eu du) :
      ‖(G₂ - G₁) u‖ ≤ (1 + K) * 2 * R * ‖u‖ := by
    let w := fderiv ℝ V a₂ u
    let z : Coord du ds := (0, slopeResidual L w)
    have hw : w = (w.1, L w.1) + z := by
      apply Prod.ext <;> simp [z]
    have hA : A w = (u, G₂ u) := congrArg (fun D : Eu du →L[ℝ] Coord du ds => D u) hD
    have hz : ‖z‖ = ‖slopeResidual L w‖ := by simp [z, Prod.norm_def]
    have hEq : (G₂ - G₁) u = slopeResidual G₁ (A z) := by
      calc
        _ = slopeResidual G₁ (A w) := by rw [hA]; rfl
        _ = _ := by rw [hw, map_add, map_add, hInv, zero_add]
    have hNR : ‖slopeResidual G₁‖ ≤ 1 + K := (norm_slopeResidual_le _).trans (add_le_add le_rfl hK)
    have hKN : 0 ≤ 1 + K := (norm_nonneg _).trans hNR
    rw [hEq]
    calc
      _ ≤ ‖slopeResidual G₁‖ * ‖A z‖ := (slopeResidual G₁).le_opNorm _
      _ ≤ (1 + K) * (2 * ‖z‖) := mul_le_mul hNR
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right W₁.opNorm_linear_le (norm_nonneg _)))
        (norm_nonneg _) hKN
      _ ≤ _ := by
        rw [hz]
        simpa only [w, L, V, mul_assoc] using
          mul_le_mul_of_nonneg_left (hErr u) (by positivity : 0 ≤ (1 + K) * 2)
  rw [norm_sub_rev]
  exact (G₂ - G₁).opNorm_le_bound
    (mul_nonneg (mul_nonneg (by linarith [norm_nonneg (fderiv ℝ g₁ a₁)]) (by norm_num)) hR) hPoint

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]

include hRiem in
set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Translate the finite tracking estimate to the slopes in the common chart. -/
theorem common_slope_sub_le_of_finite_horizon {γ K : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (hγ : 2 * δ ≤ γ)
    {G : ℝ≥0} (hG : 1 ≤ G) (hLip : LipschitzWith G T'.toHomeomorph.symm)
    (η : M → Eu du → Eu ds)
    (hη : ∀ x ∈ C.reg, C.chartUnstable x = {p | p.2 = η x p.1} ∧ η x 0 = 0 ∧
      ContDiff ℝ 1 (η x) ∧ LipschitzWith 1 (η x))
    (hBack : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ∀ q ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i p - C.bwd x i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖)
    (hSmooth : ∀ x ∈ C.reg, ∀ y ∈ C.reg,
      ContDiffOn ℝ 1 ((C.chart x).symm ∘ C.chart y)
        ((C.chart y).source ∩ (C.chart y) ⁻¹' (C.chart x).target))
    {y₁ y₂ : M} {g₁ g₂ : Eu du → Eu ds} {a₁ a₂ : Eu du}
    (W₁ : UnstablePlaqueInChart C x y₁ τ g₁) (W₂ : UnstablePlaqueInChart C x y₂ τ g₂)
    (hy₁ : y₁ ∈ C.pesinSet τ) (hy₂ : y₂ ∈ C.pesinSet τ)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) (hK : ‖fderiv ℝ g₁ a₁‖ ≤ K)
    (ha₁ : ‖a₁‖ < τ / 2) (ha₂ : ‖a₂‖ < τ / 2)
    {N : ℕ} (hNear : 4 * τ⁻¹ ^ 2 * ((G : ℝ) * Real.exp (2 * δ)) ^ N *
        dist (C.chart x (a₁, g₁ a₁)) (C.chart x (a₂, g₂ a₂)) < 1) :
    let d := dist (C.chart x (a₁, g₁ a₁)) (C.chart x (a₂, g₂ a₂))
    let k := Real.exp δ + 2 * δ
    let q := Real.exp (-(γ - 2 * δ))
    let B := ((G : ℝ) * Real.exp δ) ^ C.α₂
    ‖fderiv ℝ g₁ a₁ - fderiv ℝ g₂ a₂‖ ≤ (1 + K) * 2 *
      (2 * (2 * τ⁻¹ ^ 2) * (k * q) ^ N +
        2 * (δ * (τ⁻¹ ^ C.α₂) * B) * (2 * τ⁻¹ ^ 2) * ((k + 1) * B) ^ N * d ^ C.α₂) := by
  let d := dist (C.chart x (a₁, g₁ a₁)) (C.chart x (a₂, g₂ a₂))
  let k := Real.exp δ + 2 * δ
  let q := Real.exp (-(γ - 2 * δ))
  let B := ((G : ℝ) * Real.exp δ) ^ C.α₂
  let R := 2 * (2 * τ⁻¹ ^ 2) * (k * q) ^ N +
        2 * (δ * (τ⁻¹ ^ C.α₂) * B) * (2 * τ⁻¹ ^ 2) * ((k + 1) * B) ^ N * d ^ C.α₂
  have hNear' : 4 * τ⁻¹ ^ 2 * ((G : ℝ) * Real.exp (2 * δ)) ^ N *
      dist (C.chart y₁ (W₁.sourceParam a₁)) (C.chart y₂ (W₂.sourceParam a₂)) < 1 := by
    rwa [W₁.chart_sourceParam hτ hy₁ ha₁, W₂.chart_sourceParam hτ hy₂ ha₂]
  obtain ⟨⟨hQ, hQE⟩, hCompare⟩ := norm_residual_of_finite_chart_tracking (I := I)
    C hτ hδ hγ hG hLip η hη hBack hSmooth hy₁ hy₂ (W₁.sourceParam_mem a₁)
    (W₁.sourceParam_norm_lt ha₁).le W₂.sourceParam_contDiff W₂.sourceParam_lipschitz
    W₂.sourceParam_mem (W₂.sourceParam_norm_lt ha₂).le hNear'
  have hη₁ : η y₁ = W₁.η := by
    funext t
    have hh : (t, W₁.η t) ∈ C.chartUnstable y₁ := by rw [W₁.source_graph]; rfl
    rw [(hη _ hy₁.1).1] at hh
    exact hh.symm
  have hR : 0 ≤ R := by
    have hG₀ : 0 ≤ (G : ℝ) := NNReal.coe_nonneg G
    dsimp [R, k, q, B, d]
    positivity
  change ‖fderiv ℝ g₁ a₁ - fderiv ℝ g₂ a₂‖ ≤ (1 + K) * 2 * R
  refine norm_slope_sub_le_of_residual W₁ W₂ hτ hy₁ hy₂ hg₁ hg₂ ha₂
    (hSmooth _ hy₁.1 _ hy₂.1) ⟨_, hQ, hQE⟩ hK hR ?_
  intro u
  have h := hCompare u
  rw [hη₁, W₁.chart_sourceParam hτ hy₁ ha₁, W₂.chart_sourceParam hτ hy₂ ha₂] at h
  exact h

end RenormalisationCLT.Pesin.Maldonado
