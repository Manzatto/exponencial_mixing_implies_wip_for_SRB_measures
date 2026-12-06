import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesLeafUniform
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesP8

/-! Uniform normalized leaf volume for small boxes with nearly horizontal plaques. -/

open Set Metric Filter MeasureTheory Topology Manifold Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

private theorem exists_leaf_norm_accuracy (du : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ((1 + s) / (1 - s)) ^ (2 * du) ≤ 1 + η := by
  let q (s : ℝ) := ((1 + s) / (1 - s)) ^ (2 * du)
  have hQ : ContinuousAt q 0 := by
    apply ContinuousAt.pow
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by
        change (1 : ℝ) - 0 ≠ 0
        rw [sub_zero]
        exact one_ne_zero)
  have hSmall : ∀ᶠ s in 𝓝 (0 : ℝ), q s < 1 + η := by
    exact hQ.eventually_lt_const (by simpa [q] using (lt_add_of_pos_right (1 : ℝ) hη))
  obtain ⟨ρ, hρ, hBound⟩ := Metric.mem_nhds_iff.mp hSmall
  let s := min ρ 1 / 2
  have hs : 0 < s := half_pos (lt_min hρ zero_lt_one)
  have hsρ : s < ρ := (half_lt_self (lt_min hρ zero_lt_one)).trans_le (min_le_left _ _)
  have hs₁ : s < 1 := (half_lt_self (lt_min hρ zero_lt_one)).trans_le (min_le_right _ _)
  exact ⟨s, ⟨hs, hs₁⟩, (hBound (mem_ball_zero_iff.mpr (by simpa [Real.norm_eq_abs, abs_of_pos hs] using hsρ))).le⟩

/-- In a fixed coherent block, every sufficiently small box and every plaque
of sufficiently small slope satisfy the same normalized leaf-volume estimate. -/
theorem exists_uniform_leafVolumeComparison_of_coherent
    (hC : HasCoherentAffineCharts (I := I) C) {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ ε > 0, ∃ ℓ > 0,
      ∀ (B : BoxFamily M du ds) (i : Fin B.N), B.z i ∈ C.pesinSet τ →
      ∀ {ξ r : ℝ}, B.hat ξ r i ⊆ ball 0 ε →
      ∀ {y : M} {g : Eu du → Eu ds},
        ((C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ g) →
        ContDiff ℝ 1 g →
        MapsTo g (chartCube (B.c i).1 ξ) (chartCube (B.c i).2 r) →
        (∀ a ∈ chartCube (B.c i).1 ξ, ‖fderiv ℝ g a‖ ≤ ℓ) →
      ∀ {A : Set M}, MeasurableSet A → A ⊆ B.box C ξ r i →
      ApproxMul (1 + η)
        (μH[(du : ℝ)] (A ∩ B.plaqueOf C ξ r τ i y) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i y))
        (volume {a | a ∈ chartCube (B.c i).1 ξ ∧ (a, g a) ∈ (C.chart (B.z i)).symm '' A} /
          volume (chartCube (B.c i).1 ξ)) := by
  obtain ⟨s, hs, hBudget⟩ := exists_leaf_norm_accuracy du hη
  obtain ⟨τ₀, hτ₀, hUniform⟩ := exists_uniform_boxChart_metric_comparison hC hs.1
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  obtain ⟨ε, hε, hMetric⟩ := hUniform τ hτ
  let ℓ := τ ^ 2 * s
  have hℓ : 0 < ℓ := mul_pos (sq_pos_of_pos hτ.1) hs.1
  refine ⟨ε, hε.1, ℓ, hℓ, fun B i hx ξ r hSmall y g hGraph hg hIn hD A hA hABox => ?_⟩
  let e := C.chart (B.z i)
  have hSrc : B.hat ξ r i ⊆ e.source :=
    hSmall.trans ((ball_subset_ball (hε.2.le.trans hx.2)).trans (C.ball_subset_source (B.z i) hx.1))
  have hAT : A ⊆ e.target := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := hABox ha
    exact e.map_source (hSrc hp)
  obtain ⟨hSmooth, hInj, hLower, hUpper, hMetric'⟩ := hMetric (B.z i) hx
  refine approxMul_normalized_plaqueVolume_of_chartMetric e hSrc hSmooth hInj hg hIn
    hτ.1 (inv_nonneg.mpr hτ.1.le) hs.1.le hs.2 hη.le hLower hUpper hD ?_ hBudget
    (fun p hp => hMetric' p (mem_ball_zero_iff.mp (hSmall hp)))
    (BoxFamily.plaqueOf_eq_image_graph hSrc hGraph) hAT (BoxFamily.measurableSet_in_boxChart hSrc hA hABox)
  apply le_of_eq
  dsimp [ℓ]
  field_simp [hτ.1.ne']

end RenormalisationCLT.Pesin.Maldonado
