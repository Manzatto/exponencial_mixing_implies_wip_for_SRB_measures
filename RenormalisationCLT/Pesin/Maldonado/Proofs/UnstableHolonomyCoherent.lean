import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyAnchored
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBAffineTransitions

/-! Absolute continuity of unstable holonomy in coherent Pesin charts. -/

open Set Filter Topology Metric MeasureTheory MeasureTheory.Measure Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 750000

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam : ℝ} {du ds : ℕ}

/-- On a sufficiently small box of a coherent Pesin block, the unstable
holonomy between parallel slices is absolutely continuous on every compact
transverse domain covered by the interior chart plaques. -/
theorem exists_absolutelyContinuous_coherent_unstable_holonomy
    {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C →
      HasFullHolderCharts C.toLocalLyapunovCharts β →
      0 < C.K⁻¹ - δ → 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∀ γ : ℝ, (4 + 2 * β⁻¹) * δ + 3 * δ < γ →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
        ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖) →
      ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Ioo 0 τ₀, ∃ ε > (0 : ℝ),
        ∀ z ∈ C.pesinSet τ, ∀ a₁ a₂ : Eu du, ∀ c : Eu ds, ∀ r R : ℝ,
          0 < r → r < R → (∀ b ∈ ball c R, (a₁, b) ∈ (C.chart z).source) →
          ∀ (U V : Set (Eu ds)), IsCompact U → IsCompact V → U ⊆ closedBall c (r / 2) →
          ∀ h : Eu ds → Eu ds, Measurable h → ContinuousOn h U → V ⊆ h '' U →
          (∀ b ∈ U, (a₂, h b) ∈ (C.chart z).source) →
          (∀ b ∈ U, ∃ w ∈ C.pesinSet τ, dist w z < ε ∧
            ∃ p q : Coord du ds, p ∈ C.chartUnstable w ∧ q ∈ C.chartUnstable w ∧
              ‖p‖ ≤ τ / 2 ∧ ‖q‖ ≤ τ / 2 ∧ ‖p - q‖ ≤ τ ^ 3 / 8 ∧
              C.chart w p = C.chart z (a₁, b) ∧ C.chart w q = C.chart z (a₂, h b)) →
          (volume.restrict V : Measure (Eu ds)) ≪ (volume.restrict U).map h := by
  obtain ⟨δ₀, hδ₀, hAnc⟩ := exists_absolutelyContinuous_anchored_unstable_holonomy
    (T := T) (μ := μ) (du := du) (ds := ds) hβ hlam
  refine ⟨δ₀, hδ₀, fun δ hδ C hCoherent hCollar hFull hK hBudget γ hγ hBack => ?_⟩
  obtain ⟨τ₀, hτ₀, hTransitions⟩ := exists_affine_transitions_of_coherent (I := I) hCoherent
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  obtain ⟨ε, hε, B, hB, hTransition⟩ := hTransitions τ hτ
  have hContinuous : ContinuousAt (fun s : ℝ => B * s ^ C.α₂) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inr C.α₂_pos.le)).const_mul B
  have hSmall : ∀ᶠ s : ℝ in 𝓝 0, B * s ^ C.α₂ < 1 / 4 :=
    hContinuous.eventually_lt_const (by simp [Real.zero_rpow C.α₂_pos.ne'])
  obtain ⟨ε', hε', hRange⟩ := Metric.mem_nhds_iff.mp hSmall
  refine ⟨min ε ε', lt_min hε hε', fun z hz a₁ a₂ c r R hr hR hSrc U V hU hV hCore h hh hCont hImage hTar hAnchor => ?_⟩
  obtain ⟨cOrd, frame, hFrame, _, _, _⟩ := hCoherent
  have hAffine : HasAffineCharts (I := I) C := fun x hx => ⟨cOrd ⟨x, hx⟩, frame ⟨x, hx⟩, hFrame ⟨x, hx⟩⟩
  apply hAnc δ hδ C hAffine hCollar hFull hK hBudget γ hγ hBack τ hτ.1 z hz.1 a₁ a₂ c r R hr hR hSrc
    U V hU hV hCore h hh hCont hImage hTar
  intro b hb
  obtain ⟨w, hw, hClose, p, q, hp, hq, hp₀, hq₀, hGap, hP, hQ⟩ := hAnchor b hb
  obtain ⟨A, v, hA, _, hEq⟩ := hTransition z hz w hw
    (by rw [dist_comm]; exact hClose.trans_le (min_le_left _ _))
  have hSmall' : B * dist z w ^ C.α₂ < 1 / 4 := hRange (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact hClose.trans_le (min_le_right _ _)))
  have hRead {u : Coord du ds} (hu : ‖u‖ ≤ τ / 2) {p' : Coord du ds}
      (hp' : p' ∈ (C.chart z).source) (he : C.chart w u = C.chart z p') :
      A u + v = p' := by
    have hu' : u ∈ (C.chart w).source := C.ball_subset_source _ hw.1
      (mem_ball_zero_iff.mpr (hu.trans_lt ((half_lt_self hτ.1).trans_le hw.2)))
    exact (C.chart z).injOn (hEq u hu').1 hp' ((hEq u hu').2.1.trans he)
  have hb' : b ∈ ball c R := mem_ball.mpr <| (mem_closedBall.mp (hCore hb)).trans_lt (by linarith)
  exact ⟨w, hw, A.toContinuousLinearMap, v, p, q, hA.trans hSmall'.le,
    fun u hu => ⟨(hEq u hu).1, (hEq u hu).2.1⟩, hp, hq, hp₀, hq₀, hGap,
    hRead hp₀ (hSrc b hb') hP, hRead hq₀ (hTar b hb) hQ⟩

end RenormalisationCLT.Pesin.Maldonado
