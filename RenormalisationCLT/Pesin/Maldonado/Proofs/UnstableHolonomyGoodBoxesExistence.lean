import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesComplete
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSScales

import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGoodBoxProduct
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyScales

/-! Good-box covers with product references on all their compact horizontal windows. -/

open Set Filter Topology Metric MeasureTheory MeasureTheory.Measure Manifold Bundle
open scoped ENNReal ContDiff Manifold

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [StandardBorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
  {lam : ℝ} {du ds : ℕ}

/-- Good boxes of arbitrarily high mass admit compact product windows with
ambient-volume domination, regardless of whether the original invariant
measure is known to be SRB. -/
theorem exists_goodBoxes_with_compact_product_references
    {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C →
      HasFullHolderCharts C.toLocalLyapunovCharts β → 0 < du →
      0 < C.K⁻¹ - δ → 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∀ γ : ℝ, (4 + 2 * β⁻¹) * δ + 3 * δ < γ → lam / 2 ≤ γ - 2 * δ →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ‖p‖ ≤ ‖p.1‖) →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
        ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖) →
      ∀ ξMax : ℝ → ℝ, (∀ τ > (0 : ℝ), 0 < ξMax τ) →
      ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ α > (0 : ℝ), ∃ ξ > (0 : ℝ), ∃ r > (0 : ℝ),
        ∃ l > (0 : ℝ), ∃ D > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∃ B : BoxFamily M du ds,
          r ≤ ξ ∧ ξ < ξMax τ ∧ IsGoodBoxFamily C τ ε D α l r ξ B ∧
          (∀ i : Fin B.N, ∀ y ∈ B.centerCore i, ∃ g,
            IsC1Hol α H g ∧ BoxFamily.PlaqueChartData C B ξ r τ i y g) ∧
          ∀ (i : Fin B.N) {W : Set (Eu du)}, IsCompact W →
          W ⊆ chartCube (B.c i).1 ξ → (B.c i).1 ∈ W →
            ∃ (S : Set (Eu ds)) (φ : S × W → M) (Φ : Eu ds × Eu du → M),
              IsCompact S ∧ Continuous φ ∧ Function.Injective φ ∧ Measurable Φ ∧
              (∀ p : S × W, Φ (p.1.val, p.2.val) = φ p) ∧
              (μH[(Module.finrank ℝ E : ℝ)]).restrict (range φ) ≪
                (((volume : Measure (Eu ds)).restrict S).prod ((volume : Measure (Eu du)).restrict W)).map Φ ∧
              (∀ a : S, ∃ w ∈ B.centerCore i, range (fun b : W => φ (a, b)) =
                B.plaqueOf C ξ r τ i w ∩ {y | ((C.chart (B.z i)).symm y).1 ∈ W}) ∧
              (∀ w ∈ B.centerCore i, ∃ a : S, range (fun b : W => φ (a, b)) =
                B.plaqueOf C ξ r τ i w ∩ {y | ((C.chart (B.z i)).symm y).1 ∈ W}) ∧
              ∀ p : S × W, ((C.chart (B.z i)).symm (φ p)).1 = p.2.val := by
  obtain ⟨δG, hδG, hGeom⟩ := exists_goodBoxes_geometry_of_coherent_below (T := T) (μ := μ) hlam
  obtain ⟨δP, hδP, hProduct⟩ := exists_unstable_goodBox_product_reference
    (T := T) (μ := μ) (du := du) (ds := ds) hβ hlam
  refine ⟨min δG δP, lt_min hδG hδP, ?_⟩
  intro δ hδ C hCoherent hCollar hFull hdu hK hBudget γ hγ hRate hCone hBack ξMax hξMax ε hε
  obtain ⟨τ₀, hτ₀, hP⟩ := hProduct δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ C
    hCoherent hCollar hFull hK hBudget γ hγ hRate hCone hBack
  obtain ⟨α, hα, hGeom'⟩ := hGeom δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    du ds C hCoherent hdu 1 one_pos
  obtain ⟨τ, hτ, D, hD, H, hH, S₀, hS₀, hComplete⟩ := hGeom' ε hε τ₀ hτ₀
  obtain ⟨ε₀, hε₀, hP'⟩ := hP τ hτ
  obtain ⟨l, r, ξ, hs⟩ := exists_boxScales_of_pos hα.1
  have ht : 0 < min (τ / 2) (τ ^ 3 / 8) := lt_min (by positivity [hτ.1]) (by positivity [hτ.1])
  have hTiny : Tendsto (fun n => τ⁻¹ * (τ⁻¹ * (2 * ξ n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((hs.2.1.const_mul 2).const_mul τ⁻¹).const_mul τ⁻¹
  have hDist : Tendsto (fun n => τ⁻¹ * ((2 * τ⁻¹ ^ 2 + 1) * ξ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hs.2.1.const_mul (2 * τ⁻¹ ^ 2 + 1)).const_mul τ⁻¹
  have hWidth : Tendsto (fun n => (2 * τ⁻¹ ^ 2 + 3) * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.1.const_mul (2 * τ⁻¹ ^ 2 + 3)
  have hEvent := hComplete l r ξ hs
  have hSelect : ∀ᶠ n in atTop, _ := hs.eventually_width_le_radius
  obtain ⟨n, hBoxes, hrξ, hξCap, hT, hDist', hW⟩ := (hEvent.and (hSelect.and
    ((hs.2.1.eventually_lt_const (hξMax τ hτ.1)).and
      ((hTiny.eventually_lt_const ht).and ((hDist.eventually_lt_const hε₀).and
        (hWidth.eventually_lt_const (half_pos hτ.1))))))).exists
  obtain ⟨B, hB, _, hGraphs⟩ := hBoxes
  obtain ⟨hl, hr, hξ⟩ := hs.1 n
  have hG (i : Fin B.N) (y : M) (hy : y ∈ B.centerCore i) :
      ∃ g, BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g := by
    obtain ⟨g, _, hData, _⟩ := hGraphs i y (hB.centerCore_subset i hy)
    exact ⟨g, hData⟩
  refine ⟨τ, hτ.1, α, hα.1, ξ n, hξ, r n, hr, l n, hl, D, hD, H, hH, B, hrξ, hξCap, hB, ?_, ?_⟩
  · intro i y hy
    obtain ⟨g, hg, hData, _⟩ := hGraphs i y (hB.centerCore_subset i hy)
    exact ⟨g, hg, hData⟩
  · intro i W hW' hWSub hBase
    have hZ := hB.center_mem i
    have hWnorm : ‖B.c i‖ + 3 * r n < τ / 2 := by
      calc
        _ ≤ (2 * τ⁻¹ ^ 2 + 3) * ξ n := by
          rw [add_mul]
          exact add_le_add (hB.norm_c_lt i).le (mul_le_mul_of_nonneg_left hrξ (by norm_num))
        _ < _ := hW
    have hSmallH (a : Eu du) (ha : a ∈ W) : ‖a‖ < τ / 2 := by
      have hA := norm_le_norm_sub_add a (B.c i).1
      have hDif := mem_ball.mp (chartCube_subset_ball _ hξ (hWSub ha))
      have hx := norm_fst_le (B.c i)
      rw [dist_eq_norm] at hDif
      have hW₀ : ‖B.c i‖ + ξ n < τ / 2 := by
        have h := hB.norm_c_lt i
        nlinarith only [h, hW, hξ]
      linarith
    have hV (b : Eu ds) (hb : b ∈ ball (B.c i).2 (3 * r n)) :
        ‖((B.c i).1, b)‖ < τ := by
      have hB' := norm_le_norm_sub_add b (B.c i).2
      have hB₂ := mem_ball.mp hb
      rw [dist_eq_norm] at hB₂
      rw [Prod.norm_def, max_lt_iff]
      exact ⟨(norm_fst_le (B.c i)).trans_lt (by linarith only [hr, hWnorm, hτ.1]),
        by linarith only [hB', hB₂, norm_snd_le (B.c i), hWnorm, hτ.1]⟩
    have hRect : W ×ˢ closure (chartCube (B.c i).2 (r n)) ⊆ ball 0 τ := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have hb' := closure_minimal ((chartCube_subset_ball _ hr).trans ball_subset_closedBall)
        isClosed_closedBall hb
      have hb'' : b ∈ ball (B.c i).2 (3 * r n) :=
        mem_ball.mpr ((mem_closedBall.mp hb').trans_lt (by linarith only [hr]))
      have hB₂ := norm_snd_le ((B.c i).1, b)
      apply mem_ball_zero_iff.mpr
      rw [Prod.norm_def, max_lt_iff]
      exact ⟨(hSmallH a ha).trans (half_lt_self hτ.1), hB₂.trans_lt (hV b hb'')⟩
    exact hP' hB hξ hr hrξ hT.le hDist' i hW' hWSub hBase hSmallH hRect (fun b hb =>
      C.ball_subset_source _ hZ.1 (mem_ball_zero_iff.mpr ((hV b hb).trans_le hZ.2))) (hG i)

end RenormalisationCLT.Pesin.Maldonado
