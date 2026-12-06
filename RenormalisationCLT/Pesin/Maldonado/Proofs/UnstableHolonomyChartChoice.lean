import RenormalisationCLT.Pesin.Maldonado.Proofs.ManifoldCharts
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2

/-! Chart choices for absolute continuity of the unstable lamination. -/

open Set MeasureTheory Manifold Bundle
open scoped ContDiff Manifold NNReal

noncomputable section

set_option maxHeartbeats 500000

namespace RenormalisationCLT.Pesin.Maldonado

/-- The tempering precision can meet the requirements of the transverse
graph transform, the intrinsic packing scale, and backward contraction
simultaneously. -/
theorem exists_unstableHolonomy_precision {β lam K₀ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hK₀ : 1 ≤ K₀) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      δ < K₀⁻¹ ∧ 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 ∧
        (4 + 2 * β⁻¹) * δ + 3 * δ < lam - Real.sqrt δ ∧ lam / 2 ≤ lam - Real.sqrt δ - 2 * δ := by
  let B := 7 + 2 * β⁻¹
  let q := Real.exp (-lam / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₂ : 2 ≤ B := by dsimp [B]; linarith [inv_nonneg.mpr hβ.le]
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let δ₀ := min (min ((lam / 4) ^ 2) (lam / (4 * B))) (min ((1 - q) / 4) K₀⁻¹)
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (div_pos (sub_pos.mpr hq) (by norm_num)) (inv_pos.mpr (zero_lt_one.trans_le hK₀)))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  have hRight := hδ.2.trans_le (min_le_right _ _)
  have hLeft := hδ.2.trans_le (min_le_left _ _)
  have hSqrt : Real.sqrt δ < lam / 4 :=
    (Real.sqrt_lt' (by positivity)).mpr (hLeft.trans_le (min_le_left _ _))
  have hSmall : B * δ < lam / 4 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hB)).mp
      (hLeft.trans_le (min_le_right _ _))
    linarith only [h, show δ * (4 * B) = 4 * (B * δ) by ring]
  have hQ : Real.exp (-lam + Real.sqrt δ) ≤ q := Real.exp_le_exp.mpr (show -lam + Real.sqrt δ ≤ -lam / 2 by linarith)
  have hPos : 0 < 1 - Real.exp (-lam + Real.sqrt δ) := sub_pos.mpr (hQ.trans_lt hq)
  have hBudget : 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ hPos).mpr
    have h := hRight.trans_le (min_le_left _ _)
    linarith only [h, hQ]
  refine ⟨hRight.trans_le (min_le_right _ _), by linarith only [hBudget], ?_, ?_⟩
  · have hA : (4 + 2 * β⁻¹) * δ + 3 * δ = B * δ := by dsimp [B]; ring
    rw [hA]
    linarith only [hSmall, hSqrt, hlam]
  · have h₂ := mul_le_mul_of_nonneg_right hB₂ hδ.1.le
    linarith only [hSmall, h₂, hSqrt]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- An ergodic measure with a smallest positive exponent has coherent,
collared charts with all the quantitative inputs for unstable holonomy. -/
theorem exists_lyapunovCharts_for_unstableHolonomy_below {β : ℝ} (T : C1PlusHolderDiffeo I M β)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    {lam : ℝ} (hlam : IsSmallestPositiveExponent I T μ lam)
    (δMax : ℕ → ℕ → ℝ) (hδMax : ∀ du ds, 0 < δMax du ds) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧
      ∃ δ ∈ Ioo 0 (δMax du ds), ∃ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasCoherentAffineCharts (I := I) C ∧ HasCollaredAffineCharts (I := I) C ∧
        HasFullHolderCharts C.toLocalLyapunovCharts β ∧
        0 < C.K⁻¹ - δ ∧ 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 ∧
        ∃ γ : ℝ, (4 + 2 * β⁻¹) * δ + 3 * δ < γ ∧ lam / 2 ≤ γ - 2 * δ ∧
          (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ‖p‖ ≤ ‖p.1‖) ∧
          (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
            ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖) := by
  obtain ⟨du, ds, hdu, hDim, K₀, hK₀, δC, hδC, hCharts⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent_with_uniform_K T μ hμ herg lam hlam
  obtain ⟨δP, hδP, hPrecision⟩ := exists_unstableHolonomy_precision T.β_pos hlam.1 hK₀
  obtain ⟨δU, hδU, hUnstable⟩ := unstable_manifold_theorem_proof (M := M) lam hlam.1
  let Δ := min (min δC δP) (min δU (δMax du ds))
  have hΔ : 0 < Δ := lt_min (lt_min hδC hδP) (lt_min hδU (hδMax du ds))
  let δ := Δ / 2
  have hδ : 0 < δ := half_pos hΔ
  have hδΔ : δ < Δ := half_lt_self hΔ
  have hδLeft := hδΔ.trans_le (min_le_left _ _)
  have hδRight := hδΔ.trans_le (min_le_right _ _)
  obtain ⟨C, _, hFull, hCoherent, hCollar, hK⟩ :=
    hCharts δ ⟨hδ, hδLeft.trans_le (min_le_left _ _)⟩
  obtain ⟨hInv, hBudget, hRate, hRate'⟩ := hPrecision δ ⟨hδ, hδLeft.trans_le (min_le_right _ _)⟩
  obtain ⟨_, _, _, hGraphs⟩ :=
    hUnstable δ ⟨hδ, hδRight.trans_le (min_le_left _ _)⟩ T.toHomeomorph μ du ds C
  have hK' : 0 < C.K⁻¹ - δ := sub_pos.mpr <|
    hInv.trans_le (inv_anti₀ (zero_lt_one.trans_le C.one_le_K) hK)
  refine ⟨du, ds, hdu, hDim, δ, ⟨hδ, hδRight.trans_le (min_le_right _ _)⟩, C,
    hCoherent, hCollar, hFull, hK', hBudget, lam - Real.sqrt δ, hRate, hRate', ?_, ?_⟩
  · intro w hw p hp
    obtain ⟨g, hG, hZero, _, hLip, _, _⟩ := hGraphs w hw
    have hRead : p.2 = g p.1 := by rwa [hG] at hp
    have h := hLip.dist_le_mul p.1 0
    rw [← hRead, hZero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h
    exact max_le le_rfl h
  · intro w hw p hp q hq n
    obtain ⟨_, _, _, _, _, _, hBack⟩ := hGraphs w hw
    rw [show -(lam - Real.sqrt δ) = -lam + Real.sqrt δ by ring]
    exact hBack p hp q hq n

end RenormalisationCLT.Pesin.Maldonado
