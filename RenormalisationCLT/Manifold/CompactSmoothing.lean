import RenormalisationCLT.Manifold.ChartPullbackBounds
import RenormalisationCLT.Manifold.EuclideanSmoothing
import RenormalisationCLT.Manifold.HolderExtension
import RenormalisationCLT.Manifold.WhitneyMetric
import RenormalisationCLT.Section2EM
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Quantitative smooth approximation on a compact Riemannian manifold. -/

open Bundle MeasureTheory Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

set_option maxHeartbeats 800000 in
/-- Smoothing at scale `r` approximates a `b`-Hölder function to order
`r^b` in supremum norm and costs at most a fixed multiple of `r^(-(k+1))`
in the higher-order chart norm. -/
theorem CompactChartCover.exists_smooth_approximation
    (C : CompactChartCover I M) (k : ℕ) {b θ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hθ : θ ≤ 1) :
    ∃ K ≥ (1 : ℝ), ∀ (f : M → ℝ) {A : ℝ}, HolderNormLE b f A →
      ∀ r ∈ Ioc (0 : ℝ) 1, ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧
        (∀ x, |g x - f x| ≤ K * A * r ^ b) ∧
        C.normLE k θ g (K * A / r ^ (k + 1)) := by
  classical
  obtain ⟨ι, hι, he⟩ := exists_smooth_embedding_controls_dist (I := I) (M := M)
  let := hι
  obtain ⟨e, D, hD, he, hDist⟩ := he
  let F := ι → E × ℝ
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let ν : Measure F := (Module.Free.chooseBasis ℝ F).addHaar
  let : ν.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar _
  obtain ⟨B, hB, hPull⟩ := C.exists_pullback_norm_bound he k hθ
  obtain ⟨Aker, hAker, hApprox⟩ := exists_smoothApprox_with_derivative_bounds ν
  obtain ⟨Bker, hBker⟩ := Finite.bddAbove_range (fun j : Fin (k + 2) => Aker j)
  let B₁ := max 1 Bker
  let K := max 1 (max (D ^ b) (B * B₁))
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hB₁ : 0 ≤ B₁ := zero_le_one.trans (le_max_left _ _)
  have hBk : B * B₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hDk : D ^ b ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨K, le_max_left _ _, fun f A hf r hr => ?_⟩
  obtain ⟨a, H, ha, hH, hA, hSup, hHol⟩ := hf
  have hHA : H ≤ A := by linarith
  have hA₀ : 0 ≤ A := hH.trans hHA
  obtain ⟨u, hEq, hu, hHu⟩ := exists_bounded_holder_extension e f
    (mul_nonneg hH (Real.rpow_nonneg hD₀ _)) hb hb₁
    (fun x => (hSup x).trans (by linarith)) (fun x y => by
      have hpow := Real.rpow_le_rpow dist_nonneg (hDist x y) hb.le
      rw [Real.mul_rpow hD₀ dist_nonneg] at hpow
      exact (hHol x y).trans ((mul_le_mul_of_nonneg_left hpow hH).trans_eq (by ring)))
  have huCont : Continuous u := isHolder_continuous hb
    ⟨A + H * D ^ b, A, H * D ^ b, hA₀, mul_nonneg hH (Real.rpow_nonneg hD₀ _),
      le_rfl, hu, hHu⟩
  obtain ⟨g, hg, hError, hDeriv⟩ := hApprox u huCont
    (mul_nonneg hH (Real.rpow_nonneg hD₀ _)) hb
    (fun x => by simpa only [Real.norm_eq_abs] using hu x)
    (fun x y => by simpa only [Real.dist_eq] using hHu x y) r hr.1
  have hL : 0 ≤ A * B₁ / r ^ (k + 1) :=
    div_nonneg (mul_nonneg hA₀ hB₁) (pow_nonneg hr.1.le _)
  have hDeriveBound (j : ℕ) (hj : j ≤ k + 1) (p : F) :
      ‖iteratedFDeriv ℝ j g p‖ ≤ A * B₁ / r ^ (k + 1) := by
    have hjK : Aker j ≤ B₁ :=
      (hBker (mem_range_self (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 2)))).trans (le_max_right _ _)
    have hrj : 0 < r ^ j := pow_pos hr.1 _
    calc
      _ ≤ A * (Aker j / r ^ j) := hDeriv j p
      _ ≤ A * (B₁ / r ^ (k + 1)) := mul_le_mul_of_nonneg_left
        (div_le_div₀ hB₁ hjK (pow_pos hr.1 _) (pow_le_pow_of_le_one hr.1.le hr.2 hj))
        hA₀
      _ = _ := by rw [mul_div_assoc]
  have hNorm := hPull g hg _ hL hDeriveBound
  refine ⟨g ∘ e, hg.contMDiff.comp he, ?_, ?_⟩
  · intro x
    have hErr := hError (e x)
    rw [hEq x, Real.dist_eq] at hErr
    exact hErr.trans (mul_le_mul_of_nonneg_right
      (by
        calc
          _ ≤ A * D ^ b := mul_le_mul_of_nonneg_right hHA (Real.rpow_nonneg hD₀ _)
          _ ≤ A * K := mul_le_mul_of_nonneg_left hDk hA₀
          _ = _ := mul_comm _ _) (Real.rpow_nonneg hr.1.le _))
  · obtain ⟨hNonneg, hSmooth, hSup, hLocal, hθLocal⟩ := hNorm
    have hRate : B * (A * B₁ / r ^ (k + 1)) ≤ K * A / r ^ (k + 1) := by
      calc
        _ = (B * B₁ * A) / r ^ (k + 1) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBk hA₀) (pow_nonneg hr.1.le _)
    exact ⟨hNonneg.trans hRate, hSmooth, fun x => (hSup x).trans hRate,
      fun i j hj p hp => (hLocal i j hj p hp).trans hRate,
      fun h i p hp q hq => (hθLocal h i p hp q hq).trans
        (mul_le_mul_of_nonneg_right hRate (Real.rpow_nonneg dist_nonneg _))⟩

end RenormalisationCLT.Manifold
