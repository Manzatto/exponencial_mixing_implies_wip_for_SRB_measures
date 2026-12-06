import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstableDynamics
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits

/-! Backward contraction of pairs of points on one unstable plaque. -/

open Set Metric MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ : ℝ}

/-- On an unstable plaque, every pair of points contracts under backward
iteration. Smaller centered plaques map into the corresponding plaques
at the backward center with exponentially decreasing coordinate radius. -/
theorem unstable_plaque_backward_dynamics_with_rates (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, lam / 2 ≤ lam - Real.sqrt δ - δ ∧
      ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg,
      (∀ y ∈ C.localUnstable x (C.rad x), ∀ y' ∈ C.localUnstable x (C.rad x),
        ∀ n : ℕ, dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] y') ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-(lam - Real.sqrt δ - δ) * n) * dist y y') ∧
      (∀ r ≤ C.rad x, ∀ n : ℕ, (⇑T.symm)^[n] '' C.localUnstable x r ⊆
          C.localUnstable ((⇑T.symm)^[n] x) (Real.exp (-(lam - Real.sqrt δ) * n) * r)) := by
  obtain ⟨δ₀, hδ₀, hgraph⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  refine ⟨min δ₀ (min (lam / 4) ((lam / 4) ^ 2)), by positivity, ?_⟩
  intro δ hδ
  let γ := lam - Real.sqrt δ
  have hγeq : -γ = -lam + Real.sqrt δ := by dsimp [γ]; ring
  have hδQuarter : δ ≤ lam / 4 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsqrt : Real.sqrt δ ≤ lam / 4 := Real.sqrt_le_iff.mpr ⟨by positivity,
    hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hγ : δ ≤ γ := by dsimp [γ]; linarith
  have hRate : lam / 2 ≤ γ - δ := by dsimp [γ]; linarith
  refine ⟨hRate, ?_⟩
  intro T μ du ds C x hx
  obtain ⟨_, _, _, hgraphs⟩ :=
    hgraph δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C
  obtain ⟨η, hη, hη0, _, hLip, _, hPair⟩ := hgraphs x hx
  have hzero : (0 : Coord du ds) ∈ C.chartUnstable x := by
    rw [hη]
    exact hη0.symm
  have hNorm (p : Coord du ds) (hp : p ∈ C.chartUnstable x) : ‖p‖ = ‖p.1‖ := by
    have hpη : p.2 = η p.1 := by simpa only [hη, mem_ofPred_eq] using hp
    rw [ChartA.norm_coord, max_eq_left]
    rw [hpη]
    simpa [hη0] using hLip.dist_le_mul p.1 0
  have hDecay (p : Coord du ds) (hp : p ∈ C.chartUnstable x) (n : ℕ) :
      ‖C.bwd x n p‖ ≤ Real.exp (-γ * n) * ‖p‖ := by
    simpa only [bwd_zero_of_chart C x n, sub_zero, hγeq] using hPair p hp 0 hzero n
  have hBall (p : Coord du ds) (hp : p ∈ C.chartUnstable x)
      (hr : ‖p.1‖ < C.rad x) (k : ℕ) :
      C.bwd x k p ∈ ball 0 (C.rad ((⇑T.symm)^[k] x)) := by
    rw [mem_ball, dist_zero_right]
    have hExp : Real.exp (-γ * k) ≤ Real.exp (-δ * k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg k))
    calc
      _ ≤ Real.exp (-δ * k) * ‖p‖ := (hDecay p hp k).trans
        (mul_le_mul_of_nonneg_right hExp (norm_nonneg p))
      _ < Real.exp (-δ * k) * C.rad x :=
        mul_lt_mul_of_pos_left ((hNorm p hp).trans_lt hr) (Real.exp_pos _)
      _ ≤ _ := C.rad_symm_iterate_lower hx k
  refine ⟨?_, ?_⟩
  swap
  · intro r hr n y hy
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hy
    refine ⟨C.bwd x n p, ⟨bwd_mem_chartUnstableAtRate C x hp.1 n, ?_⟩,
      chart_bwd_eq_of_ball C hx (hBall p hp.1 (hp.2.trans_le hr)) n⟩
    exact ((norm_fst_le (C.bwd x n p)).trans (hDecay p hp.1 n)).trans_lt
      (mul_lt_mul_of_pos_left ((hNorm p hp.1).trans_lt hp.2) (Real.exp_pos _))
  intro y hy y' hy' n
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨q, hq, rfl⟩ := hy'
  have hpIn := hBall p hp.1 hp.2
  have hqIn := hBall q hq.1 hq.2
  have hFirst := C.dist_le_chart x hx p (hpIn 0) q (hqIn 0)
  have hRad := C.rad_symm_iterate_lower hx n
  have hInv : (C.rad ((⇑T.symm)^[n] x))⁻¹ ≤ (C.rad x)⁻¹ * Real.exp (δ * n) := by
    calc
      _ ≤ (Real.exp (-δ * n) * C.rad x)⁻¹ :=
        inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos _ hx)) hRad
      _ = _ := by rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm]
  rw [← chart_bwd_eq_of_ball C hx hpIn n, ← chart_bwd_eq_of_ball C hx hqIn n]
  calc
    _ ≤ (C.rad ((⇑T.symm)^[n] x))⁻¹ * ‖C.bwd x n p - C.bwd x n q‖ := by
      rw [← dist_eq_norm]
      exact C.dist_chart_le _ (C.symm_iterate_mem_reg hx n) _ (hpIn n) _ (hqIn n)
    _ ≤ ((C.rad x)⁻¹ * Real.exp (δ * n)) * (Real.exp (-γ * n) * ‖p - q‖) := by
      exact mul_le_mul hInv (by simpa only [hγeq] using hPair p hp.1 q hq.1 n)
        (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (C.rad_pos _ hx).le) (Real.exp_pos _).le)
    _ = (C.rad x)⁻¹ * (Real.exp (-(γ - δ) * n) * ‖p - q‖) := by
      rw [show -(γ - δ) * (n : ℝ) = δ * n + -γ * n by ring, Real.exp_add]
      ring
    _ ≤ (C.rad x)⁻¹ * (Real.exp (-(γ - δ) * n) *
          ((C.rad x)⁻¹ * dist (C.chart x p) (C.chart x q))) := by
      rw [← dist_eq_norm]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (C.rad_pos _ hx).le)
      exact mul_le_mul_of_nonneg_left hFirst (Real.exp_pos _).le
    _ = _ := by ring

/-- The uniform half-exponent form of backward contraction. -/
theorem unstable_plaque_backward_dynamics (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg,
      (∀ y ∈ C.localUnstable x (C.rad x), ∀ y' ∈ C.localUnstable x (C.rad x),
        ∀ n : ℕ, dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] y') ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * dist y y') ∧
      (∀ r ≤ C.rad x, ∀ n : ℕ, (⇑T.symm)^[n] '' C.localUnstable x r ⊆
          C.localUnstable ((⇑T.symm)^[n] x) (Real.exp (-(lam - Real.sqrt δ) * n) * r)) := by
  obtain ⟨δ₁, hδ₁, hRates⟩ := unstable_plaque_backward_dynamics_with_rates (M := M) lam hlam
  refine ⟨δ₁, hδ₁, fun δ hδ T μ du ds C x hx => ?_⟩
  obtain ⟨hPair, hMap⟩ := (hRates δ hδ).2 T μ du ds C x hx
  refine ⟨fun y hy y' hy' n => (hPair y hy y' hy' n).trans ?_, hMap⟩
  have hExp := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (hRates δ hδ).1) (Nat.cast_nonneg n))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (sq_nonneg _)) dist_nonneg

end RenormalisationCLT.Pesin.Maldonado
