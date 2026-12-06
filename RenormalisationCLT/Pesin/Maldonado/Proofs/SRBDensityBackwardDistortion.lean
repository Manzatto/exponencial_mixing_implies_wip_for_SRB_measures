import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityOneStep
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstableDynamics
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits

/-! Summable distortion on a whole local unstable plaque. -/

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
  {T : M ≃ₘ^1⟮I, I⟯ M} {lam δ β : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

/-- The variation of log unstable area on a Pesin block decays
exponentially along backwards iterates. The two inverse powers of the
chart radius cost (2δ) in the decay exponent. -/
theorem backwardLogJac_le_of_chartGraphLogJac
    {K γ : ℝ} (hK : 0 ≤ K) (hβ : 0 < β) (hδα : δ ≤ γ)
    (hζ : 0 < β * γ - 2 * δ)
    (η : M → Eu du → Eu ds)
    (hGraph : ∀ x ∈ C.reg, C.chartUnstable x = {p | p.2 = η x p.1})
    (hzero : ∀ x ∈ C.reg, η x 0 = 0)
    (hLip : ∀ x ∈ C.reg, LipschitzWith 1 (η x))
    (hPair : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ∀ q ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n p - C.bwd x n q‖ ≤ Real.exp (-γ * n) * ‖p - q‖)
    (hLocal : ∀ x ∈ C.reg, ∀ a b, (a, η x a) ∈ ball 0 (C.rad x) →
      (b, η x b) ∈ ball 0 (C.rad x) →
      C.fext x (a, η x a) ∈ ball 0 (C.rad (T x)) →
      C.fext x (b, η x b) ∈ ball 0 (C.rad (T x)) →
      |chartGraphLogJac C x (η x) a - chartGraphLogJac C x (η x) b| ≤
        K * ((C.rad x)⁻¹) ^ 2 * dist a b ^ β)
    (φ : M → ℝ) (Z : Set M) (hZ : ∀ x, T x ∈ Z ↔ x ∈ Z)
    (hRead : ∀ x ∈ C.reg, ∀ a, (a, η x a) ∈ ball 0 (C.rad x) →
      C.fext x (a, η x a) ∈ ball 0 (C.rad (T x)) →
      C.chart x (a, η x a) ∈ Z → φ (C.chart x (a, η x a)) = chartGraphLogJac C x (η x) a)
    {τ : ℝ} (hτ : 0 < τ) {x : M} (hx : x ∈ C.pesinSet τ)
    {y z : M} (hy : y ∈ C.localUnstable x (C.rad x)) (hyZ : y ∈ Z)
    (hz : z ∈ C.localUnstable x (C.rad x)) (hzZ : z ∈ Z) (n : ℕ) :
    |φ ((⇑T.toHomeomorph.symm)^[n + 1] y) - φ ((⇑T.toHomeomorph.symm)^[n + 1] z)| ≤
      (K * (τ⁻¹ ^ 2 * τ⁻¹ ^ β)) * Real.exp (-(β * γ - 2 * δ) * n) * dist y z ^ β := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨q, hq, rfl⟩ := hz
  let g : M → M := T.toHomeomorph.symm
  let xk (k : ℕ) := g^[k] x
  have hNext (k : ℕ) : T (xk (k + 1)) = xk k := by
    dsimp only [xk]
    rw [Function.iterate_succ_apply']
    exact T.apply_symm_apply _
  have hReg (k : ℕ) : xk k ∈ C.reg := C.symm_iterate_mem_reg hx.1 k
  have hIn {u : M} (hu : u ∈ Z) (k : ℕ) : g^[k] u ∈ Z := by
    induction k with
    | zero => exact hu
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply (hZ (g (g^[k] u))).mp
      change T.toHomeomorph (T.toHomeomorph.symm (g^[k] u)) ∈ Z
      rwa [Homeomorph.apply_symm_apply]
  have hNorm (k : ℕ) {u : Coord du ds} (hu : u ∈ C.chartUnstable (xk k)) : ‖u‖ = ‖u.1‖ := by
    have huη : u.2 = η (xk k) u.1 := by
      simpa only [hGraph _ (hReg k), mem_ofPred_eq] using hu
    rw [Prod.norm_def]
    apply max_eq_left
    rw [huη]
    simpa [hzero _ (hReg k)] using (hLip _ (hReg k)).dist_le_mul u.1 0
  have hU (u : Coord du ds) (hu : u ∈ C.chartUnstable x) (k : ℕ) :
      C.bwd x k u ∈ C.chartUnstable (xk k) := bwd_mem_chartUnstableAtRate C x hu k
  have hBall (u : Coord du ds) (hu : u ∈ C.chartUnstable x) (hr : ‖u.1‖ < C.rad x)
      (k : ℕ) : C.bwd x k u ∈ ball 0 (C.rad (xk k)) := by
    have h0 : (0 : Coord du ds) ∈ C.chartUnstable x := C.zero_mem_chartUnstable x
    have hDif := hPair x hx.1 u hu 0 h0 k
    rw [bwd_zero_of_chart C x k, sub_zero, sub_zero] at hDif
    rw [mem_ball_zero_iff]
    calc
      _ ≤ Real.exp (-γ * k) * ‖u‖ := hDif
      _ ≤ Real.exp (-δ * k) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hδα) (Nat.cast_nonneg _))) (norm_nonneg _)
      _ < Real.exp (-δ * k) * C.rad x := by
        rw [hNorm 0 (show u ∈ C.chartUnstable (xk 0) from hu)]
        exact mul_lt_mul_of_pos_left hr (Real.exp_pos _)
      _ ≤ _ := C.rad_symm_iterate_lower hx.1 k
  have hpB := hBall p hp.1 hp.2
  have hqB := hBall q hq.1 hq.2
  have hpEq (k : ℕ) : C.chart (xk k) (C.bwd x k p) = g^[k] (C.chart x p) :=
    chart_bwd_eq_of_ball C hx.1 hpB k
  have hqEq (k : ℕ) : C.chart (xk k) (C.bwd x k q) = g^[k] (C.chart x q) :=
    chart_bwd_eq_of_ball C hx.1 hqB k
  let k := n + 1
  let a := (C.bwd x k p).1
  let b := (C.bwd x k q).1
  have hpη : (a, η (xk k) a) = C.bwd x k p := by
    refine Prod.ext rfl ?_
    symm
    simpa only [a, hGraph _ (hReg k), mem_ofPred_eq] using hU p hp.1 k
  have hqη : (b, η (xk k) b) = C.bwd x k q := by
    refine Prod.ext rfl ?_
    symm
    simpa only [b, hGraph _ (hReg k), mem_ofPred_eq] using hU q hq.1 k
  have hp' : C.fext (xk k) (a, η (xk k) a) ∈ ball 0 (C.rad (T (xk k))) := by
    rw [hpη, hNext n, fext_bwd_succ C]
    exact hpB n
  have hq' : C.fext (xk k) (b, η (xk k) b) ∈ ball 0 (C.rad (T (xk k))) := by
    rw [hqη, hNext n, fext_bwd_succ C]
    exact hqB n
  have hpZ : C.chart (xk k) (a, η (xk k) a) ∈ Z := by rw [hpη, hpEq]; exact hIn hyZ k
  have hqZ : C.chart (xk k) (b, η (xk k) b) ∈ Z := by rw [hqη, hqEq]; exact hIn hzZ k
  have hpR := hRead _ (hReg k) a (hpη.symm ▸ hpB k) hp' hpZ
  have hqR := hRead _ (hReg k) b (hqη.symm ▸ hqB k) hq' hqZ
  rw [hpη, hpEq] at hpR
  rw [hqη, hqEq] at hqR
  rw [hpR, hqR]
  refine (hLocal _ (hReg k) a b (hpη.symm ▸ hpB k) (hqη.symm ▸ hqB k) hp' hq').trans ?_
  have hDist : dist a b ≤ Real.exp (-γ * k) * (τ⁻¹ * dist (C.chart x p) (C.chart x q)) := by
    have hFirst : ‖p - q‖ ≤ τ⁻¹ * dist (C.chart x p) (C.chart x q) := by
      rw [← dist_eq_norm]
      exact (C.dist_le_chart x hx.1 _ (hpB 0) _ (hqB 0)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hτ hx.2) dist_nonneg)
    refine (norm_fst_le (C.bwd x k p - C.bwd x k q)).trans ?_
    exact (hPair x hx.1 p hp.1 q hq.1 k).trans (mul_le_mul_of_nonneg_left hFirst (Real.exp_pos _).le)
  have hInv : (C.rad (xk k))⁻¹ ≤ τ⁻¹ * Real.exp (δ * k) := by
    calc
      _ ≤ (Real.exp (-δ * k) * C.rad x)⁻¹ :=
        inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos x hx.1)) (C.rad_symm_iterate_lower hx.1 k)
      _ = (C.rad x)⁻¹ * Real.exp (δ * k) := by rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hτ hx.2) (Real.exp_pos _).le
  have hT : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have hSq := pow_le_pow_left₀ (inv_nonneg.mpr (C.rad_pos _ (hReg k)).le) hInv 2
  have hPow := Real.rpow_le_rpow dist_nonneg hDist hβ.le
  rw [Real.mul_rpow (Real.exp_pos _).le (mul_nonneg hT dist_nonneg),
    Real.mul_rpow hT dist_nonneg, ← Real.exp_mul] at hPow
  calc
    _ ≤ K * ((τ⁻¹ * Real.exp (δ * k)) ^ 2) *
        (Real.exp ((-γ * k) * β) * (τ⁻¹ ^ β * dist (C.chart x p) (C.chart x q) ^ β)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hSq hK) hPow
        (Real.rpow_nonneg dist_nonneg _) (mul_nonneg hK (sq_nonneg _))
    _ = (K * (τ⁻¹ ^ 2 * τ⁻¹ ^ β)) * Real.exp (-(β * γ - 2 * δ) * k) *
        dist (C.chart x p) (C.chart x q) ^ β := by
      rw [show -(β * γ - 2 * δ) * (k : ℝ) = δ * k + (δ * k + ((-γ * k) * β)) by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      have hExp : Real.exp (-(β * γ - 2 * δ) * k) ≤ Real.exp (-(β * γ - 2 * δ) * n) := by
        apply Real.exp_le_exp.mpr
        dsimp [k]
        push_cast
        linarith only [hζ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp (mul_nonneg hK (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg hT _)))) (Real.rpow_nonneg dist_nonneg _)

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
