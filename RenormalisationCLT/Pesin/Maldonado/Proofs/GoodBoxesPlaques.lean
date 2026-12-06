import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRecentering

/-! Geometric estimates for complete unstable graphs in coordinate rectangles. -/

open Set Metric

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

theorem convex_euclideanCube {ι : Type*} [Fintype ι] (c : EuclideanSpace ℝ ι) (r : ℝ) :
    Convex ℝ (euclideanCube c r) := by
  have hEq : euclideanCube c r =
      ⋂ i, (EuclideanSpace.projₗ (𝕜 := ℝ) i) ⁻¹' Ioo (c i - r) (c i + r) := by
    ext x
    simp only [euclideanCube, Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
    constructor
    · intro h i
      have hi := abs_lt.mp (h i)
      change c i - r < x i ∧ x i < c i + r
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · intro h i
      have hi := h i
      change c i - r < x i ∧ x i < c i + r at hi
      exact abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  rw [hEq]
  exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage _

/-- A complete plaque over an unstable coordinate cube is connected. -/
theorem isConnected_plaqueGraph {g : EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin ds)}
    (hg : Continuous g) (c : EuclideanSpace ℝ (Fin du)) {ξ : ℝ} (hξ : 0 < ξ) :
    IsConnected ((fun a => (a, g a)) '' euclideanCube c ξ) :=
  ((convex_euclideanCube c ξ).isConnected ⟨c, mem_euclideanCube_self c hξ⟩).image _
    (continuous_id.prodMk hg).continuousOn

/-- A derivative bound at the center of a plaque gives a uniform small slope
on the base cube. The exponent can be lowered to a common geometric exponent. -/
theorem norm_fderiv_le_of_center_bound
    {g : EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin ds)}
    {a a₀ c : EuclideanSpace ℝ (Fin du)} {ξ K d L α β γ : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L) (hγ : 0 < γ)
    (hγα : γ ≤ α) (hγβ : γ ≤ β)
    (ha : a ∈ euclideanCube c ξ) (ha₀ : a₀ ∈ euclideanCube c ξ)
    (hd₀ : 0 ≤ d) (hd : d ≤ L * ξ)
    (hDer : ‖fderiv ℝ g a‖ ≤ K * (‖a - a₀‖ ^ α + d ^ β)) :
    ‖fderiv ℝ g a‖ ≤ K * ((2 * Real.sqrt (du + 1)) ^ α + L ^ β) * ξ ^ γ := by
  have hSep : ‖a - a₀‖ ≤ (2 * Real.sqrt (du + 1)) * ξ := by
    have ha' := norm_sub_lt_of_mem_euclideanCube hξ ha
    have ha₀' := norm_sub_lt_of_mem_euclideanCube hξ ha₀
    simp only [Fintype.card_fin] at ha' ha₀'
    rw [show a - a₀ = a - c - (a₀ - c) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hα : 0 ≤ α := hγ.le.trans hγα
  have hβ : 0 ≤ β := hγ.le.trans hγβ
  have hU := Real.rpow_le_rpow (norm_nonneg _) hSep hα
  have hV := Real.rpow_le_rpow hd₀ hd hβ
  rw [Real.mul_rpow (by positivity) hξ.le] at hU
  rw [Real.mul_rpow hL hξ.le] at hV
  have hu := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hξ hξ₁ hγα)
    (Real.rpow_nonneg (show 0 ≤ 2 * Real.sqrt (du + 1) by positivity) α)
  have hv := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hξ hξ₁ hγβ) (Real.rpow_nonneg hL β)
  calc
    _ ≤ K * ((2 * Real.sqrt (du + 1)) ^ α * ξ ^ γ + L ^ β * ξ ^ γ) :=
      hDer.trans (mul_le_mul_of_nonneg_left (add_le_add (hU.trans hu) (hV.trans hv)) hK)
    _ = _ := by ring

/-- A graph through a point away from the boundary crosses the whole unstable
base of the rectangle when its oscillation is less than the stable margin. -/
theorem graph_mem_euclideanRectangle_of_derivative_le
    {g : EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin ds)}
    {a₀ : EuclideanSpace ℝ (Fin du)} {c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)}
    {ξ r t K : ℝ} (hξ : 0 < ξ) (ht : 0 < t) (hK : 0 ≤ K)
    (hCore : (a₀, g a₀) ∈ euclideanRectangle c ξ r \
      thickening t (frontier (euclideanRectangle c ξ r)))
    (hg : Differentiable ℝ g)
    (hDer : ∀ a ∈ euclideanCube c.1 ξ, ‖fderiv ℝ g a‖ ≤ K)
    (hWidth : K * (2 * Real.sqrt (du + 1) * ξ) ≤ t / 2)
    {a : EuclideanSpace ℝ (Fin du)} (ha : a ∈ euclideanCube c.1 ξ) :
    (a, g a) ∈ euclideanRectangle c ξ r := by
  have hInner := euclideanRectangle_sdiff_thickening_subset_shrunk c
    (half_pos ht).le (half_lt_self ht) hCore
  have ha₀ : a₀ ∈ euclideanCube c.1 ξ := hCore.1.1
  have hL : ‖a - a₀‖ ≤ 2 * Real.sqrt (du + 1) * ξ := by
    have ha' := norm_sub_lt_of_mem_euclideanCube hξ ha
    have ha₀' := norm_sub_lt_of_mem_euclideanCube hξ ha₀
    simp only [Fintype.card_fin] at ha' ha₀'
    have hsplit : a - a₀ = a - c.1 - (a₀ - c.1) := by abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  have hOsc := (convex_euclideanCube c.1 ξ).norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => hg a) hDer ha₀ ha
  have hO : ‖g a - g a₀‖ ≤ t / 2 :=
    hOsc.trans ((mul_le_mul_of_nonneg_left hL hK).trans hWidth)
  refine ⟨ha, fun i => ?_⟩
  have hCoord := (PiLp.norm_apply_le (g a - g a₀) i).trans hO
  rw [Real.norm_eq_abs, PiLp.sub_apply] at hCoord
  have hStable := hInner.2 i
  change |g a i - c.2 i| < r
  calc
    _ ≤ |g a i - g a₀ i| + |g a₀ i - c.2 i| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g a i - g a₀ i) (g a₀ i - c.2 i)
    _ < r := by
      change |g a₀ i - c.2 i| < r - t / 2 at hStable
      linarith

end RenormalisationCLT.Pesin.Maldonado
