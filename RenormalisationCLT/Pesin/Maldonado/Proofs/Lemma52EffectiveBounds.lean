import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles

/-! Exponential control of the orbit diameter of the saturated pieces in the
effective version of Lemma 5.2. -/

open Set Filter Metric
open scoped Topology NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A fixed exponential scale at time `⌊ε n⌋` dominates
the scale `exp (-b * n)` as soon as its rescaled rate is larger. -/
theorem tendsto_exp_floor_ratio {a b ε : ℝ} (ha : 0 ≤ a) (h : b < a * ε) :
    Tendsto (fun n : ℕ => Real.exp (-(a * ⌊ε * n⌋₊)) / Real.exp (-(b * n))) atTop (𝓝 0) := by
  have hRate : 0 < a * ε - b := sub_pos.mpr h
  have hLimit : Tendsto (fun n : ℕ => Real.exp a * Real.exp (-((a * ε - b) * n))) atTop (𝓝 0) := by
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hRate)
    simpa only [Function.comp_def, mul_zero] using hExp.const_mul (Real.exp a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
    (fun n => div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) fun n => ?_
  rw [← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  calc
    -(a * (⌊ε * (n : ℝ)⌋₊ : ℝ)) - -(b * n) ≤ -(a * (ε * n - 1)) - -(b * n) := by
      gcongr
      exact (Nat.sub_one_lt_floor _).le
    _ = a + -((a * ε - b) * n) := by ring

/-- A fixed multiple of the centre-stable width is an admissible ambient
distance to the transversal, with exponential slack for the growth (F3). -/
theorem eventually_effective_leaf_width (A : ℝ) {a δ ε : ℝ}
    (ha : 0 ≤ a) (h : δ + 2 * Real.sqrt δ < a * ε) :
    ∀ᶠ n : ℕ in atTop, A * Real.exp (-(a * ⌊ε * n⌋₊)) *
      Real.exp (2 * Real.sqrt δ * n) ≤ Real.exp (-(δ * n)) := by
  have ht := (tendsto_exp_floor_ratio ha h).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  rw [← mul_div_assoc, div_lt_iff₀ (Real.exp_pos _), one_mul] at hn
  calc
    A * Real.exp (-(a * (⌊ε * (n : ℝ)⌋₊ : ℝ))) * Real.exp (2 * Real.sqrt δ * n)
      ≤ Real.exp (-((δ + 2 * Real.sqrt δ) * n)) * Real.exp (2 * Real.sqrt δ * n) :=
      mul_le_mul_of_nonneg_right hn.le (Real.exp_nonneg _)
    _ = Real.exp (-(δ * n)) := by rw [← Real.exp_add]; congr 1; ring

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- The refined transverse cells contribute at most one exponential unit to
the diameter bound, uniformly through time `n`. -/
theorem iterate_dist_le_exp_of_refined {L : ℝ≥0} (hT : LipschitzWith L T)
    {δ : ℝ} (hδ : δ ≤ Real.log L) (hL : 1 ≤ L)
    {n k : ℕ} (hk : k ≤ n) {y y' : X}
    (hD : dist y y' ≤ ((L : ℝ) ^ (2 * n))⁻¹) :
    dist (T^[k] y) (T^[k] y') ≤ Real.exp (-(δ * n)) := by
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hpow : (L : ℝ) ^ k ≤ (L : ℝ) ^ n := pow_le_pow_right₀ hLr hk
  calc
    _ ≤ (L : ℝ) ^ k * (((L : ℝ) ^ (2 * n))⁻¹) := by
      simpa only [NNReal.coe_pow] using (hT.iterate k).dist_le_mul_of_le hD
    _ ≤ (L : ℝ) ^ n * (((L : ℝ) ^ (2 * n))⁻¹) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ((L : ℝ) ^ n)⁻¹ := by
      rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'), one_mul]
    _ = Real.exp (-(Real.log L * n)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hL0]
    _ ≤ _ := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)))

/-- The sharp (B2) estimate for two points on the saturation of one refined
transverse cell. The width `w` bounds ambient distance to the reference
transversal, so any constant from the chart metric is absorbed in this width. -/
theorem sharp_iterate_dist_of_saturation {L : ℝ≥0} (hT : LipschitzWith L T)
    {δ τ w : ℝ} (hδ : δ ≤ Real.log L) (hL : 1 ≤ L) {n k : ℕ} (hk : k ≤ n)
    (hwidth : w * Real.exp (2 * Real.sqrt δ * n) ≤ Real.exp (-(δ * n)))
    {z z' y y' : X} (hD : dist y y' ≤ ((L : ℝ) ^ (2 * n))⁻¹)
    (hzy : dist z y ≤ w) (hzy' : dist z' y' ≤ w)
    (hF3 : dist (T^[k] z) (T^[k] y) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist z y)
    (hF3' : dist (T^[k] z') (T^[k] y') ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist z' y') :
    dist (T^[k] z) (T^[k] z') ≤ (2 * τ⁻¹ ^ 2 + 1) * Real.exp (-(δ * n)) := by
  have hExp : Real.exp (2 * Real.sqrt δ * k) ≤ Real.exp (2 * Real.sqrt δ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity))
  have hTerm (x : ℝ) (hx : 0 ≤ x) (hxw : x ≤ w) :
      τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * x ≤ τ⁻¹ ^ 2 * Real.exp (-(δ * n)) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_comm w] at hwidth
    exact (mul_le_mul hExp hxw hx (Real.exp_nonneg _)).trans hwidth
  have hm := iterate_dist_le_exp_of_refined hT hδ hL hk hD
  have hz1 := hF3.trans (hTerm _ dist_nonneg hzy)
  have hz2 := hF3'.trans (hTerm _ dist_nonneg hzy')
  calc
    _ ≤ dist (T^[k] z) (T^[k] y) +
        (dist (T^[k] y) (T^[k] y') + dist (T^[k] y') (T^[k] z')) :=
      (dist_triangle (T^[k] z) (T^[k] y) (T^[k] z')).trans
        (add_le_add_right (dist_triangle (T^[k] y) (T^[k] y') (T^[k] z')) _)
    _ ≤ τ⁻¹ ^ 2 * Real.exp (-(δ * n)) +
        (Real.exp (-(δ * n)) + τ⁻¹ ^ 2 * Real.exp (-(δ * n))) :=
      add_le_add hz1 (add_le_add hm ((dist_comm _ _).le.trans hz2))
    _ = _ := by ring

/-- The distance to an anchor of a centre-stable leaf is controlled by
the centre-stable width of the coordinate rectangle. A chart distortion
constant is allowed, and can be absorbed into the effective width. -/
theorem dist_image_verticalGraph_in_rectangle_le {du ds : ℕ}
    (ψ : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds) → X)
    (f : EuclideanSpace ℝ (Fin ds) → EuclideanSpace ℝ (Fin du)) (hf : LipschitzWith 1 f)
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) {ξ r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (hψ : ∀ p ∈ euclideanRectangle c ξ r, ∀ q ∈ euclideanRectangle c ξ r,
      dist (ψ p) (ψ q) ≤ K * dist p q)
    {p q : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)}
    (hp : p ∈ euclideanRectangle c ξ r) (hq : q ∈ euclideanRectangle c ξ r)
    (hpGraph : p.1 = f p.2) (hqGraph : q.1 = f q.2) :
    dist (ψ p) (ψ q) ≤ (2 * K * Real.sqrt (ds + 1)) * r := by
  have hL : dist p.1 q.1 ≤ dist p.2 q.2 := by
    rw [hpGraph, hqGraph]
    simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul p.2 q.2
  have hProd : dist p q = dist p.2 q.2 := by
    change max (dist p.1 q.1) (dist p.2 q.2) = _
    exact max_eq_right hL
  have hc₁ := norm_sub_lt_of_mem_euclideanCube hr hp.2
  have hc₂ := norm_sub_lt_of_mem_euclideanCube hr hq.2
  simp only [Fintype.card_fin, ← dist_eq_norm] at hc₁ hc₂
  have hDist : dist p.2 q.2 ≤ 2 * Real.sqrt (ds + 1) * r := by
    have hTri := dist_triangle_right p.2 q.2 c.2
    linarith
  calc
    _ ≤ K * dist p q := hψ _ hp _ hq
    _ ≤ K * (2 * Real.sqrt (ds + 1) * r) := by
      rw [hProd]
      exact mul_le_mul_of_nonneg_left hDist hK
    _ = _ := by ring

/-- With the normalized coordinate cubes of `BoxFamily.box`, the width is
already a Euclidean radius, giving the simpler bound `2 * K * r`. -/
theorem dist_image_verticalGraph_in_chartCubes_le {du ds : ℕ}
    (ψ : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds) → X)
    (f : EuclideanSpace ℝ (Fin ds) → EuclideanSpace ℝ (Fin du)) (hf : LipschitzWith 1 f)
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) {ξ r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (hψ : ∀ p ∈ chartCube c.1 ξ ×ˢ chartCube c.2 r, ∀ q ∈ chartCube c.1 ξ ×ˢ chartCube c.2 r,
      dist (ψ p) (ψ q) ≤ K * dist p q)
    {p q : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)}
    (hp : p ∈ chartCube c.1 ξ ×ˢ chartCube c.2 r) (hq : q ∈ chartCube c.1 ξ ×ˢ chartCube c.2 r)
    (hpGraph : p.1 = f p.2) (hqGraph : q.1 = f q.2) :
    dist (ψ p) (ψ q) ≤ 2 * K * r := by
  have hD : 0 < Real.sqrt (ds + 1 : ℝ) := by positivity
  have hResult := dist_image_verticalGraph_in_rectangle_le ψ f hf c
    (show 0 < r / Real.sqrt (Fintype.card (Fin ds) + 1 : ℝ) by positivity)
    hK hψ hp hq hpGraph hqGraph
  have hEq : (2 * K * Real.sqrt (ds + 1)) * (r / Real.sqrt (ds + 1)) = 2 * K * r := by
    field_simp [hD.ne']
  simpa only [Fintype.card_fin, hEq] using hResult

end RenormalisationCLT.Pesin.Maldonado
