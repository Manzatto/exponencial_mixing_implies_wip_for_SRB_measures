import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBOrbitTracking
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueCharts

/-! Small unstable plaques in the same good box coincide whenever they meet. -/

open Set Metric MeasureTheory Bundle
open scoped Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ γ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

private theorem zero_mem_chartUnstable_of_chart (x : M) : (0 : Coord du ds) ∈ C.chartUnstable x :=
  ⟨0, fun n => by simp [bwd_zero_of_chart C x n]⟩

private theorem norm_bwd_on_chartUnstable_le {x : M} {p : Coord du ds}
    (hp : p ∈ C.chartUnstable x)
    (hBack : ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i u - C.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖) (i : ℕ) :
    ‖C.bwd x i p‖ ≤ ‖p‖ * Real.exp (-γ * i) := by
  simpa only [bwd_zero_of_chart C x i, sub_zero, mul_comm] using
    hBack p hp 0 (zero_mem_chartUnstable_of_chart C x) i

private theorem bwd_mem_ball_of_chartUnstable {τ : ℝ} (hτ : 0 < τ) (hδγ : δ ≤ γ)
    {x : M} (hx : x ∈ C.pesinSet τ) {p : Coord du ds} (hp : p ∈ C.chartUnstable x)
    (hpSmall : ‖p‖ ≤ 5 * τ / 7)
    (hBack : ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i u - C.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖) (i : ℕ) :
    C.bwd x i p ∈ ball 0 (C.rad ((⇑T.symm)^[i] x)) := by
  have hr := C.rad_pos _ (C.symm_iterate_mem_reg hx.1 i)
  have hm := norm_bwd_le_three_quarters_rad C hτ hδγ hx hpSmall
    (norm_bwd_on_chartUnstable_le C hp hBack) i
  exact mem_ball_zero_iff.mpr (hm.trans_lt (by linarith))

/-- The backwards contraction of a chart unstable graph controls the distance
between a pair of points on its interior plaque in the manifold. -/
theorem dist_symm_iterate_chart_plaque_le {τ : ℝ} (hτ : 0 < τ) (hδγ : δ ≤ γ)
    {x : M} (hx : x ∈ C.pesinSet τ) {p q : Coord du ds}
    (hp : p ∈ C.chartUnstable x) (hq : q ∈ C.chartUnstable x)
    (hpSmall : ‖p‖ ≤ 5 * τ / 7) (hqSmall : ‖q‖ ≤ 5 * τ / 7)
    (hBack : ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i u - C.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖) (i : ℕ) :
    dist ((⇑T.symm)^[i] (C.chart x p)) ((⇑T.symm)^[i] (C.chart x q)) ≤
      (τ⁻¹ * ‖p - q‖) * Real.exp (-(γ - δ) * i) := by
  have hP := bwd_mem_ball_of_chartUnstable C hτ hδγ hx hp hpSmall hBack
  have hQ := bwd_mem_ball_of_chartUnstable C hτ hδγ hx hq hqSmall hBack
  rw [← chart_bwd_eq_of_ball C hx.1 hP i, ← chart_bwd_eq_of_ball C hx.1 hQ i]
  refine (C.dist_chart_le _ (C.symm_iterate_mem_reg hx.1 i) _ (hP i) _ (hQ i)).trans ?_
  rw [dist_eq_norm]
  calc
    _ ≤ (τ⁻¹ * Real.exp (δ * i)) * (Real.exp (-γ * i) * ‖p - q‖) :=
      mul_le_mul (inv_rad_symm_iterate_le C hτ hx i) (hBack p hp q hq i)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (τ⁻¹ * Real.exp (δ * i)) * (Real.exp (-γ * i) * ‖p - q‖) =
        (τ⁻¹ * ‖p - q‖) * (Real.exp (δ * i) * Real.exp (-γ * i)) by ring,
        ← Real.exp_add, show δ * (i : ℝ) + -γ * i = -(γ - δ) * i by ring]

/-- Coordinates of a backward orbit that remain inside the Lyapunov chart
radii agree with the backward iterates of the extended chart maps. -/
theorem bwd_eq_of_read_in_ball {x w : M} (hx : x ∈ C.reg) {u : ℕ → Coord du ds}
    (hBall : ∀ n, u n ∈ ball 0 (C.rad ((⇑T.symm)^[n] x)))
    (hRead : ∀ n, C.chart ((⇑T.symm)^[n] x) (u n) = (⇑T.symm)^[n] w) (n : ℕ) :
    C.bwd x n (u 0) = u n := by
  have hStep (i : ℕ) (z : M) : T ((⇑T.symm)^[i + 1] z) = (⇑T.symm)^[i] z := by
    rw [Function.iterate_succ_apply', T.apply_symm_apply]
  induction n with
  | zero => rfl
  | succ i ih =>
    have h := C.chart_fext _ (C.symm_iterate_mem_reg hx (i + 1)) _ (hBall (i + 1))
    rw [hStep i x, hRead (i + 1), hStep i w] at h
    have he := (C.chart ((⇑T.symm)^[i] x)).injOn h.1
      (C.ball_subset_source _ (C.symm_iterate_mem_reg hx i) (hBall i)) (h.2.trans (hRead i).symm)
    apply (C.fext ((⇑T.symm)^[i + 1] x)).injective
    rw [fext_bwd_succ, ih, he]

section Riemannian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]

include hRiem in
/-- A point whose backward orbit approaches an interior unstable plaque at
its contraction rate belongs to the same chart unstable graph. The initial
separation ensures that its orbit stays in the reference plaque's charts. -/
theorem chartUnstable_of_approaches_chart_plaque {τ D : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ) (hD : 0 ≤ D) (hSmall : D < τ ^ 2 / 4)
    {x w : M} (hx : x ∈ C.pesinSet τ) {p : Coord du ds} (hp : p ∈ C.chartUnstable x)
    (hpSmall : ‖p‖ ≤ 5 * τ / 7)
    (hBack : ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i u - C.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖)
    (hNear : ∀ n : ℕ, dist ((⇑T.symm)^[n] w) ((⇑T.symm)^[n] (C.chart x p)) ≤
      D * Real.exp (-(γ - δ) * n)) :
    ∃ z ∈ ball (0 : Coord du ds) (C.rad x),
      z ∈ C.chartUnstable x ∧ ‖z - p‖ ≤ τ⁻¹ * D ∧ C.chart x z = w := by
  have hδγ : δ ≤ γ := by linarith
  let X (n : ℕ) := (⇑T.symm)^[n] x
  have hX (n : ℕ) : X n ∈ C.reg := C.symm_iterate_mem_reg hx.1 n
  have hBall := bwd_mem_ball_of_chartUnstable C hτ hδγ hx hp hpSmall hBack
  have hOrbit (n : ℕ) : C.chart (X n) (C.bwd x n p) = (⇑T.symm)^[n] (C.chart x p) :=
    chart_bwd_eq_of_ball C hx.1 hBall n
  have hDecay := norm_bwd_on_chartUnstable_le C hp hBack
  have hTrack (n : ℕ) : ∃ q ∈ ball (0 : Coord du ds) (C.rad (X n)),
      C.chart (X n) q = (⇑T.symm)^[n] w ∧
        ‖q - C.bwd x n p‖ ≤ (τ⁻¹ * D) * Real.exp (-(γ - 2 * δ) * n) := by
    have hr : Real.exp (-δ * n) * τ ≤ C.rad (X n) :=
      (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hx.1 n)
    have hExp : Real.exp (-(γ - δ) * (n : ℝ)) ≤ Real.exp (-(2 * δ) * n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have hPow : Real.exp (-δ * (n : ℝ)) ^ 2 = Real.exp (-(2 * δ) * n) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hInside : (⇑T.symm)^[n] w ∈ ball (C.chart (X n) (C.bwd x n p)) (C.rad (X n) ^ 2 / 4) := by
      rw [mem_ball, hOrbit n]
      calc
        _ ≤ D * Real.exp (-(γ - δ) * n) := hNear n
        _ ≤ D * Real.exp (-(2 * δ) * n) := mul_le_mul_of_nonneg_left hExp hD
        _ < (τ ^ 2 / 4) * Real.exp (-(2 * δ) * n) := mul_lt_mul_of_pos_right hSmall (Real.exp_pos _)
        _ = (Real.exp (-δ * n) * τ) ^ 2 / 4 := by rw [mul_pow, hPow]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2) (by norm_num)
    obtain ⟨q, hq, hEq⟩ := ball_subset_chart_image_of_interior (I := I) C (hX n)
      (norm_bwd_le_three_quarters_rad C hτ hδγ hx hpSmall hDecay n) hInside
    refine ⟨q, hq, hEq, ?_⟩
    have hLe := C.dist_le_chart _ (hX n) q hq (C.bwd x n p) (hBall n)
    rw [dist_eq_norm q, hEq, hOrbit n] at hLe
    refine hLe.trans ?_
    calc
      _ ≤ (τ⁻¹ * Real.exp (δ * n)) * (D * Real.exp (-(γ - δ) * n)) :=
        mul_le_mul (inv_rad_symm_iterate_le C hτ hx n) (hNear n) dist_nonneg (by positivity)
      _ = _ := by
        rw [show (τ⁻¹ * Real.exp (δ * n)) * (D * Real.exp (-(γ - δ) * n)) =
          (τ⁻¹ * D) * (Real.exp (δ * n) * Real.exp (-(γ - δ) * n)) by ring,
          ← Real.exp_add, show δ * (n : ℝ) + -(γ - δ) * n = -(γ - 2 * δ) * n by ring]
  choose q hq hqEq hqErr using hTrack
  have hInitial : ‖q 0 - p‖ ≤ τ⁻¹ * D := by
    simpa only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, LyapunovCharts.bwd, id_eq] using hqErr 0
  refine ⟨q 0, hq 0, ⟨‖p‖ + τ⁻¹ * D, fun n => ?_⟩, hInitial, hqEq 0⟩
  rw [bwd_eq_of_read_in_ball C hx.1 hq hqEq n]
  have hExp₁ : Real.exp (-γ * (n : ℝ)) ≤ Real.exp (-(lam / 2) * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hExp₂ : Real.exp (-(γ - 2 * δ) * (n : ℝ)) ≤ Real.exp (-(lam / 2) * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Nat.cast_nonneg n))
  calc
    ‖q n‖ ≤ ‖q n - C.bwd x n p‖ + ‖C.bwd x n p‖ := norm_le_norm_sub_add _ _
    _ ≤ (τ⁻¹ * D) * Real.exp (-(γ - 2 * δ) * n) + ‖p‖ * Real.exp (-γ * n) :=
      add_le_add (hqErr n) (hDecay n)
    _ ≤ (τ⁻¹ * D) * Real.exp (-(lam / 2) * n) + ‖p‖ * Real.exp (-(lam / 2) * n) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp₂ (by positivity))
        (mul_le_mul_of_nonneg_left hExp₁ (norm_nonneg _))
    _ = _ := by rw [neg_mul]; ring

include hRiem in
/-- A small initial bound and uniform exponential approach to a regular
center identify membership of the local unstable plaque of radius `τ`. -/
theorem mem_localUnstable_of_backward_dist_le {τ D : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ) (hD : 0 ≤ D) (hSmall : D < τ ^ 2 / 4)
    {x w : M} (hx : x ∈ C.pesinSet τ)
    (hBack : ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i u - C.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖)
    (hNear : ∀ n : ℕ, dist ((⇑T.symm)^[n] w) ((⇑T.symm)^[n] x) ≤ D * Real.exp (-(γ - δ) * n)) :
    w ∈ C.localUnstable x τ := by
  obtain ⟨z, _, hz, hzD, hzEq⟩ := chartUnstable_of_approaches_chart_plaque (I := I)
    C hτ hδ hGap hRate hD hSmall hx (zero_mem_chartUnstable_of_chart C x)
    (by rw [norm_zero]; positivity) (hBack := hBack) (by simpa only [C.chart_zero x hx.1] using hNear)
  rw [sub_zero] at hzD
  refine ⟨z, ⟨hz, (norm_fst_le z).trans_lt (hzD.trans_lt ?_)⟩, hzEq⟩
  calc
    τ⁻¹ * D < τ⁻¹ * (τ ^ 2 / 4) := mul_lt_mul_of_pos_left hSmall (inv_pos.mpr hτ)
    _ = τ / 4 := by field_simp
    _ ≤ τ := by linarith

variable {T' : M ≃ₘ^1⟮I, I⟯ M} {C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds}

include hRiem in
/-- Two graphs through the same point coincide at every nearby horizontal
parameter for which both source coordinates lie in the small plaques. -/
theorem unstable_graph_eq_of_overlap {τ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C'.reg, ∀ u ∈ C'.chartUnstable x, ∀ v ∈ C'.chartUnstable x, ∀ i : ℕ,
      ‖C'.bwd x i u - C'.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖)
    {x y₁ y₂ : M} {g₁ g₂ : Eu du → Eu ds}
    (hy₁ : y₁ ∈ C'.pesinSet τ) (hy₂ : y₂ ∈ C'.pesinSet τ)
    (W₁ : UnstablePlaqueInChart C' x y₁ τ g₁) (W₂ : UnstablePlaqueInChart C' x y₂ τ g₂)
    {a a₀ : Eu du} (ha : ‖a‖ < τ / 2) (ha₀ : ‖a₀‖ < τ / 2)
    (hSame : g₁ a₀ = g₂ a₀) (hSep : dist a a₀ < τ ^ 3 / 8) : g₁ a = g₂ a := by
  have hδγ : δ ≤ γ := by linarith
  let p := W₁.sourceParam a
  let p₀ := W₁.sourceParam a₀
  let q₀ := W₂.sourceParam a₀
  let D := τ⁻¹ * ‖p - p₀‖
  let w := C'.chart x (a, g₁ a)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDsmall : D < τ ^ 2 / 4 := by
    have hLip : ‖p - p₀‖ ≤ 2 * dist a a₀ := by
      simpa only [p, p₀, dist_eq_norm (W₁.sourceParam a), NNReal.coe_ofNat] using
        W₁.sourceParam_lipschitz.dist_le_mul a a₀
    calc
      D ≤ τ⁻¹ * (2 * dist a a₀) := mul_le_mul_of_nonneg_left hLip (by positivity)
      _ < τ⁻¹ * (2 * (τ ^ 3 / 8)) := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left hSep (by norm_num)) (inv_pos.mpr hτ)
      _ = _ := by field_simp; norm_num
  have hNear (n : ℕ) : dist ((⇑T'.toHomeomorph.symm)^[n] w)
      ((⇑T'.toHomeomorph.symm)^[n] (C'.chart y₂ q₀)) ≤ D * Real.exp (-(γ - δ) * n) := by
    change dist ((⇑T'.toHomeomorph.symm)^[n] (C'.chart x (a, g₁ a)))
      ((⇑T'.toHomeomorph.symm)^[n] (C'.chart y₂ (W₂.sourceParam a₀))) ≤ _
    rw [← W₁.chart_sourceParam hτ hy₁ ha, W₂.chart_sourceParam hτ hy₂ ha₀, ← hSame,
      ← W₁.chart_sourceParam hτ hy₁ ha₀]
    exact dist_symm_iterate_chart_plaque_le C' hτ hδγ hy₁
      (W₁.sourceParam_mem a) (W₁.sourceParam_mem a₀)
      (W₁.sourceParam_norm_lt ha).le (W₁.sourceParam_norm_lt ha₀).le (hBack y₁ hy₁.1) n
  obtain ⟨u, hu, huGraph, _, huEq⟩ := chartUnstable_of_approaches_chart_plaque (I := I)
    C' hτ hδ hGap hRate hD hDsmall hy₂ (W₂.sourceParam_mem a₀) (W₂.sourceParam_norm_lt ha₀).le
    (hBack y₂ hy₂.1) hNear
  have h₁ := W₁.chart_eq _ (C'.ball_subset_source _ hy₁.1 (W₁.sourceParam_in_ball hτ hy₁ ha))
  rw [W₁.affine_sourceParam] at h₁
  have h₂ := W₂.chart_eq _ (C'.ball_subset_source _ hy₂.1 hu)
  have hEq : W₂.A u + W₂.b = (a, g₁ a) :=
    (C'.chart x).injOn h₂.1 h₁.1 (h₂.2.trans huEq)
  have hGraph : (u.1, W₂.η u.1) = u := by
    rw [W₂.source_graph] at huGraph
    exact Prod.ext rfl huGraph.symm
  have hPair : (W₂.e u.1, g₂ (W₂.e u.1)) = (a, g₁ a) := by
    rw [← W₂.graph_eq, hGraph, hEq]
  have hA := (Prod.mk.inj hPair).1
  simpa only [hA] using (Prod.mk.inj hPair).2.symm

variable [I.Boundaryless]

include hRiem in
/-- The intersections of two small unstable plaques with the rectangle are
equal or disjoint. The width condition is uniform over the Pesin block. -/
theorem rectangular_plaques_eq_or_disjoint {τ ξ r : ℝ} {c : Coord du ds}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C'.reg, ∀ u ∈ C'.chartUnstable x, ∀ v ∈ C'.chartUnstable x, ∀ i : ℕ,
      ‖C'.bwd x i u - C'.bwd x i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖)
    {x y₁ y₂ : M} {g₁ g₂ : Eu du → Eu ds}
    (hx : x ∈ C'.pesinSet τ) (hy₁ : y₁ ∈ C'.pesinSet τ) (hy₂ : y₂ ∈ C'.pesinSet τ)
    (W₁ : UnstablePlaqueInChart C' x y₁ τ g₁) (W₂ : UnstablePlaqueInChart C' x y₂ τ g₂)
    (hWidth : (2 * Real.sqrt (du + 1)) * ξ ≤ τ ^ 3 / 8)
    (hsmall : euclideanRectangle c ξ r ⊆ ball 0 τ)
    (huSmall : ∀ a ∈ euclideanCube c.1 ξ, ‖a‖ < τ / 2)
    (hIn₁ : ∀ a ∈ euclideanCube c.1 ξ, (a, g₁ a) ∈ euclideanRectangle c ξ r)
    (hIn₂ : ∀ a ∈ euclideanCube c.1 ξ, (a, g₂ a) ∈ euclideanRectangle c ξ r)
    (hUnique₁ : ∀ p ∈ ball (0 : Coord du ds) (C'.rad x), ‖p.1‖ < τ / 2 →
      C'.chart x p ∈ C'.localUnstable y₁ (C'.rad y₁) → p.2 = g₁ p.1)
    (hUnique₂ : ∀ p ∈ ball (0 : Coord du ds) (C'.rad x), ‖p.1‖ < τ / 2 →
      C'.chart x p ∈ C'.localUnstable y₂ (C'.rad y₂) → p.2 = g₂ p.1) :
    let L (y : M) := C'.localUnstable y τ ∩ C'.chart x '' euclideanRectangle c ξ r
    L y₁ = L y₂ ∨ Disjoint (L y₁) (L y₂) := by
  let L (y : M) := C'.localUnstable y τ ∩ C'.chart x '' euclideanRectangle c ξ r
  change L y₁ = L y₂ ∨ Disjoint (L y₁) (L y₂)
  by_cases h : Disjoint (L y₁) (L y₂)
  · exact Or.inr h
  obtain ⟨w, hw₁, hw₂⟩ := Set.not_disjoint_iff_nonempty_inter.mp h
  have hG₁ : (C'.chart x).symm '' L y₁ = (fun a => (a, g₁ a)) '' euclideanCube c.1 ξ :=
    rectangular_plaque_eq_graph hτ hx hy₁ W₁ hsmall huSmall hIn₁ hUnique₁
  have hG₂ : (C'.chart x).symm '' L y₂ = (fun a => (a, g₂ a)) '' euclideanCube c.1 ξ :=
    rectangular_plaque_eq_graph hτ hx hy₂ W₂ hsmall huSmall hIn₂ hUnique₂
  have hP₁ := mem_image_of_mem (C'.chart x).symm hw₁
  have hP₂ := mem_image_of_mem (C'.chart x).symm hw₂
  rw [hG₁] at hP₁
  rw [hG₂] at hP₂
  obtain ⟨a₀, ha₀, haG₁⟩ := hP₁
  obtain ⟨b₀, _, hbG₂⟩ := hP₂
  have hab := Prod.mk.inj (haG₁.trans hbG₂.symm)
  have haG : g₁ a₀ = g₂ a₀ := by simpa only [← hab.1] using hab.2
  have hDiam {a : Eu du} (ha : a ∈ euclideanCube c.1 ξ) : dist a a₀ < τ ^ 3 / 8 := by
    have h₁ := norm_sub_lt_of_mem_euclideanCube hξ ha
    have h₂ := norm_sub_lt_of_mem_euclideanCube hξ ha₀
    simp only [Fintype.card_fin] at h₁ h₂
    rw [dist_eq_norm, show a - a₀ = (a - c.1) - (a₀ - c.1) by abel]
    exact (norm_sub_le _ _).trans_lt ((by linarith : _ < (2 * Real.sqrt (du + 1)) * ξ).trans_le hWidth)
  have hSrc := hsmall.trans ((ball_subset_ball hx.2).trans (C'.ball_subset_source x hx.1))
  have hSub (y : M) : L y ⊆ (C'.chart x).target := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := hw.2
    exact (C'.chart x).map_source (hSrc hp)
  apply Or.inl
  apply ((C'.chart x).symm.injOn.image_eq_image_iff (hSub y₁) (hSub y₂)).mp
  rw [hG₁, hG₂]
  apply image_congr
  intro a ha
  exact congrArg (Prod.mk a) (unstable_graph_eq_of_overlap (I := I) hτ hδ hGap hRate hBack hy₁ hy₂
    W₁ W₂ (huSmall a ha) (huSmall a₀ ha₀) haG (hDiam ha))

include hRiem in
/-- On a small rectangle crossed by a plaque, membership is equivalent to a
uniform backward distance bound relative to the plaque's good center. -/
theorem rectangular_plaque_mem_iff_backward_dist_le {τ ξ r : ℝ} {c : Coord du ds}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    {x y : M} {g : Eu du → Eu ds}
    (hx : x ∈ C'.pesinSet τ) (hy : y ∈ C'.pesinSet τ) (W : UnstablePlaqueInChart C' x y τ g)
    (hBack : ∀ u ∈ C'.chartUnstable y, ∀ v ∈ C'.chartUnstable y, ∀ i : ℕ,
      ‖C'.bwd y i u - C'.bwd y i v‖ ≤ Real.exp (-γ * i) * ‖u - v‖)
    (hWidth : τ⁻¹ * (4 * Real.sqrt (du + 1) * ξ) < τ ^ 2 / 4)
    (hsmall : euclideanRectangle c ξ r ⊆ ball 0 τ)
    (huSmall : ∀ a ∈ euclideanCube c.1 ξ, ‖a‖ < τ / 2)
    (hIn : ∀ a ∈ euclideanCube c.1 ξ, (a, g a) ∈ euclideanRectangle c ξ r)
    (hUnique : ∀ p ∈ ball (0 : Coord du ds) (C'.rad x), ‖p.1‖ < τ / 2 →
      C'.chart x p ∈ C'.localUnstable y (C'.rad y) → p.2 = g p.1)
    {a₀ : Eu du} (ha₀ : a₀ ∈ euclideanCube c.1 ξ) (hCenter : C'.chart x (a₀, g a₀) = y)
    {w : M} (hw : w ∈ C'.chart x '' euclideanRectangle c ξ r) :
    w ∈ C'.localUnstable y τ ↔ ∀ n : ℕ,
      dist ((⇑T'.toHomeomorph.symm)^[n] w) ((⇑T'.toHomeomorph.symm)^[n] y) ≤
        (τ⁻¹ * (4 * Real.sqrt (du + 1) * ξ)) * Real.exp (-(γ - δ) * n) := by
  have hδγ : δ ≤ γ := by linarith
  constructor
  · intro hwUnstable n
    have hTarget : w ∈ (C'.chart x).target := by
      obtain ⟨p, hp, rfl⟩ := hw
      exact (C'.chart x).map_source (C'.ball_subset_source x hx.1 (ball_subset_ball hx.2 (hsmall hp)))
    have hGraph := rectangular_plaque_eq_graph hτ hx hy W hsmall huSmall hIn hUnique
    have hRead := mem_image_of_mem (C'.chart x).symm (show
      w ∈ C'.localUnstable y τ ∩ C'.chart x '' euclideanRectangle c ξ r from ⟨hwUnstable, hw⟩)
    rw [hGraph] at hRead
    obtain ⟨a, ha, haEq⟩ := hRead
    change (a, g a) = (C'.chart x).symm w at haEq
    have hwEq : C'.chart y (W.sourceParam a) = w :=
      (W.chart_sourceParam hτ hy (huSmall a ha)).trans (by rw [haEq, (C'.chart x).right_inv hTarget])
    have hZero : W.sourceParam a₀ = 0 := by
      apply (C'.chart y).injOn
      · exact C'.ball_subset_source y hy.1 (W.sourceParam_in_ball hτ hy (huSmall a₀ ha₀))
      · exact C'.ball_subset_source y hy.1 (mem_ball_self (C'.rad_pos y hy.1))
      · exact (W.chart_sourceParam hτ hy (huSmall a₀ ha₀)).trans
          (hCenter.trans (C'.chart_zero y hy.1).symm)
    have hSep : dist a a₀ < (2 * Real.sqrt (du + 1)) * ξ := by
      have h₁ := norm_sub_lt_of_mem_euclideanCube hξ ha
      have h₂ := norm_sub_lt_of_mem_euclideanCube hξ ha₀
      simp only [Fintype.card_fin] at h₁ h₂
      rw [dist_eq_norm, show a - a₀ = (a - c.1) - (a₀ - c.1) by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hNorm : ‖W.sourceParam a‖ ≤ 4 * Real.sqrt (du + 1) * ξ := by
      have hLip := W.sourceParam_lipschitz.dist_le_mul a a₀
      rw [hZero, dist_zero_right] at hLip
      exact (by exact_mod_cast hLip : ‖W.sourceParam a‖ ≤ 2 * dist a a₀).trans
        (by linarith only [hSep])
    have hPair := dist_symm_iterate_chart_plaque_le C' hτ hδγ hy (W.sourceParam_mem a)
      (zero_mem_chartUnstable_of_chart C' y) (W.sourceParam_norm_lt (huSmall a ha)).le
      (by rw [norm_zero]; positivity) hBack n
    rw [hwEq, C'.chart_zero y hy.1, sub_zero] at hPair
    exact hPair.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNorm (by positivity)) (Real.exp_pos _).le)
  · exact mem_localUnstable_of_backward_dist_le (I := I) C' hτ hδ hGap hRate
      (by positivity) hWidth hy hBack

end Riemannian

end RenormalisationCLT.Pesin.Maldonado
