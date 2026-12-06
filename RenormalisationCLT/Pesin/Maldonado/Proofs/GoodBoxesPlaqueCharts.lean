import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBPlaqueCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaques
import RenormalisationCLT.Pesin.Maldonado.ScaleConditions

open Set Filter Metric Manifold MeasureTheory Bundle
open scoped ContDiff Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {T : M ≃ₘ^1⟮I, I⟯ M}
  {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- When the graph in a common Lyapunov chart stays inside a rectangle, the
intersection with the smaller unstable plaque is the whole graph over that base. -/
theorem rectangular_plaque_eq_graph {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}
    {x y : M} {τ ξ r : ℝ} {c : Coord du ds} {g : Eu du → Eu ds}
    (hτ : 0 < τ) (hx : x ∈ C.pesinSet τ) (hy : y ∈ C.pesinSet τ)
    (P : UnstablePlaqueInChart C x y τ g)
    (hsmall : euclideanRectangle c ξ r ⊆ ball 0 τ)
    (huSmall : ∀ a ∈ euclideanCube c.1 ξ, ‖a‖ < τ / 2)
    (hIn : ∀ a ∈ euclideanCube c.1 ξ, (a, g a) ∈ euclideanRectangle c ξ r)
    (hUnique : ∀ p ∈ ball (0 : Coord du ds) (C.rad x), ‖p.1‖ < τ / 2 →
      C.chart x p ∈ C.localUnstable y (C.rad y) → p.2 = g p.1) :
    (C.chart x).symm '' (C.localUnstable y τ ∩ (C.chart x '' euclideanRectangle c ξ r)) =
      (fun a => (a, g a)) '' euclideanCube c.1 ξ := by
  have hSrc : euclideanRectangle c ξ r ⊆ (C.chart x).source :=
    hsmall.trans ((ball_subset_ball hx.2).trans (C.ball_subset_source x hx.1))
  have hLocal : C.localUnstable y τ ⊆ C.localUnstable y (C.rad y) :=
    image_mono (fun _ hp => ⟨hp.1, hp.2.trans_le hy.2⟩)
  ext p
  constructor
  · rintro ⟨q, ⟨hq, a, ha, rfl⟩, rfl⟩
    rw [(C.chart x).left_inv (hSrc ha)]
    have he := hUnique a (ball_subset_ball hx.2 (hsmall ha)) (huSmall a.1 ha.1) (hLocal hq)
    exact ⟨a.1, ha.1, Prod.ext rfl he.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨C.chart x (a, g a), ⟨P.mem_localUnstable hτ hy (huSmall a ha), mem_image_of_mem _ (hIn a ha)⟩,
      (C.chart x).left_inv (hSrc (hIn a ha))⟩

/-- The original plaque coordinates of a complete graph in a rectangle have
radius bounded by a dimensional constant times the unstable width. -/
theorem rectangular_graph_subset_small_localUnstable
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {x y : M} {τ ξ : ℝ}
    {c a₀ : Eu du} {g : Eu du → Eu ds}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hy : y ∈ C.pesinSet τ) (P : UnstablePlaqueInChart C x y τ g)
    (ha₀ : a₀ ∈ euclideanCube c ξ) (hCenter : C.chart x (a₀, g a₀) = y)
    (hSmall : ∀ a ∈ euclideanCube c ξ, ‖a‖ < τ / 2) :
    (fun a => C.chart x (a, g a)) '' euclideanCube c ξ ⊆
      C.localUnstable y (4 * Real.sqrt (du + 1) * ξ) := by
  have hZero : P.sourceParam a₀ = 0 := by
    apply (C.chart y).injOn
    · exact C.ball_subset_source y hy.1 (P.sourceParam_in_ball hτ hy (hSmall a₀ ha₀))
    · exact C.ball_subset_source y hy.1 (mem_ball_self (C.rad_pos y hy.1))
    · exact (P.chart_sourceParam hτ hy (hSmall a₀ ha₀)).trans
        (hCenter.trans (C.chart_zero y hy.1).symm)
  rintro z ⟨a, ha, rfl⟩
  have hSep : ‖a - a₀‖ < (2 * Real.sqrt (du + 1)) * ξ := by
    have ha' := norm_sub_lt_of_mem_euclideanCube hξ ha
    have ha₀' := norm_sub_lt_of_mem_euclideanCube hξ ha₀
    simp only [Fintype.card_fin] at ha' ha₀'
    rw [show a - a₀ = a - c - (a₀ - c) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hL := P.sourceParam_lipschitz.dist_le_mul a a₀
  rw [hZero, dist_zero_right, dist_eq_norm] at hL
  refine ⟨P.sourceParam a, ⟨P.sourceParam_mem a, ?_⟩, P.chart_sourceParam hτ hy (hSmall a ha)⟩
  calc
    ‖(P.sourceParam a).1‖ ≤ ‖P.sourceParam a‖ := norm_fst_le _
    _ ≤ 2 * ‖a - a₀‖ := by exact_mod_cast hL
    _ < 4 * Real.sqrt (du + 1) * ξ := by nlinarith only [hSep]

/-- A plaque through the core of a good box crosses the entire unstable base
when its slope times the diameter of that base is at most half the clearance. -/
theorem plaque_graph_of_small_slope_in_box
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {x y : M} {τ ξ r l K : ℝ}
    {c : Coord du ds} {a₀ : Eu du} {g : Eu du → Eu ds}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hl : 0 < l) (hK : 0 ≤ K)
    (hx : x ∈ C.pesinSet τ) (hy : y ∈ C.pesinSet τ) (P : UnstablePlaqueInChart C x y τ g)
    (hCore : (a₀, g a₀) ∈ boxSet c ξ r \ boundaryLayer (boxSet c ξ r) l)
    (hSmall : boxSet c ξ r ⊆ ball 0 τ)
    (huSmall : ∀ a ∈ chartCube c.1 ξ, ‖a‖ < τ / 2)
    (hg : Differentiable ℝ g) (hD : ∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g a‖ ≤ K)
    (hWidth : K * (2 * ξ) ≤ l / 2)
    (hUnique : ∀ p ∈ ball (0 : Coord du ds) (C.rad x), ‖p.1‖ < τ / 2 →
      C.chart x p ∈ C.localUnstable y (C.rad y) → p.2 = g p.1) :
    (∀ a ∈ chartCube c.1 ξ, g a ∈ chartCube c.2 r) ∧
      (C.chart x).symm '' (C.localUnstable y τ ∩ (C.chart x '' boxSet c ξ r)) =
        hGraph c ξ g := by
  let d := Real.sqrt (du + 1)
  let d' := Real.sqrt (ds + 1)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hBox : boxSet c ξ r = euclideanRectangle c (ξ / d) (r / d') := by
    simp only [boxSet, chartCube, euclideanRectangle, Fintype.card_fin, d, d']
  have hCore' : (a₀, g a₀) ∈ euclideanRectangle c (ξ / d) (r / d') \
      thickening l (frontier (euclideanRectangle c (ξ / d) (r / d'))) := by
    rw [← hBox]
    refine ⟨hCore.1, fun h => hCore.2 ?_⟩
    obtain ⟨p, hp, hdist⟩ := mem_thickening_iff.mp h
    exact (infDist_le_dist_of_mem hp).trans_lt hdist
  have hScale : 2 * d * (ξ / d) = 2 * ξ := by field_simp
  have hWidth' : K * (2 * Real.sqrt (du + 1) * (ξ / d)) ≤ l / 2 := by
    change K * (2 * d * (ξ / d)) ≤ l / 2
    rwa [hScale]
  have hIn : ∀ a ∈ chartCube c.1 ξ, (a, g a) ∈ boxSet c ξ r := by
    intro a ha
    rw [hBox]
    apply graph_mem_euclideanRectangle_of_derivative_le (div_pos hξ hd) hl hK hCore' hg
      (fun b hb => hD b (by simpa only [chartCube, Fintype.card_fin, d] using hb)) hWidth'
    simpa only [chartCube, Fintype.card_fin, d] using ha
  refine ⟨fun a ha => (hIn a ha).2, ?_⟩
  have hh := rectangular_plaque_eq_graph hτ hx hy P
    (by simpa only [hBox] using hSmall)
    (fun a ha => huSmall a (by simpa only [chartCube, Fintype.card_fin, d] using ha))
    (fun a ha => by
      rw [← hBox]
      exact hIn a (by simpa only [chartCube, Fintype.card_fin, d] using ha))
    hUnique
  rw [← hBox] at hh
  rw [hh]
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by simpa only [chartCube, Fintype.card_fin, d] using ha, rfl⟩
  · rintro ⟨ha, he⟩
    exact ⟨p.1, by simpa only [chartCube, Fintype.card_fin, d] using ha, Prod.ext rfl he.symm⟩

/-- A common Hölder exponent may be decreased while keeping a uniform bound on the
entire model space. On distances larger than one use the bound on the derivative. -/
theorem IsC1Hol.mono_exponent {g : Eu du → Eu ds} {α γ K : ℝ}
    (hg : IsC1Hol α K g) (hγ : 0 < γ) (hγα : γ ≤ α) :
    IsC1Hol γ (2 * K) g := by
  have hK := (norm_nonneg _).trans (hg.2.1 0)
  refine ⟨hg.1, fun a => (hg.2.1 a).trans (by linarith), ?_⟩
  intro a b
  by_cases h : ‖a - b‖ = 0
  · have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp h)
    subst b
    simp [Real.zero_rpow hγ.ne']
  by_cases h₁ : ‖a - b‖ ≤ 1
  · exact (hg.2.2 a b).trans (mul_le_mul
      (show K ≤ 2 * K by linarith)
      (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) h₁ hγα)
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
  · have hPow : 1 ≤ ‖a - b‖ ^ γ := by
      simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) (le_of_not_ge h₁) hγ.le
    exact ((norm_sub_le _ _).trans (by linarith [hg.2.1 a, hg.2.1 b])).trans
      (le_mul_of_one_le_right (by positivity) hPow)

/-- A regular center in a thin box produces a complete unstable graph of
uniform regularity and small slope in the box's chart. -/
theorem exists_crossing_plaque_graph
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {x y : M}
    {τ ξ r l A L α γ : ℝ} {c : Coord du ds} {p : Coord du ds}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hl : 0 < l)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hγ : 0 < γ) (hγα : γ ≤ α) (hγ₂ : γ ≤ C.α₂)
    (hx : x ∈ C.pesinSet τ) (hy : y ∈ C.pesinSet τ)
    (hp : p ∈ boxSet c ξ r \ boundaryLayer (boxSet c ξ r) l)
    (hpy : C.chart x p = y)
    (hSmall : boxSet c ξ r ⊆ ball 0 τ)
    (huSmall : ∀ a ∈ chartCube c.1 ξ, ‖a‖ < τ / 2)
    (hDist : dist x y ≤ L * ξ)
    (hWidth : A * ((2 * Real.sqrt (du + 1)) ^ α + L ^ C.α₂) * ξ ^ γ * (2 * ξ) ≤ l / 2)
    (hLocal : ∃ g : Eu du → Eu ds, IsC1Hol α A g ∧
      g ((C.chart x).symm y).1 = ((C.chart x).symm y).2 ∧
      (∀ a, ‖fderiv ℝ g a‖ ≤ A *
        (‖a - ((C.chart x).symm y).1‖ ^ α + dist x y ^ C.α₂)) ∧
      (∀ q ∈ ball (0 : Coord du ds) (C.rad x), ‖q.1‖ < τ / 2 →
        C.chart x q ∈ C.localUnstable y (C.rad y) → q.2 = g q.1) ∧
      Nonempty (UnstablePlaqueInChart C x y τ g)) :
    ∃ g : Eu du → Eu ds, IsC1Hol γ (2 * A) g ∧
      (∀ a ∈ chartCube c.1 ξ,
        ‖fderiv ℝ g a‖ ≤ A * ((2 * Real.sqrt (du + 1)) ^ α + L ^ C.α₂) * ξ ^ γ) ∧
      (∀ a ∈ chartCube c.1 ξ, g a ∈ chartCube c.2 r) ∧
      (C.chart x).symm '' (C.localUnstable y τ ∩ (C.chart x '' boxSet c ξ r)) =
        hGraph c ξ g ∧ g p.1 = p.2 ∧
      (∀ q ∈ ball (0 : Coord du ds) (C.rad x), ‖q.1‖ < τ / 2 →
        C.chart x q ∈ C.localUnstable y (C.rad y) → q.2 = g q.1) ∧
      Nonempty (UnstablePlaqueInChart C x y τ g) := by
  obtain ⟨g, hReg, hgCenter, hgDer, hUnique, ⟨W⟩⟩ := hLocal
  have hpSrc := C.ball_subset_source x hx.1 (ball_subset_ball hx.2 (hSmall hp.1))
  have hpEq : (C.chart x).symm y = p := hpy ▸ (C.chart x).left_inv hpSrc
  rw [hpEq] at hgCenter hgDer
  let K := A * ((2 * Real.sqrt (du + 1)) ^ α + L ^ C.α₂) * ξ ^ γ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hDer (a : Eu du) (ha : a ∈ chartCube c.1 ξ) : ‖fderiv ℝ g a‖ ≤ K :=
    norm_fderiv_le_of_center_bound hξ hξ₁ hA hL hγ hγα hγ₂
      ((ball_subset_euclideanCube c.1 ξ) (chartCube_subset_ball _ hξ ha))
      ((ball_subset_euclideanCube c.1 ξ) (chartCube_subset_ball _ hξ hp.1.1))
      dist_nonneg hDist (hgDer a)
  have hp' : (p.1, g p.1) ∈ boxSet c ξ r \ boundaryLayer (boxSet c ξ r) l := by
    rwa [hgCenter, Prod.eta]
  obtain ⟨hIn, hEq⟩ :=
    plaque_graph_of_small_slope_in_box hτ hξ hl hK hx hy W hp' hSmall huSmall
      (hReg.1.differentiable (by decide)) hDer hWidth hUnique
  exact ⟨g, hReg.mono_exponent hγ hγα, hDer, hIn, hEq, hgCenter, hUnique, ⟨W⟩⟩

/-- The slope times the unstable diameter is eventually smaller than the
boundary margin, for any fixed constant in the slope estimate. -/
theorem eventually_box_crossing_width {γ K : ℝ} {l r ξ : ℕ → ℝ}
    (hs : BoxScales γ l r ξ) :
    ∀ᶠ n in atTop, K * (ξ n) ^ γ * (2 * ξ n) ≤ l n / 2 := by
  have hlim : Tendsto (fun n => (4 * K) * ((ξ n) ^ (1 + γ) / l n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.2.1.const_mul (4 * K)
  filter_upwards [hlim.eventually_lt_const one_pos] with n hn
  have hξ := (hs.1 n).2.2
  have hl := (hs.1 n).1
  rw [← mul_div_assoc, div_lt_one hl, Real.rpow_add hξ, Real.rpow_one] at hn
  nlinarith only [hn]

/-- The same slope and derivative Hölder bounds work for every admissible
center in every box at sufficiently small scales in one Pesin block. -/
theorem eventually_crossing_plaques
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}
    {τ e A α γ : ℝ}
    (hτ : 0 < τ) (he : 0 < e) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hγα : γ ≤ α) (hγ₂ : γ ≤ C.α₂)
    (hLocal : ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < e →
      ∃ g : Eu du → Eu ds, IsC1Hol α A g ∧
        g ((C.chart x).symm y).1 = ((C.chart x).symm y).2 ∧
        (∀ a, ‖fderiv ℝ g a‖ ≤ A *
          (‖a - ((C.chart x).symm y).1‖ ^ α + dist x y ^ C.α₂)) ∧
        (∀ q ∈ ball (0 : Coord du ds) (C.rad x), ‖q.1‖ < τ / 2 →
          C.chart x q ∈ C.localUnstable y (C.rad y) → q.2 = g q.1) ∧
        Nonempty (UnstablePlaqueInChart C x y τ g)) :
    ∃ K ≥ (0 : ℝ), ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ → ∀ᶠ n in atTop,
      ∀ x ∈ C.pesinSet τ, ∀ c : Coord du ds, ‖c‖ ≤ 2 * τ⁻¹ ^ 2 * ξ n →
      boxSet c (ξ n) (r n) ⊆ ball 0 τ ∧
      (∀ a ∈ chartCube c.1 (ξ n), ‖a‖ < τ / 2) ∧
      ∀ p ∈ boxSet c (ξ n) (r n) \ boundaryLayer (boxSet c (ξ n) (r n)) (l n),
      ∀ y ∈ C.pesinSet τ, C.chart x p = y →
        ∃ g : Eu du → Eu ds, IsC1Hol γ (2 * A) g ∧
          (∀ a ∈ chartCube c.1 (ξ n), ‖fderiv ℝ g a‖ ≤ K * (ξ n) ^ γ) ∧
          (∀ a ∈ chartCube c.1 (ξ n), g a ∈ chartCube c.2 (r n)) ∧
          (C.chart x).symm '' (C.localUnstable y τ ∩ (C.chart x '' boxSet c (ξ n) (r n))) =
            hGraph c (ξ n) g ∧ g p.1 = p.2 ∧
          (∀ q ∈ ball (0 : Coord du ds) (C.rad x), ‖q.1‖ < τ / 2 →
            C.chart x q ∈ C.localUnstable y (C.rad y) → q.2 = g q.1) ∧
          Nonempty (UnstablePlaqueInChart C x y τ g) := by
  let M₀ := 2 * τ⁻¹ ^ 2
  let L := τ⁻¹ * (M₀ + 1)
  let K := A * ((2 * Real.sqrt (du + 1)) ^ α + L ^ C.α₂)
  have hL : 0 ≤ L := by dsimp [L, M₀]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro l r ξ hs
  have hNear : Tendsto (fun n => L * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.1.const_mul L
  have hSmall : Tendsto (fun n => (M₀ + 1) * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.1.const_mul (M₀ + 1)
  filter_upwards [hNear.eventually_lt_const he, hSmall.eventually_lt_const (half_pos hτ),
    hs.2.1.eventually_lt_const one_pos, hs.2.2.2.2.eventually_lt_const one_pos,
    eventually_box_crossing_width (K := K) hs] with n hNearN hSmallN hξ₁ hrξ hWidth
  obtain ⟨hl, _, hξ⟩ := hs.1 n
  have hrξ' := (div_lt_one hξ).mp hrξ
  intro x hx c hc
  have hNorm (p : Coord du ds) (hp : p ∈ boxSet c (ξ n) (r n)) :
      ‖p‖ < (M₀ + 1) * ξ n := by
    have hpu := chartCube_subset_ball c.1 hξ hp.1
    have hps := chartCube_subset_ball c.2 hξ (chartCube_mono _ hrξ'.le hp.2)
    have hpMax : ‖p - c‖ < ξ n := by
      simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff, mem_ball, dist_eq_norm]
        using And.intro hpu hps
    calc
      ‖p‖ ≤ ‖c‖ + ‖p - c‖ := by simpa [add_sub_cancel] using norm_add_le c (p - c)
      _ < (M₀ + 1) * ξ n := by linarith only [hc, hpMax]
  have hBox : boxSet c (ξ n) (r n) ⊆ ball 0 τ := fun p hp =>
    mem_ball_zero_iff.mpr ((hNorm p hp).trans (hSmallN.trans (half_lt_self hτ)))
  have hu (a : Eu du) (ha : a ∈ chartCube c.1 (ξ n)) : ‖a‖ < τ / 2 := by
    have hArg := mem_ball.mp (chartCube_subset_ball _ hξ ha)
    rw [dist_eq_norm] at hArg
    have hC₁ := (norm_fst_le c).trans hc
    have hSum : ‖a‖ ≤ ‖c.1‖ + ‖a - c.1‖ := by
      simpa only [add_sub_cancel] using norm_add_le c.1 (a - c.1)
    linarith only [hSmallN, hArg, hC₁, hSum]
  refine ⟨hBox, hu, ?_⟩
  intro p hp y hy hpy
  have hpRad := ball_subset_ball hx.2 (hBox hp.1)
  have hChart := C.dist_chart_le x hx.1 p hpRad 0 (mem_ball_self (C.rad_pos x hx.1))
  rw [C.chart_zero x hx.1, hpy, dist_zero_right, dist_comm y x] at hChart
  have hDist : dist x y ≤ L * ξ n := by
    calc
      _ ≤ (C.rad x)⁻¹ * ‖p‖ := hChart
      _ ≤ τ⁻¹ * ((M₀ + 1) * ξ n) :=
        mul_le_mul (inv_anti₀ hτ hx.2) (hNorm p hp.1).le (norm_nonneg _) (inv_nonneg.mpr hτ.le)
      _ = _ := by ring
  exact exists_crossing_plaque_graph hτ hξ hξ₁.le hl hA hL hγ hγα hγ₂ hx hy hp hpy hBox hu
    hDist hWidth (hLocal x hx y hy (hDist.trans_lt hNearN))

end RenormalisationCLT.Pesin.Maldonado
