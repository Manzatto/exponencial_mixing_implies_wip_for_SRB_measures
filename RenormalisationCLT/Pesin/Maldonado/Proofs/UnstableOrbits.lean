import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Manifold.ChartOpenness

/-! Reading a backward orbit that approaches a regular point in its Lyapunov charts. -/

open Set Filter Topology Manifold Bundle Metric MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds)

include hRiem

/-- The metric bounds imply the image of a chart ball contains the
Riemannian ball with the square of its radius. -/
theorem ball_rad_sq_subset_chart_image {x : M} (hx : x ∈ C.reg) :
    ball x (C.rad x ^ 2) ⊆ C.chart x '' ball (0 : Coord du ds) (C.rad x) := by
  have hRad := C.rad_pos x hx
  have hzero := mem_ball_self hRad (x := (0 : Coord du ds))
  have hLow (q : Coord du ds) (hq : q ∈ ball 0 (C.rad x)) :
      C.rad x * dist q 0 ≤ dist (C.chart x q) (C.chart x 0) := by
    have h := C.dist_le_chart x hx q hq 0 hzero
    rw [mul_comm, ← le_inv_mul_iff₀' hRad]
    exact h
  have h := Manifold.ball_subset_image_of_le_dist (I := I) (C.chart x) hRad
    (C.ball_subset_source x hx) hLow
  rwa [C.chart_zero x hx, ← pow_two] at h

/-- A family that approaches the base orbit at a uniform exponential rate
enters the backward chart plaques at a common time. -/
theorem chart_coordinate_backward_growth_uniform_with_tail {x : M} {Y : Set M}
    {c γ a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 ≤ δ) (hc : 2 * δ < c) (hγ : γ ≤ c - δ) (hx : x ∈ C.reg)
    (hRate : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Y,
      dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ Real.exp (-(c * n))) :
    ∃ N : ℕ, ∀ y ∈ Y, ∃ z ∈ ball (0 : Coord du ds) (a * C.rad ((⇑T.symm)^[N] x)),
      z ∈ C.chartUnstableAtRate ((⇑T.symm)^[N] x) γ ∧
      C.chart ((⇑T.symm)^[N] x) z = (⇑T.symm)^[N] y ∧
      ∀ n : ℕ, ‖C.bwd ((⇑T.symm)^[N] x) n z‖ < a * C.rad ((⇑T.symm)^[N + n] x) := by
  let Xn (n : ℕ) := (⇑T.symm)^[n] x
  have hR (n : ℕ) : Xn n ∈ C.reg := C.symm_iterate_mem_reg hx n
  have hr₀ := C.rad_pos x hx
  have hLower (n : ℕ) : Real.exp (-(δ * n)) * C.rad x ≤ C.rad (Xn n) := by
    simpa only [neg_mul] using C.rad_symm_iterate_lower hx n
  have hLim : Tendsto (fun n : ℕ => Real.exp (-((c - 2 * δ) * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hc))
  have hev : ∀ᶠ n : ℕ in atTop, Real.exp (-((c - 2 * δ) * n)) < a * C.rad x ^ 2 ∧
      ∀ y ∈ Y, dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ Real.exp (-(c * n)) :=
    (hLim.eventually (Iio_mem_nhds (show 0 < a * C.rad x ^ 2 by positivity))).and hRate
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun y hy => ?_⟩
  let Yn (n : ℕ) := (⇑T.symm)^[n] y
  have hBall (n : ℕ) (hn : N ≤ n) : Yn n ∈ ball (Xn n) (a * C.rad (Xn n) ^ 2) := by
    rw [mem_ball, dist_comm]
    have h : Real.exp (-((c - 2 * δ) * n)) < a * C.rad x ^ 2 ∧
        dist (Xn n) (Yn n) ≤ Real.exp (-(c * n)) :=
      ⟨(hN n hn).1, (hN n hn).2 y hy⟩
    apply h.2.trans_lt
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hr₀.le) (hLower n) 2
    have h' := mul_lt_mul_of_pos_left h.1 (Real.exp_pos (-((2 * δ) * n)))
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hsq ha.le)
    rw [← Real.exp_add] at h'
    have heq : Real.exp (-((2 * δ) * n)) * (a * C.rad x ^ 2) =
        a * (Real.exp (-(δ * n)) * C.rad x) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
      have he : (2 : ℝ) * -(δ * (n : ℝ)) = -((2 * δ) * n) := by ring
      rw [he]
      ring
    rwa [heq, show -((2 * δ) * (n : ℝ)) + -((c - 2 * δ) * n) = -(c * n) by ring] at h'
  let p (n : ℕ) := (C.chart (Xn (N + n))).symm (Yn (N + n))
  have hCoord (n : ℕ) :
      p n ∈ ball (0 : Coord du ds) (C.rad (Xn (N + n))) ∧
      C.chart (Xn (N + n)) (p n) = Yn (N + n) := by
    have hb : Yn (N + n) ∈ ball (Xn (N + n)) (C.rad (Xn (N + n)) ^ 2) :=
      (ball_subset_ball (mul_le_of_le_one_left (sq_nonneg _) ha₁))
      (hBall (N + n) (Nat.le_add_right _ _))
    obtain ⟨q, hq, hq'⟩ := ball_rad_sq_subset_chart_image (I := I) C (hR (N + n)) hb
    have hs := C.ball_subset_source _ (hR (N + n)) hq
    have heq : p n = q := by dsimp only [p]; rw [← hq', (C.chart _).left_inv hs]
    exact ⟨heq ▸ hq, heq ▸ hq'⟩
  have hShift (n : ℕ) : ((⇑T.symm)^[n] (Xn N)) = Xn (N + n) := by
    dsimp [Xn]
    rw [add_comm, Function.iterate_add_apply]
  have hBack (n : ℕ) : (C.fext (Xn (N + n + 1))).symm (p n) = p (n + 1) := by
    have hxstep : T (Xn (N + n + 1)) = Xn (N + n) := by
      change T (((⇑T.symm)^[Nat.succ (N + n)]) x) = ((⇑T.symm)^[N + n]) x
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    have hystep : T (Yn (N + n + 1)) = Yn (N + n) := by
      change T (((⇑T.symm)^[Nat.succ (N + n)]) y) = ((⇑T.symm)^[N + n]) y
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    have hp' := hCoord (n + 1)
    rw [← Nat.add_assoc] at hp'
    have hF := C.chart_fext _ (hR (N + n + 1)) _ hp'.1
    rw [hxstep, hp'.2, hystep, ← (hCoord n).2] at hF
    have hEq := (C.chart (Xn (N + n))).injOn hF.1
      (C.ball_subset_source _ (hR (N + n)) (hCoord n).1) hF.2
    have hs := congrArg (C.fext (Xn (N + n + 1))).symm hEq
    rw [Homeomorph.symm_apply_apply] at hs
    exact hs.symm
  have hTrack (n : ℕ) : C.bwd (Xn N) n (p 0) = p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (C.fext (((⇑T.symm)^[n + 1]) (Xn N))).symm (C.bwd (Xn N) n (p 0)) = _
      rw [ih, hShift (n + 1), ← Nat.add_assoc, hBack n]
  have hSmall (n : ℕ) : ‖p n‖ < a * C.rad (Xn (N + n)) := by
    have hq := hCoord n
    have hBound := C.dist_le_chart _ (hR (N + n)) (p n) hq.1 0 (mem_ball_self (C.rad_pos _ (hR (N + n))))
    rw [dist_zero_right, hq.2, C.chart_zero _ (hR (N + n))] at hBound
    have hDist := mem_ball.mp (hBall (N + n) (Nat.le_add_right _ _))
    have hpos := C.rad_pos _ (hR (N + n))
    have hmul : (C.rad (Xn (N + n)))⁻¹ * dist (Yn (N + n)) (Xn (N + n)) <
        a * C.rad (Xn (N + n)) :=
      (mul_lt_mul_of_pos_left hDist (inv_pos.mpr hpos)).trans_eq (by field_simp)
    exact hBound.trans_lt hmul
  refine ⟨p 0, ?_, ?_, ?_, fun n => (hTrack n).symm ▸ hSmall n⟩
  · exact mem_ball_zero_iff.mpr (by simpa only [Nat.add_zero] using hSmall 0)
  · refine ⟨(C.rad x)⁻¹, fun n => ?_⟩
    rw [hTrack n]
    have hq := hCoord n
    have h0 := C.chart_zero _ (hR (N + n))
    have hBound := C.dist_le_chart _ (hR (N + n)) (p n) hq.1 0 (mem_ball_self (C.rad_pos _ (hR (N + n))))
    rw [dist_zero_right, hq.2, h0, dist_comm] at hBound
    have hInv : (C.rad (Xn (N + n)))⁻¹ ≤ (C.rad x)⁻¹ * Real.exp (δ * (N + n : ℕ)) := by
      calc
        _ ≤ (Real.exp (-(δ * (N + n : ℕ))) * C.rad x)⁻¹ :=
          inv_anti₀ (mul_pos (Real.exp_pos _) hr₀) (hLower _)
        _ = _ := by rw [mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
    have hn := (hN (N + n) (Nat.le_add_right _ _)).2 y hy
    change dist (Xn (N + n)) (Yn (N + n)) ≤ Real.exp (-(c * (N + n : ℕ))) at hn
    calc
      _ ≤ (C.rad (Xn (N + n)))⁻¹ * dist (Xn (N + n)) (Yn (N + n)) := hBound
      _ ≤ ((C.rad x)⁻¹ * Real.exp (δ * (N + n : ℕ))) * Real.exp (-(c * (N + n : ℕ))) :=
        mul_le_mul hInv hn dist_nonneg (by positivity)
      _ = (C.rad x)⁻¹ * Real.exp (-((c - δ) * (N + n : ℕ))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        push_cast
        have ha : 0 ≤ c - δ := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg ha (Nat.cast_nonneg (α := ℝ) N)]
  · simpa only [Nat.add_zero] using (hCoord 0).2

/-- A family that approaches the base orbit at a uniform exponential rate
enters the backward chart plaques at a common time. -/
theorem chart_coordinate_backward_growth_uniform {x : M} {Y : Set M}
    {c γ a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 ≤ δ) (hc : 2 * δ < c) (hγ : γ ≤ c - δ) (hx : x ∈ C.reg)
    (hRate : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Y,
      dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ Real.exp (-(c * n))) :
    ∃ N : ℕ, ∀ y ∈ Y, ∃ z ∈ ball (0 : Coord du ds) (a * C.rad ((⇑T.symm)^[N] x)),
      z ∈ C.chartUnstableAtRate ((⇑T.symm)^[N] x) γ ∧
      C.chart ((⇑T.symm)^[N] x) z = (⇑T.symm)^[N] y := by
  obtain ⟨N, hN⟩ := chart_coordinate_backward_growth_uniform_with_tail (I := I) C ha ha₁ hδ hc hγ hx hRate
  exact ⟨N, fun y hy => by
    obtain ⟨z, hz, hDecay, hChart, _⟩ := hN y hy
    exact ⟨z, hz, hDecay, hChart⟩⟩

theorem chart_coordinate_backward_growth {x y : M}
    {c γ a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 ≤ δ) (hc : 2 * δ < c) (hγ : γ ≤ c - δ)
    (hx : x ∈ C.reg)
    (hRate : ∀ᶠ n : ℕ in atTop, dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ Real.exp (-(c * n))) :
    ∃ N : ℕ, ∃ z ∈ ball (0 : Coord du ds) (a * C.rad ((⇑T.symm)^[N] x)),
      z ∈ C.chartUnstableAtRate ((⇑T.symm)^[N] x) γ ∧
      C.chart ((⇑T.symm)^[N] x) z = (⇑T.symm)^[N] y := by
  obtain ⟨N, hN⟩ := chart_coordinate_backward_growth_uniform (I := I) C
    (Y := {y}) ha ha₁ hδ hc hγ hx (hRate.mono (fun n hn y' hy' => by
      obtain rfl : y' = y := mem_singleton_iff.mp hy'
      exact hn))
  exact ⟨N, hN y (mem_singleton _)⟩

omit hRiem in
/-- The centre of a chart is fixed by all cut-off maps in its backward orbit. -/
theorem bwd_zero_of_chart (x : M) (n : ℕ) : C.bwd x n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (C.fext (((⇑T.symm)^[n + 1]) x)).symm (C.bwd x n 0) = 0
    rw [ih]
    exact (C.fext _).injective (by rw [Homeomorph.apply_symm_apply, C.fext_zero])

omit hRiem in
/-- Any admissible decay rate detects the strong unstable graph. The
contraction on the graph improves the initial rate to its expansion rate. -/
theorem chartUnstableAtRate_subset_of_admissible {x : M} (hx : x ∈ C.reg)
    {γ γ' : ℝ} (hδ : 0 ≤ δ) (hγs : Real.exp δ + δ < Real.exp γ)
    (hγu : Real.exp (γ - (lam - δ)) + δ * Real.exp (-γ) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hγ' : Real.exp γ' ≤ Real.exp (lam - δ) - δ) :
    C.chartUnstableAtRate x γ ⊆ C.chartUnstableAtRate x γ' := by
  obtain ⟨α, K, hα, h⟩ := exists_chartUnstableAtRate_graph C hδ γ hγs hγu hgap
  obtain ⟨f, _, _, _, _, _, hCon⟩ := h x hx
  have h0 : 0 ∈ C.chartUnstableAtRate x γ := ⟨0, fun n => by rw [bwd_zero_of_chart]; simp⟩
  intro p hp
  refine ⟨‖p‖, fun n => ?_⟩
  have h := hCon p hp 0 h0 n
  rw [bwd_zero_of_chart, sub_zero, sub_zero] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply le_trans _ h
  have hPow : Real.exp (γ' * n) ≤ (Real.exp (lam - δ) - δ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hγ' _
  exact mul_le_mul_of_nonneg_right hPow (norm_nonneg _)

end RenormalisationCLT.Pesin.Maldonado
