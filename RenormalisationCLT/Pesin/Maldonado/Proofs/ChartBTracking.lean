import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA5

/-! Tracking a nearby orbit through an interior portion of Lyapunov charts. -/

open Bundle Set Filter Metric MeasureTheory Topology
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

include hRiem in
/-- An interior margin of one quarter of the Lyapunov radius gives an
ambient ball of one quarter of its square inside the chart image. -/
theorem ball_subset_chart_image_of_interior {x : M} (hx : x ∈ C.reg)
    {p : Coord du ds} (hp : ‖p‖ ≤ 3 / 4 * C.rad x) :
    ball (C.chart x p) (C.rad x ^ 2 / 4) ⊆ C.chart x '' ball 0 (C.rad x) := by
  have hr := C.rad_pos x hx
  have hpR : p ∈ ball (0 : Coord du ds) (C.rad x) :=
    mem_ball_zero_iff.mpr (hp.trans_lt (by linarith))
  have hSub : ball p (C.rad x / 4) ⊆ ball 0 (C.rad x) := by
    intro q hq
    rw [mem_ball_zero_iff]
    have hd := mem_ball.mp hq
    calc ‖q‖ = dist q 0 := (dist_zero_right q).symm
      _ ≤ dist q p + dist p 0 := dist_triangle _ _ _
      _ < _ := by rw [dist_zero_right]; linarith
  have hle (q : Coord du ds) (hq : q ∈ ball p (C.rad x / 4)) :
      C.rad x * dist q p ≤ dist (C.chart x q) (C.chart x p) := by
    have h := C.dist_le_chart x hx q (hSub hq) p hpR
    rwa [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm] at h
  have hBall := Manifold.ball_subset_image_of_le_dist (I := I) (C.chart x) hr
    (hSub.trans (C.ball_subset_source x hx)) hle
  rw [show C.rad x ^ 2 / 4 = C.rad x * (C.rad x / 4) by ring]
  exact hBall.trans (image_mono hSub)

omit hRiem in
/-- A locally smooth curve read in overlapping charts obeys the product of
their metric distortion bounds. -/
theorem fderiv_read_chart_le {x y : M} (hx : x ∈ C.reg) (hy : y ∈ C.reg)
    {f : Eu du → Coord du ds} {a : Eu du} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ u, dist (f u) (f a) ≤ K * dist u a)
    (hF : ContDiffAt ℝ 1 f a) (hp : f a ∈ ball 0 (C.rad y))
    (hq : C.chart y (f a) ∈ C.chart x '' ball 0 (C.rad x))
    (hSmooth : ContDiffOn ℝ 1 ((C.chart x).symm ∘ C.chart y)
      ((C.chart y).source ∩ (C.chart y) ⁻¹' (C.chart x).target)) :
    let v := (C.chart x).symm ∘ C.chart y ∘ f
    ContDiffAt ℝ 1 v a ∧ ‖fderiv ℝ v a‖ ≤ (C.rad x)⁻¹ * (C.rad y)⁻¹ * K ∧
      ∀ᶠ u in 𝓝 a, f u ∈ ball 0 (C.rad y) ∧ v u ∈ ball 0 (C.rad x) ∧
        C.chart x (v u) = C.chart y (f u) := by
  let v := (C.chart x).symm ∘ C.chart y ∘ f
  obtain ⟨q, hqB, hqE⟩ := hq
  have hqs := C.ball_subset_source x hx hqB
  have hqp : v a = q := by
    change (C.chart x).symm (C.chart y (f a)) = q
    rw [← hqE, (C.chart x).left_inv hqs]
  have hqT : C.chart y (f a) ∈ (C.chart x).target := by
    rw [← hqE]
    exact (C.chart x).map_source hqs
  have hps := C.ball_subset_source y hy hp
  have hva : ContDiffAt ℝ 1 v a := by
    have ht : ContDiffAt ℝ 1 ((C.chart x).symm ∘ C.chart y) (f a) :=
      hSmooth.contDiffAt (((C.chart y).isOpen_inter_preimage (C.chart x).open_target).mem_nhds ⟨hps, hqT⟩)
    exact ht.comp a hF
  have hvB : v a ∈ ball 0 (C.rad x) := by rwa [hqp]
  have hpNear : ∀ᶠ u in 𝓝 a, f u ∈ ball 0 (C.rad y) :=
    hF.continuousAt (isOpen_ball.mem_nhds hp)
  have hqNear : ∀ᶠ u in 𝓝 a, v u ∈ ball 0 (C.rad x) :=
    hva.continuousAt (isOpen_ball.mem_nhds hvB)
  have hTNear : ∀ᶠ u in 𝓝 a, C.chart y (f u) ∈ (C.chart x).target :=
    (((C.chart y).continuousAt hps).comp hF.continuousAt) ((C.chart x).open_target.mem_nhds hqT)
  have he (u : Eu du) (hu : C.chart y (f u) ∈ (C.chart x).target) :
      C.chart x (v u) = C.chart y (f u) := (C.chart x).right_inv hu
  have hxInv : 0 ≤ (C.rad x)⁻¹ := inv_nonneg.mpr (C.rad_pos x hx).le
  have hyInv : 0 ≤ (C.rad y)⁻¹ := inv_nonneg.mpr (C.rad_pos y hy).le
  refine ⟨hva, ?_, ?_⟩
  · apply norm_fderiv_le_of_lip' ℝ (mul_nonneg (mul_nonneg hxInv hyInv) hK)
    filter_upwards [hpNear, hqNear, hTNear] with u hpu hqu htu
    rw [← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ (C.rad x)⁻¹ * dist (C.chart y (f u)) (C.chart y (f a)) := by
        rw [← he u htu, ← he a hqT]
        exact C.dist_le_chart x hx _ hqu _ hvB
      _ ≤ (C.rad x)⁻¹ * ((C.rad y)⁻¹ * dist (f u) (f a)) :=
        mul_le_mul_of_nonneg_left (C.dist_chart_le y hy _ hpu _ hp) hxInv
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hLip u) (mul_nonneg hxInv hyInv)
  · filter_upwards [hpNear, hqNear, hTNear] with u hpu hqu htu
    exact ⟨hpu, hqu, he u htu⟩

omit hRiem in
set_option synthInstance.maxHeartbeats 120000 in
/-- Chart readings of an orbit segment satisfy the differentiated chart
dynamics, including at points on a plaque based at another regular orbit. -/
theorem fderiv_read_orbit_step {x y : M} (hx : x ∈ C.reg) (hy : y ∈ C.reg)
    (f : ℕ → Eu du → Coord du ds) (a : Eu du) (i : ℕ)
    (hBack : ∀ u, C.fext ((⇑T.symm)^[i + 1] y) (f (i + 1) u) = f i u) :
    let X (j : ℕ) := (⇑T.symm)^[j] x
    let Y (j : ℕ) := (⇑T.symm)^[j] y
    let v (j : ℕ) := (C.chart (X j)).symm ∘ C.chart (Y j) ∘ f j
    (∀ᶠ u in 𝓝 a, v i u ∈ ball 0 (C.rad (X i)) ∧ C.chart (X i) (v i u) = C.chart (Y i) (f i u)) →
    (∀ᶠ u in 𝓝 a, f (i + 1) u ∈ ball 0 (C.rad (Y (i + 1))) ∧
      v (i + 1) u ∈ ball 0 (C.rad (X (i + 1))) ∧
      C.chart (X (i + 1)) (v (i + 1) u) = C.chart (Y (i + 1)) (f (i + 1) u)) →
    ContDiffAt ℝ 1 (v (i + 1)) a →
    fderiv ℝ (v i) a = (fderiv ℝ (C.fext (X (i + 1))) (v (i + 1) a)).comp
      (fderiv ℝ (v (i + 1)) a) := by
  dsimp only
  intro hNi hNj hCont
  let X (j : ℕ) := (⇑T.symm)^[j] x
  let Y (j : ℕ) := (⇑T.symm)^[j] y
  let v (j : ℕ) := (C.chart (X j)).symm ∘ C.chart (Y j) ∘ f j
  change fderiv ℝ (v i) a = (fderiv ℝ (C.fext (X (i + 1))) (v (i + 1) a)).comp
    (fderiv ℝ (v (i + 1)) a)
  have hStep (z : M) : T ((⇑T.symm)^[i + 1] z) = (⇑T.symm)^[i] z := by
    rw [Function.iterate_succ_apply', T.apply_symm_apply]
  have hEq : (C.fext (X (i + 1)) : Coord du ds → Coord du ds) ∘ v (i + 1) =ᶠ[𝓝 a] v i := by
    filter_upwards [hNi, hNj] with u ⟨hu₀, hImage₀⟩ ⟨hu₁, hu₂, hImage₁⟩
    have hxF := C.chart_fext (X (i + 1)) (C.symm_iterate_mem_reg hx _) _ hu₂
    have hyF := C.chart_fext (Y (i + 1)) (C.symm_iterate_mem_reg hy _) _ hu₁
    have hTX : T (X (i + 1)) = X i := hStep x
    have hTY : T (Y (i + 1)) = Y i := hStep y
    rw [hTX] at hxF
    rw [hTY, hBack u] at hyF
    change C.fext (X (i + 1)) (v (i + 1) u) = v i u
    apply (C.chart (X i)).injOn hxF.1 (C.ball_subset_source _ (C.symm_iterate_mem_reg hx _) hu₀)
    rw [hxF.2, hImage₁, hImage₀, hyF.2]
  have hD := ((C.contDiff_fext (X (i + 1))).differentiable one_ne_zero (v (i + 1) a)).hasFDerivAt
  exact (hEq.fderiv_eq.symm.trans (hD.comp a (hCont.differentiableAt one_ne_zero).hasFDerivAt).fderiv)

end RenormalisationCLT.Pesin.Maldonado
