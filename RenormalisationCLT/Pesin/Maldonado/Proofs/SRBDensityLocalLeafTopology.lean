import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedPatch

/-! Compare a local chart plaque with the parameters of an assembled unstable leaf. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ γ : ℝ}

include hRiem in
/-- Uniform backward approach near a parameter identifies a neighborhood
in the plaque of a regular chart center, at any interior chart point. -/
theorem preimage_chartUnstable_mem_nhds_of_locally_uniform_backward
    (C : LyapunovCharts T μ lam δ du ds)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {V : Type*} [TopologicalSpace V] {f : V → M} {u : V}
    (hF : ContinuousAt f u)
    {x : M} {p : Coord du ds} {τ : ℝ} (hτ : 0 < τ)
    (hx : x ∈ C.pesinSet τ) (hp : p ∈ C.chartUnstable x)
    (hpSmall : ‖p‖ ≤ 5 * τ / 7) (hAt : f u = C.chart x p)
    {U : Set V} (hU : U ∈ 𝓝 u) {K q : ℝ} (hFast : γ - δ < q)
    (hUniform : ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤ K * Real.exp (-(q * n)))
    {V' : Set (Coord du ds)} (hV' : V' ∈ 𝓝 p) :
    f ⁻¹' (C.chart x '' (C.chartUnstable x ∩ V')) ∈ 𝓝 u := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hV'
  let D := min (τ ^ 2 / 8) (r * τ / 2)
  have hD : 0 < D := lt_min (by positivity) (by positivity)
  have hSmall : D < τ ^ 2 / 4 := (min_le_left _ _).trans_lt (by nlinarith [sq_pos_of_pos hτ])
  have hRad : τ⁻¹ * D < r := by
    calc
      _ ≤ τ⁻¹ * (r * τ / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hτ.le)
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hTail : Tendsto (fun n : ℕ => K * Real.exp (-((q - (γ - δ)) * n))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hFast))
    simpa only [Function.comp_def, mul_zero] using h.const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hUniform.and (hTail.eventually_lt_const hD))
  have hFinite : ∀ᶠ v in 𝓝 u, ∀ n ∈ Finset.range N,
      dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) < D * Real.exp (-(γ - δ) * n) := by
    apply (eventually_all_finset _).mpr
    intro n _
    have h : ContinuousAt (fun v => dist ((⇑T.symm)^[n] (f v))
        ((⇑T.symm)^[n] (f u))) u :=
      ((T.symm.continuous.iterate n).continuousAt.comp hF).dist continuousAt_const
    exact h.eventually_lt_const (by simpa only [dist_self] using mul_pos hD (Real.exp_pos _))
  filter_upwards [hU, hFinite] with v hv hV
  have hNear (n : ℕ) : dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤
      D * Real.exp (-(γ - δ) * n) := by
    by_cases hn : N ≤ n
    · have hEq : Real.exp (-(q * n)) =
          Real.exp (-((q - (γ - δ)) * n)) * Real.exp (-(γ - δ) * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ ≤ K * Real.exp (-(q * n)) := (hN n hn).1 v hv
        _ = (K * Real.exp (-((q - (γ - δ)) * n))) * Real.exp (-(γ - δ) * n) :=
          by rw [hEq, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hN n hn).2.le (Real.exp_pos _).le
    · exact (hV n (Finset.mem_range.mpr (lt_of_not_ge hn))).le
  obtain ⟨q, _, hq, hqD, hqEq⟩ := chartUnstable_of_approaches_chart_plaque (I := I)
    C hτ hδ hGap hRate hD.le hSmall hx hp hpSmall
    (hBack _ hx.1) (by simpa only [hAt] using hNear)
  have hqMem : q ∈ ball p r := by
    rw [mem_ball, dist_eq_norm]
    exact hqD.trans_lt hRad
  exact ⟨q, ⟨hq, hBall hqMem⟩, hqEq⟩

include hRiem in
/-- A continuous leaf parametrization whose backward approach is locally
uniform pulls back each local unstable disk to a neighborhood of the
parameter of its center. -/
theorem preimage_localUnstable_mem_nhds_of_locally_uniform_backward
    (C : LyapunovCharts T μ lam δ du ds)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {V : Type*} [TopologicalSpace V] {f : V → M} {u : V}
    (hF : ContinuousAt f u) (hx : f u ∈ C.reg)
    {U : Set V} (hU : U ∈ 𝓝 u) {K q : ℝ} (hFast : γ - δ < q)
    (hUniform : ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤ K * Real.exp (-(q * n)))
    {r : ℝ} (hr : 0 < r) :
    f ⁻¹' C.localUnstable (f u) r ∈ 𝓝 u := by
  let τ := C.rad (f u)
  have hτ : 0 < τ := C.rad_pos _ hx
  have hZero : (0 : Coord du ds) ∈ C.chartUnstable (f u) :=
    ⟨0, fun n => by rw [bwd_zero_of_chart C (f u) n]; simp⟩
  have hNear := preimage_chartUnstable_mem_nhds_of_locally_uniform_backward (I := I)
    C hδ hGap hRate hBack hF hτ (show f u ∈ C.pesinSet τ from ⟨hx, le_rfl⟩) hZero
    (by simp only [norm_zero]; positivity) (C.chart_zero _ hx).symm hU hFast hUniform
    (ball_mem_nhds (0 : Coord du ds) hr)
  refine mem_of_superset hNear (preimage_mono ?_)
  rintro _ ⟨p, ⟨hp, hpB⟩, rfl⟩
  exact ⟨p, ⟨hp, (norm_fst_le p).trans_lt (mem_ball_zero_iff.mp hpB)⟩, rfl⟩

omit [MeasurableSpace M] in
/-- A fixed forward translation preserves local uniform backward
contraction and multiplies its bound by the corresponding exponential. -/
theorem eventually_locally_uniform_backward_forward_iterate
    {V : Type*} {f : V → M} {u : V} {U : Set V} {K q : ℝ}
    (hUniform : ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤ K * Real.exp (-(q * n)))
    (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] ((⇑T)^[j] (f v))) ((⇑T.symm)^[n] ((⇑T)^[j] (f u))) ≤
        (K * Real.exp (q * j)) * Real.exp (-(q * n)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hUniform
  refine eventually_atTop.mpr ⟨N + j, fun n hn v hv => ?_⟩
  have hj : j ≤ n := (Nat.le_add_left j N).trans hn
  have hNj : N ≤ n - j := Nat.le_sub_of_add_le hn
  have hInv : LeftInverse (⇑T.symm) (⇑T) := fun p => T.symm_apply_apply p
  have hOrb (p : M) : (⇑T.symm)^[n] ((⇑T)^[j] p) = (⇑T.symm)^[n - j] p := by
    calc
      _ = (⇑T.symm)^[n - j] ((⇑T.symm)^[j] ((⇑T)^[j] p)) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
      _ = _ := by rw [hInv.iterate j p]
  rw [hOrb, hOrb]
  refine (hN (n - j) hNj v hv).trans_eq ?_
  rw [Nat.cast_sub hj, mul_assoc, ← Real.exp_add]
  congr 2
  ring

omit [MeasurableSpace M] in
/-- Backward translation also preserves locally uniform contraction. -/
theorem eventually_locally_uniform_backward_backward_iterate
    {V : Type*} {f : V → M} {u : V} {U : Set V} {K q : ℝ}
    (hUniform : ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤ K * Real.exp (-(q * n)))
    (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] ((⇑T.symm)^[j] (f v))) ((⇑T.symm)^[n] ((⇑T.symm)^[j] (f u))) ≤
        (K * Real.exp (-(q * j))) * Real.exp (-(q * n)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hUniform
  refine eventually_atTop.mpr ⟨N, fun n hn v hv => ?_⟩
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine (hN (n + j) (hn.trans (Nat.le_add_right n j)) v hv).trans_eq ?_
  rw [Nat.cast_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A parameter map locally carried by a full unstable chart plaque has a
locally uniform backward bound at the plaque's contraction rate. -/
theorem exists_locallyUniform_backward_of_localUnstable
    (C : LyapunovCharts T μ lam δ du ds) {x : M} {κ : ℝ}
    (hPair : ∀ y ∈ C.localUnstable x (C.rad x), ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
      dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] z) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    {V : Type*} [TopologicalSpace V] {f : V → M} {u : V} (hf : ContinuousAt f u)
    (hNear : f ⁻¹' C.localUnstable x (C.rad x) ∈ 𝓝 u) :
    ∃ U ∈ 𝓝 u, ∀ n : ℕ, ∀ v ∈ U,
      dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) := by
  have hBall : f ⁻¹' ball (f u) 1 ∈ 𝓝 u :=
    hf.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)
  refine ⟨_, inter_mem hNear hBall, fun n v hv => ?_⟩
  have hD : dist (f v) (f u) ≤ 1 := (mem_ball.mp hv.2).le
  have hu : u ∈ f ⁻¹' C.localUnstable x (C.rad x) := mem_of_mem_nhds hNear
  exact (hPair _ hv.1 _ hu n).trans
    (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hD)

end RenormalisationCLT.Pesin.Maldonado
