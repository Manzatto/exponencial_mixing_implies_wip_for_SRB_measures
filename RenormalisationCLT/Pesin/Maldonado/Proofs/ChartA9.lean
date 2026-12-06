import RenormalisationCLT.Pesin.Maldonado.ChartIteration
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA7
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA8

/-!
# Finite forward estimates along a fake centre-stable leaf
-/

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- If the remaining fake leaves lie in the centre-stable cone, the growth along them
over the given orbit segment is controlled by the centre-stable rate. -/
theorem norm_fwd_sub_le_of_fakeLeaf {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    (C : LyapunovCharts T μ lam δ du ds) {x : M} (hx : x ∈ C.reg)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 ≤ δ) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : q * κ ≤ δ / (1 - q)) (F : CSGraphFoliation du ds)
    (hgraph : ∀ x ∈ C.reg, ∀ n y, ∃ η : Eu ds → Eu du,
      ContDiff ℝ 1 η ∧ C.fakeLeaf x n F y = {p | p.1 = η p.2} ∧
      ∀ b, ‖fderiv ℝ η b‖ ≤ 2 * δ / (1 - q) + q ^ n * κ)
    (hsub : ∀ x ∈ C.reg, ∀ p p' : Coord du ds,
      ‖p.1 - p'.1‖ ≤ 3 * δ / (1 - q) * ‖p.2 - p'.2‖ →
        ‖C.fext x p - C.fext x p'‖ ≤ Real.exp (Real.sqrt δ) * ‖p - p'‖)
    {n : ℕ} {z p p' : Coord du ds} (hp : p ∈ C.fakeLeaf x n F z)
    (hp' : p' ∈ C.fakeLeaf x n F z) :
    ∀ k ≤ n, ‖C.fwd x k p - C.fwd x k p'‖ ≤ Real.exp (Real.sqrt δ * k) * ‖p - p'‖ := by
  have hcone0 : 0 ≤ 3 * δ / (1 - q) := by positivity
  intro k
  induction k with
  | zero => simp [LyapunovCharts.fwd]
  | succ k ih =>
    intro hk
    let xk := (⇑T)^[k] x
    let a := C.fwd x k p
    let b := C.fwd x k p'
    have hxk : xk ∈ C.reg := C.iterate_mem_reg hx k
    have hkn : k ≤ n := (Nat.le_succ k).trans hk
    have hnk : 0 < n - k := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hk)
    have hqpow : q ^ (n - k) ≤ q := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnk.ne'
      rw [hm, pow_succ']
      exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
    obtain ⟨η, hη, hηG, hηD⟩ := hgraph xk hxk (n - k) (C.fwd x k z)
    have hD (u : Eu ds) : ‖fderiv ℝ η u‖ ≤ 3 * δ / (1 - q) := by
      calc
        _ ≤ 2 * δ / (1 - q) + q ^ (n - k) * κ := hηD u
        _ ≤ 2 * δ / (1 - q) + δ / (1 - q) :=
          add_le_add_right ((mul_le_mul_of_nonneg_right hqpow hκ0).trans hκ) _
        _ = _ := by ring
    have hLip : LipschitzWith (3 * δ / (1 - q)).toNNReal η :=
      lipschitzWith_of_nnNorm_fderiv_le (hη.differentiable one_ne_zero) (fun u =>
        NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hcone0]; exact hD u))
    have ha : a.1 = η a.2 := by
      have hm := C.fwd_mem_fakeLeaf hkn hp
      rw [hηG] at hm
      exact hm
    have hb : b.1 = η b.2 := by
      have hm := C.fwd_mem_fakeLeaf hkn hp'
      rw [hηG] at hm
      exact hm
    have hcone : ‖a.1 - b.1‖ ≤ 3 * δ / (1 - q) * ‖a.2 - b.2‖ := by
      rw [ha, hb, ← dist_eq_norm, ← dist_eq_norm, ← Real.coe_toNNReal _ hcone0]
      exact hLip.dist_le_mul _ _
    have hstep := hsub xk hxk a b hcone
    calc
      _ ≤ Real.exp (Real.sqrt δ) * ‖a - b‖ := hstep
      _ ≤ Real.exp (Real.sqrt δ) * (Real.exp (Real.sqrt δ * k) * ‖p - p'‖) :=
        mul_le_mul_of_nonneg_left (ih hkn) (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
        congr 2
        ring

private theorem fakeLeaf_constants (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      let q := Real.exp (-lam + Real.sqrt δ)
      q < 1 ∧ 2 * Real.sqrt δ ≤ lam ∧ δ ≤ Real.sqrt δ ∧
        3 * δ / (1 - q) ≤ 1 ∧ δ / (q * (1 - q)) ≤ 1 := by
  let q (t : ℝ) := Real.exp (-lam + Real.sqrt t)
  let cone (t : ℝ) := 1 - q t - 3 * t
  let slope (t : ℝ) := q t * (1 - q t) - t
  have hq0 : q 0 < 1 := by
    simpa [q] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hq00 : 0 < q 0 := Real.exp_pos _
  have hcone0 : 0 < cone 0 := by simpa [cone] using sub_pos.mpr hq0
  have hslope0 : 0 < slope 0 := by simpa [slope] using mul_pos hq00 (sub_pos.mpr hq0)
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hc : Continuous cone := by dsimp [cone, q]; fun_prop
  have hs : Continuous slope := by dsimp [slope, q]; fun_prop
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), q δ < 1 ∧ 0 < cone δ ∧ 0 < slope δ :=
    (hq.continuousAt.tendsto.eventually (eventually_lt_nhds hq0)).and
      ((hc.continuousAt.tendsto.eventually (eventually_gt_nhds hcone0)).and
       (hs.continuousAt.tendsto.eventually (eventually_gt_nhds hslope0)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min ε (min 1 ((lam / 2) ^ 2)), by positivity, ?_⟩
  intro δ hδ
  have hδ1 : δ ≤ 1 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδLam : δ ≤ (lam / 2) ^ 2 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsLam : Real.sqrt δ ≤ lam / 2 := Real.sqrt_le_iff.2 ⟨by positivity, hδLam⟩
  have hδs : δ ≤ Real.sqrt δ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hδ.1.le, pow_two]
    exact mul_le_of_le_one_left hδ.1.le hδ1
  have hmem : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2.trans_le (min_le_left _ _)
  obtain ⟨hqδ, hcδ, hsδ⟩ := hball δ hmem
  have hqPos : 0 < q δ := Real.exp_pos _
  refine ⟨hqδ, by linarith, hδs, ?_, ?_⟩
  · apply (div_le_iff₀ (sub_pos.mpr hqδ)).mpr
    have h : 0 < 1 - q δ - 3 * δ := hcδ
    linarith
  · apply (div_le_iff₀ (mul_pos hqPos (sub_pos.mpr hqδ))).mpr
    have h : 0 < q δ * (1 - q δ) - δ := hsδ
    linarith

private theorem coordinate_room {δ τ : ℝ} (hτ : 0 < τ) {r ξ : ℕ → ℝ}
    (hr : SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))))
    (hξ : SmallO ξ (fun n => Real.exp (-(δ * n)))) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt δ * n) * r n + 2 * ξ n < τ * Real.exp (-δ * n) := by
  have ht := hr.add (hξ.const_mul (2 : ℝ))
  simp only [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds hτ)] with n hn
  change r n / Real.exp (-(n * (δ + Real.sqrt δ))) +
    2 * (ξ n / Real.exp (-(δ * n))) < τ at hn
  have hden : 0 < Real.exp (-δ * n) := Real.exp_pos _
  apply (div_lt_iff₀ hden).mp
  rw [add_div, neg_mul δ]
  have he : Real.exp (Real.sqrt δ * n) * (Real.exp (-(δ * n)))⁻¹ =
      (Real.exp (-(n * (δ + Real.sqrt δ))))⁻¹ := by
    rw [← Real.exp_neg (-(δ * n)), ← Real.exp_neg (-(n * (δ + Real.sqrt δ))), ← Real.exp_add]
    congr 1
    ring
  have he' : Real.exp (Real.sqrt δ * n) * r n / Real.exp (-(δ * n)) =
      r n / Real.exp (-(n * (δ + Real.sqrt δ))) := by
    simp only [div_eq_mul_inv]
    rw [mul_right_comm, he, mul_comm]
  rw [he', mul_div_assoc]
  exact hn

/-- During the finite pullback the chart coordinates stay in the available balls, and two
points on the same fake centre-stable leaf separate at most at the centre-stable rate. -/
theorem subexp_fakeLeaf_with_domains_proof (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ τ > 0, ∀ r ξ : ℕ → ℝ,
      SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) →
      SmallO ξ (fun n => Real.exp (-(δ * n))) →
      ∃ n₀ : ℕ, ∀ n > n₀, ∀ x ∈ C.pesinSet τ, ∀ F : CSGraphFoliation du ds,
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ <
          δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)))) →
        ∀ z ∈ C.chartUnstable x, ‖C.fwd x n z‖ < ξ n →
        ∀ z₁ ∈ C.fakeLeaf x n F z, ∀ z₂ ∈ C.fakeLeaf x n F z, ‖z₁.2‖ < r n → ‖z₂.2‖ < r n →
        ∀ k ≤ n,
          C.chart ((⇑T)^[k] x) (C.fwd x k z₁) = (⇑T)^[k] (C.chart x z₁) ∧
          C.chart ((⇑T)^[k] x) (C.fwd x k z₂) = (⇑T)^[k] (C.chart x z₂) ∧
          dist ((⇑T)^[k] (C.chart x z₁)) ((⇑T)^[k] (C.chart x z₂)) ≤
            τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist (C.chart x z₁) (C.chart x z₂) ∧
          C.fwd x k z₁ ∈ Metric.ball 0 (C.rad ((⇑T)^[k] x)) ∧
          C.fwd x k z₂ ∈ Metric.ball 0 (C.rad ((⇑T)^[k] x)) := by
  obtain ⟨δ₂, hδ₂, hU⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  obtain ⟨α₃, δ₇, _, hδ₇, hF⟩ := fakeLeaf_graph_proof (M := M) lam hlam
  obtain ⟨δ₈, hδ₈, hS⟩ := subexp_chart_proof' (M := M) lam hlam K₀
  obtain ⟨δ₀, hδ₀, hc⟩ := fakeLeaf_constants lam hlam
  refine ⟨min δ₀ (min δ₂ (min δ₇ δ₈)), by positivity, ?_⟩
  intro δ hδ T μ du ds C hCK τ hτ r ξ hr hξ
  have h02 : δ < δ₂ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h07 : δ < δ₇ := hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h08 : δ < δ₈ := hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨K, α, _, hunstable⟩ := hU δ ⟨hδ.1, h02⟩ T μ du ds C
  let q := Real.exp (-lam + Real.sqrt δ)
  let κ := δ / (q * (1 - q))
  have hq0 : 0 < q := Real.exp_pos _
  have h0 := hc δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hq1 : q < 1 := h0.1
  have hδs : δ ≤ Real.sqrt δ := h0.2.2.1
  have hκ0 : 0 ≤ κ := div_nonneg hδ.1.le (mul_nonneg hq0.le (sub_nonneg.mpr hq1.le))
  have hκ1 : κ ≤ 1 := h0.2.2.2.2
  have hκeq : q * κ = δ / (1 - q) := by
    dsimp [κ]
    field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
  obtain ⟨N, hN⟩ := eventually_atTop.mp (coordinate_room hτ hr hξ)
  refine ⟨N, ?_⟩
  intro n hn x hx F hFD z hz hnz z₁ hz₁ z₂ hz₂ hr₁ hr₂ k hk
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hξ0 : 0 < ξ n := (norm_nonneg _).trans_lt hnz
  have hr0 : 0 ≤ r n := (norm_nonneg _).trans hr₁.le
  have hxreg : x ∈ C.reg := hx.1
  have hxrad : τ ≤ C.rad x := hx.2
  have hgraph (y : M) (hy : y ∈ C.reg) (j : ℕ) (v : Coord du ds) :
      ∃ η : Eu ds → Eu du, ContDiff ℝ 1 η ∧ C.fakeLeaf y j F v = {p | p.1 = η p.2} ∧
        ∀ b, ‖fderiv ℝ η b‖ ≤ 2 * δ / (1 - q) + q ^ j * κ := by
    obtain ⟨η, hη, hηG, hηD⟩ := hF δ ⟨hδ.1, h07⟩ T μ du ds C y hy j F κ hκ1
      (fun a b => (hFD a b).le) v
    refine ⟨η, hη, hηG, fun b => ?_⟩
    simpa only [q, ← Real.exp_nat_mul, mul_comm (j : ℝ)] using hηD b
  have hsub (y : M) (hy : y ∈ C.reg) (p p' : Coord du ds)
      (h : ‖p.1 - p'.1‖ ≤ 3 * δ / (1 - q) * ‖p.2 - p'.2‖) :
      ‖C.fext y p - C.fext y p'‖ ≤ Real.exp (Real.sqrt δ) * ‖p - p'‖ :=
    (hS δ ⟨hδ.1, h08⟩ T μ du ds C hCK y hy p p').2 h
  have hpair {p p' : Coord du ds} (hp : p ∈ C.fakeLeaf x n F z) (hp' : p' ∈ C.fakeLeaf x n F z) :=
    norm_fwd_sub_le_of_fakeLeaf C hxreg q hq0 hq1 hδ.1.le κ hκ0 hκeq.le F hgraph hsub hp hp'
  have hzself : z ∈ C.fakeLeaf x n F z := F.mem_self _
  have hziter (i : ℕ) (hi : i ≤ n) : ‖C.fwd x i z‖ ≤ q ^ (n - i) * ξ n := by
    let xn := (⇑T)^[n] x
    let xi := (⇑T)^[i] x
    have hxni : (⇑T)^[n - i] xi = xn := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]
    have hf : C.fwd xi (n - i) (C.fwd x i z) = C.fwd x n z := by
      have hf' := congrFun (C.fwd_add x i (n - i)) z
      rw [Nat.add_sub_of_le hi] at hf'
      exact hf'.symm
    have hb := C.bwd_fwd xi (n - i) (C.fwd x i z)
    rw [hxni, hf] at hb
    have hfwdn : C.fwd x n z ∈ C.chartUnstable xn := C.fwd_mem_chartUnstableAtRate hz n
    obtain ⟨η, _, _, _, _, _, hback⟩ := hunstable xn (C.iterate_mem_reg hxreg n)
    have h := hback (C.fwd x n z) hfwdn 0 (C.zero_mem_chartUnstable xn) (n - i)
    rw [hb, C.bwd_zero, sub_zero, sub_zero] at h
    exact h.trans (by
      dsimp [q]
      rw [← Real.exp_nat_mul, mul_comm ((n - i : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left hnz.le (Real.exp_pos _).le)
  have hzsmall (i : ℕ) (hi : i ≤ n) : ‖C.fwd x i z‖ ≤ ξ n :=
    (hziter i hi).trans (mul_le_of_le_one_left hξ0.le (pow_le_one₀ hq0.le hq1.le))
  have hclose {p : Coord du ds} (hp : p ∈ C.fakeLeaf x n F z) (hpR : ‖p.2‖ < r n) :
      ‖p - z‖ ≤ r n + q ^ n * ξ n := by
    obtain ⟨η, hη, hηG, hηD⟩ := hgraph x hxreg n z
    have hqn : q ^ n ≤ q := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      rw [hm, pow_succ']
      exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
    have hL (b : Eu ds) : ‖fderiv ℝ η b‖ ≤ 1 := by
      have hcalc : 2 * δ / (1 - q) + q ^ n * κ ≤ 3 * δ / (1 - q) := by
        have := (mul_le_mul_of_nonneg_right hqn hκ0).trans hκeq.le
        calc
          _ ≤ 2 * δ / (1 - q) + δ / (1 - q) := add_le_add_right this _
          _ = _ := by ring
      exact (hηD b).trans (hcalc.trans h0.2.2.2.1)
    have hLip : LipschitzWith 1 η :=
      lipschitzWith_of_nnNorm_fderiv_le (hη.differentiable one_ne_zero) (fun b =>
        NNReal.coe_le_coe.mp (hL b))
    have hp' : p.1 = η p.2 := by rwa [hηG] at hp
    have hz' : z.1 = η z.2 := by rwa [hηG] at hzself
    have hcoords : ‖p.1 - z.1‖ ≤ ‖p.2 - z.2‖ := by
      rw [hp', hz']
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hLip.dist_le_mul p.2 z.2
    have hz0 : ‖z‖ ≤ q ^ n * ξ n := by
      simpa [LyapunovCharts.fwd] using hziter 0 (Nat.zero_le n)
    calc
      ‖p - z‖ = ‖p.2 - z.2‖ := by
        rw [ChartA.norm_coord]
        exact max_eq_right hcoords
      _ ≤ ‖p.2‖ + ‖z.2‖ := norm_sub_le _ _
      _ ≤ r n + q ^ n * ξ n := add_le_add hpR.le ((norm_snd_le _).trans hz0)
  have hdec : Real.exp (Real.sqrt δ * n) * q ^ n ≤ 1 := by
    dsimp [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
    have ht := mul_nonneg (show 0 ≤ lam - 2 * Real.sqrt δ by linarith [h0.2.1])
      (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    nlinarith
  have hball (p : Coord du ds) (hp : p ∈ C.fakeLeaf x n F z) (hpR : ‖p.2‖ < r n)
      (i : ℕ) (hi : i ≤ n) : C.fwd x i p ∈ Metric.ball 0 (C.rad ((⇑T)^[i] x)) := by
    have hiR : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
    have he : Real.exp (Real.sqrt δ * i) ≤ Real.exp (Real.sqrt δ * n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hiR (Real.sqrt_nonneg _))
    have hpz := (hpair hp hzself i hi).trans
      (mul_le_mul he (hclose hp hpR) (norm_nonneg _) (Real.exp_pos _).le)
    have hb : ‖C.fwd x i p‖ ≤ Real.exp (Real.sqrt δ * n) * r n + 2 * ξ n := by
      have hprod := mul_le_mul_of_nonneg_right hdec hξ0.le
      have htri : ‖C.fwd x i p‖ ≤ ‖C.fwd x i z‖ + ‖C.fwd x i p - C.fwd x i z‖ :=
        norm_le_norm_add_norm_sub' _ _
      linarith only [htri, hzsmall i hi, hpz, hprod]
    have hR : τ * Real.exp (-δ * n) ≤ C.rad ((⇑T)^[i] x) := by
      calc
        _ ≤ C.rad x * Real.exp (-δ * i) :=
          mul_le_mul hxrad (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hiR (neg_nonpos.mpr hδ.1.le)))
            (Real.exp_pos _).le ((C.rad_pos _ hxreg).le)
        _ ≤ _ := by rw [mul_comm]; exact C.rad_iterate_lower hxreg i
    rw [Metric.mem_ball, dist_zero_right]
    exact (hb.trans_lt (hN _ hn.le)).trans_le hR
  have hball₁ (i : ℕ) (hi : i ≤ n) := hball z₁ hz₁ hr₁ i hi
  have hball₂ (i : ℕ) (hi : i ≤ n) := hball z₂ hz₂ hr₂ i hi
  have hmove₁ := C.chart_fwd_eq_iterate_of_mem hxreg z₁ k
    (fun i hi => hball₁ i (hi.le.trans hk))
  have hmove₂ := C.chart_fwd_eq_iterate_of_mem hxreg z₂ k
    (fun i hi => hball₂ i (hi.le.trans hk))
  refine ⟨hmove₁, hmove₂, ?_, hball₁ k hk, hball₂ k hk⟩
  let xk := (⇑T)^[k] x
  have hxk : xk ∈ C.reg := C.iterate_mem_reg hxreg k
  have hkR : 0 < C.rad xk := C.rad_pos _ hxk
  have hR : (C.rad xk)⁻¹ ≤ τ⁻¹ * Real.exp (δ * k) := by
    rw [show δ * (k : ℝ) = -(-δ * k) by ring, Real.exp_neg, ← mul_inv]
    apply (inv_le_inv₀ hkR (mul_pos hτ (Real.exp_pos _))).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hxrad (Real.exp_pos _).le).trans (C.rad_iterate_lower hxreg k)
  have hInitial : ‖z₁ - z₂‖ ≤ τ⁻¹ * dist (C.chart x z₁) (C.chart x z₂) := by
    have h := C.dist_le_chart x hxreg z₁ (hball₁ 0 (Nat.zero_le _)) z₂ (hball₂ 0 (Nat.zero_le _))
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((inv_le_inv₀ (C.rad_pos _ hxreg) hτ).2 hxrad) dist_nonneg)
  rw [← hmove₁, ← hmove₂]
  calc
    _ ≤ (C.rad xk)⁻¹ * ‖C.fwd x k z₁ - C.fwd x k z₂‖ := by
      rw [← dist_eq_norm]
      exact C.dist_chart_le _ hxk _ (hball₁ k hk) _ (hball₂ k hk)
    _ ≤ τ⁻¹ * Real.exp (δ * k) *
        (Real.exp (Real.sqrt δ * k) * (τ⁻¹ * dist (C.chart x z₁) (C.chart x z₂))) := by
      refine mul_le_mul hR ((hpair hz₁ hz₂ k hk).trans
        (mul_le_mul_of_nonneg_left hInitial (Real.exp_pos _).le)) (norm_nonneg _) (by positivity)
    _ = τ⁻¹ ^ 2 * Real.exp ((δ + Real.sqrt δ) * k) * dist (C.chart x z₁) (C.chart x z₂) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr
      linarith

/-- The subexponential estimate for actual fake-leaf orbits. -/
theorem subexp_fakeLeaf_proof (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ τ > 0, ∀ r ξ : ℕ → ℝ,
      SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) →
      SmallO ξ (fun n => Real.exp (-(δ * n))) →
      ∃ n₀ : ℕ, ∀ n > n₀, ∀ x ∈ C.pesinSet τ, ∀ F : CSGraphFoliation du ds,
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ <
          δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)))) →
        ∀ z ∈ C.chartUnstable x, ‖C.fwd x n z‖ < ξ n →
        ∀ z₁ ∈ C.fakeLeaf x n F z, ∀ z₂ ∈ C.fakeLeaf x n F z, ‖z₁.2‖ < r n → ‖z₂.2‖ < r n →
        ∀ k ≤ n,
          C.chart ((⇑T)^[k] x) (C.fwd x k z₁) = (⇑T)^[k] (C.chart x z₁) ∧
          C.chart ((⇑T)^[k] x) (C.fwd x k z₂) = (⇑T)^[k] (C.chart x z₂) ∧
          dist ((⇑T)^[k] (C.chart x z₁)) ((⇑T)^[k] (C.chart x z₂)) ≤
            τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist (C.chart x z₁) (C.chart x z₂) := by
  obtain ⟨δ₀, hδ₀, h⟩ := subexp_fakeLeaf_with_domains_proof (M := M) lam hlam K₀
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ T μ du ds C hK τ hτ r ξ hr hξ
  obtain ⟨N, hN⟩ := h δ hδ T μ du ds C hK τ hτ r ξ hr hξ
  refine ⟨N, ?_⟩
  intro n hn x hx F hF z hz hzSmall p hp q hq hpR hqR k hk
  have h := hN n hn x hx F hF z hz hzSmall p hp q hq hpR hqR k hk
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end RenormalisationCLT.Pesin.Maldonado
