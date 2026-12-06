import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits
import RenormalisationCLT.Pesin.Defs.Unstable

/-! A backward orbit approaching exponentially has the strong unstable decay rate. -/

open Set Filter Topology Metric MeasureTheory Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam : ℝ} {du ds : ℕ}

include hRiem in
/-- Using arbitrarily fine Lyapunov charts, any backward exponential
approach is eventually at least as fast as one quarter of the smallest
positive exponent. -/
theorem globalUnstable_eventually_quarter_rate (hlam : 0 < lam)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (hδlim : Tendsto δ atTop (𝓝 0))
    (C : ∀ j, LyapunovCharts T μ lam (δ j) du ds)
    {x y : M} (hx : ∀ j, x ∈ (C j).reg) (hy : y ∈ Pesin.globalUnstable T x) :
    ∀ᶠ n : ℕ in atTop, dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ Real.exp (-(lam / 4 * n)) := by
  obtain ⟨c, hc, hRate⟩ := hy
  let γ := min (c / 4) (lam / 4)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγc : γ ≤ c / 4 := min_le_left _ _
  have hγl : γ ≤ lam / 4 := min_le_right _ _
  obtain ⟨δ₀, hδ₀, hCon⟩ := unstable_contraction_small (M := M) lam hlam
  have hs : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t + t < Real.exp γ :=
    ((Real.continuous_exp.continuousAt).add continuousAt_id).eventually_lt_const
      (by simp [Real.one_lt_exp_iff.mpr hγ])
  have hu : ∀ᶠ t : ℝ in 𝓝 0, Real.exp (γ - (lam - t)) + t * Real.exp (-γ) < 1 := by
    have hcont : ContinuousAt (fun t : ℝ => Real.exp (γ - (lam - t)) + t * Real.exp (-γ)) 0 := by
      fun_prop
    exact hcont.eventually_lt_const (by
      simp only [sub_zero, zero_mul, add_zero, Real.exp_lt_one_iff]
      linarith)
  have hgap : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t + 3 * t < Real.exp (lam - t) := by
    have h₁ : ContinuousAt (fun t : ℝ => Real.exp t + 3 * t) 0 := by fun_prop
    have h₂ : ContinuousAt (fun t : ℝ => Real.exp (lam - t)) 0 := by fun_prop
    exact h₁.eventually_lt h₂ (by simpa using Real.one_lt_exp_iff.mpr hlam)
  have hfast : ∀ᶠ t : ℝ in 𝓝 0, Real.exp (lam / 2) < Real.exp (lam - t) - t := by
    have hcont : ContinuousAt (fun t : ℝ => Real.exp (lam - t) - t) 0 := by fun_prop
    exact continuousAt_const.eventually_lt hcont
      (by simp only [sub_zero, Real.exp_lt_exp]; linarith)
  have hd : ∀ᶠ t : ℝ in 𝓝 0, t < min δ₀ (c / 4) :=
    Iio_mem_nhds (by positivity)
  obtain ⟨j, hj₁, hj₂, hj₃, hj₄, hj₅⟩ := (hδlim.eventually (hs.and (hu.and (hgap.and (hfast.and hd))))).exists
  have hjc : δ j < c / 4 := hj₅.trans_le (min_le_right _ _)
  have hjd : δ j ∈ Ioo 0 δ₀ := ⟨hδ j, hj₅.trans_le (min_le_left _ _)⟩
  have hRate' : ∀ᶠ n : ℕ in atTop, dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤
      Real.exp (-(c * n)) := hRate.mono (fun _ hn => by simpa only [neg_mul] using hn)
  obtain ⟨N, p, hp, hpRate, hpChart⟩ := chart_coordinate_backward_growth (I := I) (C j) (y := y) (c := c) (γ := γ)
    (Real.exp_pos (-(δ j))) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hδ j).le))
    (hδ j).le (by linarith) (by linarith) (hx j) hRate'
  let x' := (⇑T.symm)^[N] x
  let y' := (⇑T.symm)^[N] y
  have hx' : x' ∈ (C j).reg := (C j).symm_iterate_mem_reg (hx j) N
  have hpU : p ∈ (C j).chartUnstable x' :=
    chartUnstableAtRate_subset_of_admissible (C j) hx' (hδ j).le hj₁ hj₂ hj₃ hj₄.le hpRate
  have hpD : y' ∈ (C j).localUnstable x' (Real.exp (-(δ j)) * (C j).rad x') :=
    ⟨p, ⟨hpU, ((norm_fst_le p).trans_lt (mem_ball_zero_iff.mp hp))⟩, hpChart⟩
  have hBack (n : ℕ) := hCon (δ j) hjd T μ du ds (C j) x' hx' y' hpD n
  let B := ((C j).rad x')⁻¹ ^ 2 * dist x' y' * Real.exp (lam / 2 * N)
  have hBound (n : ℕ) (hn : N ≤ n) :
      dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ B * Real.exp (-(lam / 2 * n)) := by
    have hN : n - N + N = n := Nat.sub_add_cancel hn
    have hxN : (⇑T.symm)^[n - N] x' = (⇑T.symm)^[n] x := by
      change (⇑T.symm)^[n - N] ((⇑T.symm)^[N] x) = _
      rw [← Function.iterate_add_apply, hN]
    have hyN : (⇑T.symm)^[n - N] y' = (⇑T.symm)^[n] y := by
      change (⇑T.symm)^[n - N] ((⇑T.symm)^[N] y) = _
      rw [← Function.iterate_add_apply, hN]
    have hd := hBack (n - N)
    rw [hxN, hyN] at hd
    refine hd.trans_eq ?_
    dsimp only [B]
    have he : Real.exp (-(lam / 2) * ((n - N : ℕ) : ℝ)) =
        Real.exp (lam / 2 * N) * Real.exp (-(lam / 2 * n)) := by
      rw [← Real.exp_add, Nat.cast_sub hn]
      congr 1
      ring
    rw [he]
    ring
  filter_upwards [eventually_ge_atTop N, PesinUnstable.eventually_mul_exp_le (C := B)
    (show 0 < lam / 2 by positivity)] with n hn h
  exact (hBound n hn).trans (by convert h using 2; ring)

end RenormalisationCLT.Pesin.Maldonado
