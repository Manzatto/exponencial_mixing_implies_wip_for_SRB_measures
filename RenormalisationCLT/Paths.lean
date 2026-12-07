import RenormalisationCLT.Section2BL

/-!
# Polygonal paths and concatenation

The polygonal path in Section 2.3 and the concatenation estimates in Section 4.1.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

/-! ### The truncation `clamp01` and sums of truncated ramps -/

theorem clamp01_of_nonpos {s : ℝ} (hs : s ≤ 0) : clamp01 s = 0 := by
  unfold clamp01
  rw [min_eq_left (by linarith)]
  exact max_eq_left hs

theorem clamp01_of_one_le {s : ℝ} (hs : 1 ≤ s) : clamp01 s = 1 := by
  unfold clamp01
  rw [min_eq_right hs]
  norm_num

theorem clamp01_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp01 s = s := by
  unfold clamp01
  rw [min_eq_left h1, max_eq_right h0]

theorem clamp01_mono : Monotone clamp01 := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- Clamping the time to `[0,1]` does not change the ramps `clamp01 (m s - j)` for `j < m`. -/
theorem clamp01_projIcc (m j : ℕ) (hj : j < m) (s : ℝ) :
    clamp01 (m * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) - j) = clamp01 (m * s - j) := by
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [Set.coe_projIcc]
  rcases le_or_gt s 0 with h0 | h0
  · rw [min_eq_right (by linarith), max_eq_left h0, clamp01_of_nonpos (by linarith),
      clamp01_of_nonpos (by nlinarith)]
  rcases le_or_gt 1 s with h1 | h1
  · rw [min_eq_left h1, max_eq_right zero_le_one, clamp01_of_one_le (by linarith),
      clamp01_of_one_le (by nlinarith)]
  · rw [min_eq_right h1.le, max_eq_right h0.le]

theorem sum_clamp_eq_aux (a : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ N, ⌊s⌋₊ + 1 ≤ N → ∑ i ∈ Finset.range N, a i * clamp01 (s - i) =
      ∑ i ∈ Finset.range ⌊s⌋₊, a i + (s - ⌊s⌋₊) * a ⌊s⌋₊ := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have : (i : ℝ) + 1 ≤ ⌊s⌋₊ := by exact_mod_cast hi
      rw [clamp01_of_one_le (by linarith [Nat.floor_le hs]), mul_one]
    · rw [clamp01_of_mem (by linarith [Nat.floor_le hs]) (by linarith [Nat.lt_floor_add_one s]),
        mul_comm]
  | succ N hN ih =>
    have : (⌊s⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    rw [Finset.sum_range_succ, ih, clamp01_of_nonpos (by linarith [Nat.lt_floor_add_one s]),
      mul_zero, add_zero]

/-- A sum of truncated ramps is the polygonal interpolation of the partial sums. -/
theorem sum_clamp_eq (a : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : s ≤ N) :
    ∑ i ∈ Finset.range N, a i * clamp01 (s - i) =
      ∑ i ∈ Finset.range ⌊s⌋₊, a i + (s - ⌊s⌋₊) * a ⌊s⌋₊ := by
  have hfl : ⌊s⌋₊ ≤ N := Nat.floor_le_of_le hN
  rw [← sum_clamp_eq_aux a hs (N + 1) (by omega), Finset.sum_range_succ,
    clamp01_of_nonpos (by linarith), mul_zero, add_zero]

theorem sum_clamp_one (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    ∑ i ∈ Finset.range N, clamp01 (s - i) = s := by
  have := sum_clamp_eq (fun _ => (1 : ℝ)) hs0 hsN
  simp only [one_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [this]
  ring

/-- The sum of ramps is bounded by the maximum of the partial sums at the grid points. -/
theorem abs_sum_clamp_le (a : ℕ → ℝ) (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    |∑ i ∈ Finset.range N, a i * clamp01 (s - i)| ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ i ∈ Finset.range k, a i|) := by
  rw [sum_clamp_eq a hs0 hsN]
  have hkN : ⌊s⌋₊ ≤ N := Nat.floor_le_of_le hsN
  have hθ0 : 0 ≤ s - ⌊s⌋₊ := sub_nonneg.mpr (Nat.floor_le hs0)
  rcases hkN.lt_or_eq with hlt | heq
  · have hθ1 : s - ⌊s⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one s]
    have e : ∑ i ∈ Finset.range ⌊s⌋₊, a i + (s - ⌊s⌋₊) * a ⌊s⌋₊ =
        (1 - (s - ⌊s⌋₊)) * ∑ i ∈ Finset.range ⌊s⌋₊, a i +
          (s - ⌊s⌋₊) * ∑ i ∈ Finset.range (⌊s⌋₊ + 1), a i := by
      rw [Finset.sum_range_succ]; ring
    rw [e]
    have h1 : |∑ i ∈ Finset.range ⌊s⌋₊, a i| ≤ (Finset.range (N + 1)).sup'
        Finset.nonempty_range_add_one (fun k => |∑ i ∈ Finset.range k, a i|) :=
      Finset.le_sup' (f := fun k => |∑ i ∈ Finset.range k, a i|)
        (Finset.mem_range.mpr (by omega))
    have h2 : |∑ i ∈ Finset.range (⌊s⌋₊ + 1), a i| ≤ (Finset.range (N + 1)).sup'
        Finset.nonempty_range_add_one (fun k => |∑ i ∈ Finset.range k, a i|) :=
      Finset.le_sup' (f := fun k => |∑ i ∈ Finset.range k, a i|)
        (Finset.mem_range.mpr (by omega))
    calc _ ≤ |(1 - (s - ⌊s⌋₊)) * ∑ i ∈ Finset.range ⌊s⌋₊, a i| +
          |(s - ⌊s⌋₊) * ∑ i ∈ Finset.range (⌊s⌋₊ + 1), a i| := abs_add_le _ _
      _ = (1 - (s - ⌊s⌋₊)) * |∑ i ∈ Finset.range ⌊s⌋₊, a i| +
          (s - ⌊s⌋₊) * |∑ i ∈ Finset.range (⌊s⌋₊ + 1), a i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ (1 - (s - ⌊s⌋₊)) * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            (fun k => |∑ i ∈ Finset.range k, a i|) +
          (s - ⌊s⌋₊) * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            (fun k => |∑ i ∈ Finset.range k, a i|) := by
        gcongr
      _ = _ := by ring
  · have hθ : s - ⌊s⌋₊ = 0 := by
      have := Nat.floor_le hs0
      rw [heq] at this ⊢
      linarith
    rw [hθ, zero_mul, add_zero]
    exact Finset.le_sup' (f := fun k => |∑ i ∈ Finset.range k, a i|)
      (Finset.mem_range.mpr (by omega))

/-- The sum of ramps with coefficients bounded by `A` is `A`-Lipschitz on `[0, N]`. -/
theorem abs_sum_clamp_sub_le (a : ℕ → ℝ) (A : ℝ) (ha : ∀ i, |a i| ≤ A) (N : ℕ) {s s' : ℝ}
    (hs0 : 0 ≤ s) (hsN : s ≤ N) (hs'0 : 0 ≤ s') (hs'N : s' ≤ N) :
    |∑ i ∈ Finset.range N, a i * clamp01 (s - i) - ∑ i ∈ Finset.range N, a i * clamp01 (s' - i)| ≤
      A * |s - s'| := by
  wlog h : s' ≤ s generalizing s s'
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this hs'0 hs'N hs0 hsN (not_le.mp h).le
  rw [← Finset.sum_sub_distrib, abs_of_nonneg (sub_nonneg.mpr h)]
  calc _ ≤ ∑ i ∈ Finset.range N, |a i * clamp01 (s - i) - a i * clamp01 (s' - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, A * (clamp01 (s - i) - clamp01 (s' - i)) :=
        Finset.sum_le_sum fun i _ => by
          have hmono : 0 ≤ clamp01 (s - i) - clamp01 (s' - i) :=
            sub_nonneg.mpr (clamp01_mono (by linarith))
          rw [← mul_sub, abs_mul, abs_of_nonneg hmono]
          exact mul_le_mul_of_nonneg_right (ha i) hmono
    _ = A * (s - s') := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_clamp_one N hs0 hsN,
          sum_clamp_one N hs'0 hs'N]

theorem birkhoffSum_eq_sum {M : Type*} (T : M → M) (u : M → ℝ) (k : ℕ) (x : M) :
    birkhoffSum T u k x = ∑ i ∈ Finset.range k, u (T^[i] x) := rfl

theorem dist_ev_le (w w' : PathSpace) (s : ℝ) : dist (ev w s) (ev w' s) ≤ dist w w' :=
  ContinuousMap.dist_apply_le_dist _

/-! ### General polygonal paths -/

section Polygonal

variable {M : Type*} (T : M → M) (u : M → ℝ)

theorem polygonal_apply (n : ℕ) (x : M) (t : I) :
    polygonal T u n x t =
      (∑ i ∈ Finset.range n, u (T^[i] x) * clamp01 (n * (t : ℝ) - i)) / Real.sqrt n := rfl

/-- The polygonal path agrees with formula (1.3) of the paper. -/
theorem polygonal_apply_floor (n : ℕ) (hn : 1 ≤ n) (x : M) (t : I) :
    polygonal T u n x t =
      (birkhoffSum T u ⌊(n : ℝ) * t⌋₊ x +
        ((n : ℝ) * t - ⌊(n : ℝ) * t⌋₊) * u (T^[⌊(n : ℝ) * t⌋₊] x)) / Real.sqrt n := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [polygonal_apply, sum_clamp_eq (fun i => u (T^[i] x)) (by positivity)
    (mul_le_of_le_one_right (Nat.cast_nonneg n) ht1), birkhoffSum_eq_sum]

/-- `W_n(k/n) = S_k u / √n`. -/
theorem polygonal_grid (n k : ℕ) (hk : k ≤ n) (x : M) :
    ev (polygonal T u n x) ((k : ℝ) / n) = birkhoffSum T u k x / Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := by omega
    subst this
    simp [ev, polygonal_apply]
  have hkn : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩
  simp only [ev, projIcc_of_mem _ hkn]
  rw [polygonal_apply]
  simp only
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
    sum_clamp_eq _ (by positivity) (by exact_mod_cast hk), Nat.floor_natCast, sub_self, zero_mul,
    add_zero, birkhoffSum_eq_sum]

theorem polygonal_zero (n : ℕ) (x : M) : polygonal T u n x 0 = 0 := by
  rw [polygonal_apply, Finset.sum_eq_zero, zero_div]
  intro i _
  rw [clamp01_of_nonpos, mul_zero]
  simp

theorem polygonal_one (n : ℕ) (x : M) :
    polygonal T u n x 1 = birkhoffSum T u n x / Real.sqrt n := by
  rw [polygonal_apply]
  simp only [Set.Icc.coe_one, mul_one]
  rw [sum_clamp_eq _ (Nat.cast_nonneg n) le_rfl, Nat.floor_natCast, sub_self, zero_mul, add_zero,
    birkhoffSum_eq_sum]

/-- The polygonal path of a bounded function differs from the polygonal path of another
function on the same interpolation times by at most the maximum at those times (equation (6)). -/
theorem dist_polygonal_le (n : ℕ) (x y : M) (v : M → ℝ) :
    dist (polygonal T u n x) (polygonal T v n y) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i => |birkhoffSum T u i x - birkhoffSum T v i y|) / Real.sqrt n := by
  have hfun : (fun i => |birkhoffSum T u i x - birkhoffSum T v i y|) =
      fun k => |∑ i ∈ Finset.range k, (u (T^[i] x) - v (T^[i] y))| := by
    funext k
    simp [birkhoffSum_eq_sum, Finset.sum_sub_distrib]
  rw [hfun]
  have hM : 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |∑ i ∈ Finset.range k, (u (T^[i] x) - v (T^[i] y))|) :=
    (abs_nonneg _).trans (Finset.le_sup' (f := fun k =>
      |∑ i ∈ Finset.range k, (u (T^[i] x) - v (T^[i] y))|) (Finset.self_mem_range_succ n))
  rw [ContinuousMap.dist_le (div_nonneg hM (Real.sqrt_nonneg _))]
  intro t
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [polygonal_apply, polygonal_apply, Real.dist_eq, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact abs_sum_clamp_le (fun i => u (T^[i] x) - v (T^[i] y)) n (by positivity)
    (mul_le_of_le_one_right (Nat.cast_nonneg n) ht1)

/-- Equation (6). -/
theorem polygonal_dist_eq_max (n : ℕ) (hn : 1 ≤ n) (x y : M) :
    dist (polygonal T u n x) (polygonal T u n y) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i => |birkhoffSum T u i x - birkhoffSum T u i y|) / Real.sqrt n := by
  refine le_antisymm (dist_polygonal_le T u n x y u) ?_
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [div_le_iff₀ hsq]
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := dist_ev_le (polygonal T u n x) (polygonal T u n y) ((i : ℝ) / n)
  rw [polygonal_grid T u n i hi' x, polygonal_grid T u n i hi' y, Real.dist_eq, ← sub_div,
    abs_div, abs_of_pos hsq, div_le_iff₀ hsq] at h
  exact h

theorem continuous_polygonal [TopologicalSpace M] (hT : Continuous T) (hu : Continuous u)
    (n : ℕ) : Continuous (polygonal T u n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  show Continuous fun p : M × I =>
    (∑ i ∈ Finset.range n, u (T^[i] p.1) * clamp01 (n * (p.2 : ℝ) - i)) / Real.sqrt n
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact (hu.comp ((hT.iterate i).comp continuous_fst)).mul (continuous_clamp01.comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))

end Polygonal

/-! ### The concatenation map -/

theorem continuous_concat : Continuous concat := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  show Continuous fun q : (PathSpace × PathSpace) × I =>
    (ev q.1.1 (2 * (q.2 : ℝ)) + ev q.1.2 (2 * (q.2 : ℝ) - 1) - q.1.2 0) / Real.sqrt 2
  simp only [ev]
  refine Continuous.div_const (Continuous.sub (Continuous.add ?_ ?_) ?_) _
  · exact Continuous.eval (continuous_fst.comp continuous_fst) (continuous_projIcc.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  · exact Continuous.eval (continuous_snd.comp continuous_fst) (continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
  · exact Continuous.eval (continuous_snd.comp continuous_fst) continuous_const

/-- The concatenation estimate of Section 4.1, on `𝒞₀ × 𝒞₀`. -/
theorem concat_norm_sub_le (u u' v v' : PathSpace) (hv : v 0 = 0) (hv' : v' 0 = 0) :
    dist (concat (u, v)) (concat (u', v')) ≤ (dist u u' + dist v v') / Real.sqrt 2 := by
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  show dist ((ev u (2 * (t : ℝ)) + ev v (2 * (t : ℝ) - 1) - v 0) / Real.sqrt 2)
    ((ev u' (2 * (t : ℝ)) + ev v' (2 * (t : ℝ) - 1) - v' 0) / Real.sqrt 2) ≤ _
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2), hv, hv']
  gcongr
  have h1 := dist_ev_le u u' (2 * (t : ℝ))
  have h2 := dist_ev_le v v' (2 * (t : ℝ) - 1)
  rw [Real.dist_eq] at h1 h2
  have e : ev u (2 * (t : ℝ)) + ev v (2 * (t : ℝ) - 1) - 0 - (ev u' (2 * (t : ℝ)) +
      ev v' (2 * (t : ℝ) - 1) - 0) =
      (ev u (2 * (t : ℝ)) - ev u' (2 * (t : ℝ))) + (ev v (2 * (t : ℝ) - 1) - ev v' (2 * (t : ℝ) - 1)) := by
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `concat p 0 = p.1 0 / √2`. -/
theorem concat_apply_zero' (p : PathSpace × PathSpace) : concat p 0 = p.1 0 / Real.sqrt 2 := by
  show (ev p.1 (2 * ((0 : I) : ℝ)) + ev p.2 (2 * ((0 : I) : ℝ) - 1) - p.2 0) / Real.sqrt 2 = _
  have h0 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 :=
    Subtype.ext (by simp)
  have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ) - 1) = 0 :=
    Subtype.ext (by norm_num [Set.coe_projIcc])
  simp only [ev, h0, h1, add_sub_cancel_right]

/-- The correct version of `concat_apply_zero`, on `𝒞₀ × 𝒞₀`. -/
theorem concat_apply_zero_of (p : PathSpace × PathSpace) (hp : p.1 0 = 0) : concat p 0 = 0 := by
  rw [concat_apply_zero', hp, zero_div]

/-- Counterexample to `concat_apply_zero` for paths not starting at `0`. -/
theorem concat_apply_zero_false : ¬ ∀ p : PathSpace × PathSpace, concat p 0 = 0 := by
  intro h
  have := h (ContinuousMap.const _ 1, 0)
  rw [concat_apply_zero'] at this
  have : (0 : ℝ) < (ContinuousMap.const I (1 : ℝ)) 0 / Real.sqrt 2 := by simp
  linarith

theorem ev_one_concat (u v : PathSpace) (hv : v 0 = 0) :
    concat (u, v) 1 = (u 1 + v 1) / Real.sqrt 2 := by
  show (ev u (2 * ((1 : I) : ℝ)) + ev v (2 * ((1 : I) : ℝ) - 1) - v 0) / Real.sqrt 2 = _
  have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ)) = 1 :=
    Subtype.ext (by simp [Set.coe_projIcc])
  have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 :=
    Subtype.ext (by norm_num [Set.coe_projIcc])
  simp only [ev, h1, h2, hv, sub_zero]

/-! ### Lemmas 6.1 and 6.2 -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem Standing.continuous_f (S : Standing M) : Continuous S.f := by
  obtain ⟨A, a, h, -, -, -, -, hf⟩ := S.f_holder
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hg : Continuous fun y => h * dist y x ^ S.α :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      fun _ => Or.inr S.α_pos.le)
  have hlim : Tendsto (fun y => h * dist y x ^ S.α) (𝓝 x) (𝓝 0) := by
    have := hg.tendsto x
    simpa [Real.zero_rpow S.α_pos.ne'] using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hlim
  rw [Real.dist_eq]
  exact hf y x

theorem Standing.continuous_W (S : Standing M) (n : ℕ) : Continuous (S.W n) :=
  continuous_polygonal _ _ S.T.continuous S.continuous_f n

theorem Standing.measurable_W (S : Standing M) (n : ℕ) : Measurable (S.W n) :=
  (S.continuous_W n).measurable

theorem Standing.measurable_U (S : Standing M) (n : ℕ) : Measurable (S.U n) :=
  (S.measurable_W n).comp (S.T.symm.continuous.iterate n).measurable

theorem Standing.measurable_V (S : Standing M) (n : ℕ) : Measurable (S.V n) :=
  S.measurable_W n

/-- **Lemma 4.1**. -/
theorem Lemma_4_1 (S : Standing M) (m : ℕ) (hm : 1 ≤ m) (x : M) :
    S.W (2 * m) (S.T.symm^[m] x) = concat (S.U m x, S.V m x) := by
  set y := S.T.symm^[m] x with hy
  have hTy : S.T^[m] y = x :=
    Function.LeftInverse.iterate (g := S.T) (f := S.T.symm) (fun z => S.T.apply_symm_apply z) m x
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  ext t
  have eU : ev (S.U m x) (2 * (t : ℝ)) =
      (∑ i ∈ Finset.range m, S.f (S.T^[i] y) * clamp01 (m * (2 * (t : ℝ)) - i)) /
        Real.sqrt m := by
    simp only [ev, Standing.U, Standing.W]
    rw [polygonal_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [clamp01_projIcc m i (Finset.mem_range.mp hi)]
  have eV : ev (S.V m x) (2 * (t : ℝ) - 1) =
      (∑ i ∈ Finset.range m, S.f (S.T^[i] x) * clamp01 (m * (2 * (t : ℝ) - 1) - i)) /
        Real.sqrt m := by
    simp only [ev, Standing.V, Standing.W]
    rw [polygonal_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [clamp01_projIcc m i (Finset.mem_range.mp hi)]
  have e0 : S.V m x 0 = 0 := polygonal_zero _ _ _ _
  have eW : S.W (2 * m) y t =
      (∑ i ∈ Finset.range m, S.f (S.T^[i] y) * clamp01 (m * (2 * (t : ℝ)) - i) +
        ∑ i ∈ Finset.range m, S.f (S.T^[i] x) * clamp01 (m * (2 * (t : ℝ) - 1) - i)) /
        Real.sqrt (2 * m : ℕ) := by
    simp only [Standing.W]
    rw [polygonal_apply, show Finset.range (2 * m) = Finset.range (m + m) by rw [two_mul],
      Finset.sum_range_add]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      push_cast
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm m i, Function.iterate_add_apply, hTy]
      congr 2
      push_cast
      ring
  show S.W (2 * m) y t =
    (ev (S.U m x) (2 * (t : ℝ)) + ev (S.V m x) (2 * (t : ℝ) - 1) - S.V m x 0) / Real.sqrt 2
  rw [eW, eU, eV, e0, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two, sub_zero,
    ← add_div, div_div, mul_comm (Real.sqrt m)]

/-- **Lemma 4.1**, consequence: `ℙ_{2m} = Γ_* Law_μ(U_m, V_m)`. -/
theorem Lemma_4_1_law (S : Standing M) (m : ℕ) (hm : 1 ≤ m) :
    (S.P (2 * m) : Measure PathSpace) =
      (S.μ.map (fun x => (S.U m x, S.V m x))).map concat := by
  have hUV : Measurable fun x => (S.U m x, S.V m x) :=
    (S.measurable_U m).prodMk (S.measurable_V m)
  rw [Measure.map_map continuous_concat.measurable hUV]
  have hfun : concat ∘ (fun x => (S.U m x, S.V m x)) = S.W (2 * m) ∘ (S.T.symm^[m]) := by
    funext x
    exact (Lemma_4_1 S m hm x).symm
  rw [hfun, ← Measure.map_map (S.measurable_W _) (S.T.symm.continuous.iterate m).measurable]
  have hmp : MeasurePreserving (S.T.symm^[m]) S.μ S.μ := by
    have h1 : MeasurePreserving S.T.toMeasurableEquiv S.μ S.μ := S.inv
    exact (MeasurePreserving.symm _ h1).iterate m
  rw [hmp.map_eq]
  rfl

/-- **Lemma 4.2**. Here `a` is any bound for `‖f‖_∞`. -/
theorem Lemma_4_2 (S : Standing M) (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : ∀ y, |S.f y| ≤ a) :
    (∀ x, dist (S.W n x) (S.W (2 * (n / 2)) x) ≤ 2 * a / Real.sqrt n) ∧
    dBL (S.P n : Measure PathSpace) (S.P (2 * (n / 2)) : Measure PathSpace) ≤
      2 * a / Real.sqrt n := by
  set n' := 2 * (n / 2) with hn'
  have hn'1 : 1 ≤ n' := by omega
  have hn'n : n' ≤ n := by omega
  have hnn' : n ≤ n' + 1 := by omega
  have hpt : ∀ x, dist (S.W n x) (S.W n' x) ≤ 2 * a / Real.sqrt n := by
    intro x
    have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha x)
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hn'nR : (n' : ℝ) ≤ n := by exact_mod_cast hn'n
    have hnn'R : (n : ℝ) ≤ n' + 1 := by exact_mod_cast hnn'
    have hn'1R : (1 : ℝ) ≤ n' := by exact_mod_cast hn'1
    simp only [Standing.W]
    rw [polygonal_apply, polygonal_apply, Real.dist_eq]
    set c : ℕ → ℝ := fun i => S.f (S.T^[i] x) with hc
    have hc' : ∀ i, |c i| ≤ a := fun i => ha _
    have hs1 : (n' : ℝ) * t ≤ n' := mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
    have hs2 : (n : ℝ) * t ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
    have hext : ∑ i ∈ Finset.range n', c i * clamp01 (n' * (t : ℝ) - i) =
        ∑ i ∈ Finset.range n, c i * clamp01 (n' * (t : ℝ) - i) := by
      rw [sum_clamp_eq c (by positivity) hs1, sum_clamp_eq c (by positivity) (hs1.trans hn'nR)]
    rw [hext]
    set A := ∑ i ∈ Finset.range n, c i * clamp01 (n * (t : ℝ) - i) with hA
    set B := ∑ i ∈ Finset.range n, c i * clamp01 (n' * (t : ℝ) - i) with hB
    have hAB : |A - B| ≤ a := by
      have h := abs_sum_clamp_sub_le c a hc' n (s := n * (t : ℝ)) (s' := n' * (t : ℝ))
        (by positivity) hs2 (by positivity) (hs1.trans hn'nR)
      have h' : |(n : ℝ) * t - n' * t| ≤ 1 := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hn'nR), abs_of_nonneg ht0]
        nlinarith
      calc |A - B| ≤ a * |(n : ℝ) * t - n' * t| := h
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left h' ha0
        _ = a := mul_one a
    have hBb : |B| ≤ a * n' := by
      have h := abs_sum_clamp_sub_le c a hc' n (s := n' * (t : ℝ)) (s' := 0)
        (by positivity) (hs1.trans hn'nR) le_rfl (Nat.cast_nonneg n)
      have h0 : ∑ i ∈ Finset.range n, c i * clamp01 (0 - i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [clamp01_of_nonpos (by simp), mul_zero]
      rw [h0, sub_zero, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n' * t)] at h
      calc |B| ≤ a * (n' * t) := h
        _ ≤ a * n' := mul_le_mul_of_nonneg_left hs1 ha0
    have hp : 0 < Real.sqrt n' := Real.sqrt_pos.mpr (by linarith)
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hp2 : Real.sqrt n' ^ 2 = n' := Real.sq_sqrt (by positivity)
    have hq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    have hpq : Real.sqrt n' ≤ Real.sqrt n := Real.sqrt_le_sqrt hn'nR
    set p := Real.sqrt n'
    set q := Real.sqrt n
    have key : p * (q - p) ≤ 1 := by nlinarith [sq_nonneg (p - q)]
    have e : A / q - B / p = (A - B) / q + B * (p - q) / (p * q) := by
      field_simp
      ring
    rw [e]
    have hpq' : 0 < p * q := mul_pos hp hq
    have t1 : |(A - B) / q| ≤ a / q := by
      rw [abs_div, abs_of_pos hq]
      exact div_le_div_of_nonneg_right hAB hq.le
    have t2 : |B * (p - q) / (p * q)| ≤ a / q := by
      rw [abs_div, abs_mul, abs_of_nonpos (by linarith : p - q ≤ 0), abs_of_pos hpq',
        div_le_div_iff₀ hpq' hq]
      have : |B| * -(p - q) ≤ a * p ^ 2 * (q - p) := by
        rw [hp2]
        exact mul_le_mul hBb (by linarith) (by linarith) (by positivity)
      calc |B| * -(p - q) * q ≤ a * p ^ 2 * (q - p) * q := mul_le_mul_of_nonneg_right this hq.le
        _ = (a * p * q) * (p * (q - p)) := by ring
        _ ≤ (a * p * q) * 1 := mul_le_mul_of_nonneg_left key (by positivity)
        _ = a * (p * q) := by ring
    calc _ ≤ |(A - B) / q| + |B * (p - q) / (p * q)| := abs_add_le _ _
      _ ≤ a / q + a / q := add_le_add t1 t2
      _ = 2 * a / q := by ring
  refine ⟨hpt, ?_⟩
  simp only [Standing.P, law_val]
  have hint : Integrable (fun x => dist (S.W n x) (S.W n' x)) S.μ :=
    Integrable.of_bound ((S.continuous_W n).dist (S.continuous_W n')).aestronglyMeasurable
      (2 * a / Real.sqrt n) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
        exact hpt x)
  calc dBL (S.μ.map (S.W n)) (S.μ.map (S.W n')) ≤ ∫ x, dist (S.W n x) (S.W n' x) ∂S.μ :=
        Lemma_2_2_c S.μ _ _ (S.measurable_W n).aemeasurable (S.measurable_W n').aemeasurable hint
    _ ≤ ∫ _, 2 * a / Real.sqrt n ∂S.μ := integral_mono hint (integrable_const _) hpt
    _ = 2 * a / Real.sqrt n := by simp

end RenormalisationCLT
