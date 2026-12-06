import RenormalisationCLT.Basic

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

noncomputable section

namespace RenormalisationCLT.CitedProofs

/-- Arzelà–Ascoli in the form used below: a closed, uniformly bounded set of paths with a
uniform modulus of continuity is compact. -/
theorem isCompact_of_modulus (K : Set PathSpace) (hK : IsClosed K) (R : ℝ)
    (hR : ∀ w ∈ K, ∀ x, |w x| ≤ R) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hmod : ∀ w ∈ K, ∀ m : ℕ, ∀ x y : I, dist x y ≤ (1 / 2 : ℝ) ^ m → |w x - w y| ≤ η m) :
    IsCompact K := by
  set e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  have hA : IsCompact (e '' K) := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Icc (-R) R) isCompact_Icc (e '' K)
      (e.toHomeomorph.isClosedMap K hK) ?_ ?_
    · rintro f x ⟨w, hw, rfl⟩
      exact abs_le.mp (hR w hw x)
    · refine UniformEquicontinuous.equicontinuous ?_
      rw [Metric.uniformEquicontinuous_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := (hη.eventually (gt_mem_nhds hε)).exists
      refine ⟨(1 / 2 : ℝ) ^ m, by positivity, fun x y hxy i => ?_⟩
      obtain ⟨_, w, hw, rfl⟩ := i
      rw [Real.dist_eq]
      exact (hmod w hw m x y hxy.le).trans_lt hm
  have := hA.image e.symm.continuous
  rwa [Set.image_image, show (fun w => e.symm (e w)) = id from funext e.symm_apply_apply,
    Set.image_id] at this

/-! ### Dyadic chaining -/

/-- The dyadic increment `w((i+1) 2^{-k}) - w(i 2^{-k})`. -/
def incr (k i : ℕ) (w : PathSpace) : ℝ := ev w ((i + 1 : ℝ) / 2 ^ k) - ev w ((i : ℝ) / 2 ^ k)

/-- All dyadic increments of level `k` are bounded by `A (9/10)^k`. -/
def Good (A : ℝ) (w : PathSpace) : Prop :=
  ∀ k i : ℕ, i < 2 ^ k → |incr k i w| ≤ A * (9 / 10 : ℝ) ^ k

/-- The dyadic point `⌊2^k t⌋ 2^{-k}`. -/
def dyad (k : ℕ) (t : ℝ) : ℝ := (⌊2 ^ k * t⌋₊ : ℝ) / 2 ^ k

theorem ev_coe (w : PathSpace) (x : I) : ev w x = w x := by
  simp [ev, Set.projIcc_val]

theorem Good.nonneg {A : ℝ} {w : PathSpace} (hw : Good A w) : 0 ≤ A := by
  have := hw 0 0 (by norm_num)
  simpa using (abs_nonneg _).trans this

theorem dyadic_step_of_bounds {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {w : PathSpace}
    (hw : ∀ k i : ℕ, i < 2 ^ k → |incr k i w| ≤ a k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    |ev w (dyad (k + 1) t) - ev w (dyad k t)| ≤ a (k + 1) := by
  set x : ℝ := 2 ^ k * t with hx
  have hx0 : 0 ≤ x := by positivity
  have h2x : (2 : ℝ) ^ (k + 1) * t = 2 * x := by rw [hx, pow_succ]; ring
  set j := ⌊x⌋₊ with hj
  set j' := ⌊(2 : ℝ) ^ (k + 1) * t⌋₊ with hj'
  have hjx : (j : ℝ) ≤ x := Nat.floor_le hx0
  have hxj : x < j + 1 := Nat.lt_floor_add_one x
  have h1 : 2 * j ≤ j' := by
    rw [hj', Nat.le_floor_iff (by positivity), h2x]; push_cast; linarith
  have h2 : j' < 2 * j + 2 := by
    rw [hj', Nat.floor_lt (by positivity), h2x]; push_cast; linarith
  have hdk : dyad k t = (2 * j : ℝ) / 2 ^ (k + 1) := by
    rw [dyad, ← hx, ← hj, pow_succ]; field_simp
  have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  rcases (show j' = 2 * j ∨ j' = 2 * j + 1 by omega) with h | h
  · have : dyad (k + 1) t = dyad k t := by
      rw [hdk, dyad, ← hj', h]; push_cast; ring
    rw [this, sub_self, abs_zero]
    exact ha _
  · have hlt : 2 * j < 2 ^ (k + 1) := by
      have : (j' : ℝ) ≤ 2 ^ (k + 1) := by
        calc (j' : ℝ) ≤ 2 ^ (k + 1) * t := Nat.floor_le (by positivity)
          _ ≤ 2 ^ (k + 1) * 1 := by gcongr
          _ = 2 ^ (k + 1) := mul_one _
      have : j' ≤ 2 ^ (k + 1) := by exact_mod_cast this
      omega
    have := hw (k + 1) (2 * j) hlt
    rw [incr] at this
    convert this using 4
    · rw [dyad, ← hj', h]; push_cast; ring
    · rw [hdk]; push_cast; ring

theorem good_step {A : ℝ} {w : PathSpace} (hw : Good A w) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (k : ℕ) : |ev w (dyad (k + 1) t) - ev w (dyad k t)| ≤ A * (9 / 10 : ℝ) ^ (k + 1) :=
  dyadic_step_of_bounds (a := fun j => A * (9 / 10 : ℝ) ^ j)
    (fun j => mul_nonneg hw.nonneg (by positivity)) hw ht0 ht1 k

theorem good_telescope {A : ℝ} {w : PathSpace} (hw : Good A w) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (m n : ℕ) :
    |ev w (dyad (m + n) t) - ev w (dyad m t)| ≤
      9 * A * ((9 / 10 : ℝ) ^ m - (9 / 10 : ℝ) ^ (m + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := good_step hw ht0 ht1 (m + n)
    have hA := hw.nonneg
    have e : (9 / 10 : ℝ) ^ (m + n + 1) = (9 / 10) ^ (m + n) * (9 / 10) := pow_succ _ _
    rw [← add_assoc]
    calc |ev w (dyad (m + n + 1) t) - ev w (dyad m t)|
        ≤ |ev w (dyad (m + n + 1) t) - ev w (dyad (m + n) t)| +
          |ev w (dyad (m + n) t) - ev w (dyad m t)| := abs_sub_le _ _ _
      _ ≤ A * (9 / 10 : ℝ) ^ (m + n + 1) + 9 * A * ((9 / 10 : ℝ) ^ m - (9 / 10 : ℝ) ^ (m + n)) :=
          add_le_add hs ih
      _ = 9 * A * ((9 / 10 : ℝ) ^ m - (9 / 10 : ℝ) ^ (m + n + 1)) := by rw [e]; ring

theorem tendsto_dyad {t : ℝ} (ht0 : 0 ≤ t) : Tendsto (fun N => dyad N t) atTop (𝓝 t) := by
  have hg : Tendsto (fun N : ℕ => t - (1 / 2 : ℝ) ^ N) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · have hpos : (0 : ℝ) < 2 ^ N := by positivity
    have := Nat.sub_one_lt_floor ((2 : ℝ) ^ N * t)
    simp only [dyad, one_div, inv_pow]
    rw [le_div_iff₀ hpos]
    have : (2 : ℝ) ^ N * (2 ^ N)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith
  · have hpos : (0 : ℝ) < 2 ^ N := by positivity
    simp only [dyad]
    rw [div_le_iff₀ hpos]
    have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ N * t by positivity)
    linarith

theorem good_approx {A : ℝ} {w : PathSpace} (hw : Good A w) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (m : ℕ) : |ev w t - ev w (dyad m t)| ≤ 9 * A * (9 / 10 : ℝ) ^ m := by
  have hA := hw.nonneg
  have hlim : Tendsto (fun n : ℕ => |ev w (dyad (m + n) t) - ev w (dyad m t)|) atTop
      (𝓝 (|ev w t - ev w (dyad m t)|)) := by
    have h1 : Tendsto (fun n : ℕ => dyad (m + n) t) atTop (𝓝 t) :=
      (tendsto_dyad ht0).comp (tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)
    exact (((continuous_ev_time w).tendsto t).comp h1).sub_const _ |>.abs
  refine le_of_tendsto' hlim (fun n => (good_telescope hw ht0 ht1 m n).trans ?_)
  have : (0 : ℝ) ≤ (9 / 10) ^ (m + n) := by positivity
  nlinarith

theorem dyadic_middle_of_bounds {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {w : PathSpace}
    (hw : ∀ k i : ℕ, i < 2 ^ k → |incr k i w| ≤ a k) {s t : ℝ} (hs0 : 0 ≤ s)
    (ht1 : t ≤ 1) (hst : s ≤ t) (m : ℕ) (hd : t - s ≤ (1 / 2 : ℝ) ^ m) :
    |ev w (dyad m t) - ev w (dyad m s)| ≤ a m := by
  have ht0 : 0 ≤ t := hs0.trans hst
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hm1 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
  set js := ⌊(2 : ℝ) ^ m * s⌋₊ with hjs
  set jt := ⌊(2 : ℝ) ^ m * t⌋₊ with hjt
  have h1 : js ≤ jt := Nat.floor_le_floor (by gcongr)
  have h2 : jt < js + 2 := by
    rw [hjt, Nat.floor_lt (by positivity)]
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * s)
    have : (2 : ℝ) ^ m * (t - s) ≤ 2 ^ m * (1 / 2) ^ m := by gcongr
    push_cast; nlinarith
  rcases (show jt = js ∨ jt = js + 1 by omega) with h | h
  · rw [dyad, dyad, ← hjs, ← hjt, h, sub_self, abs_zero]
    exact ha _
  · have hlt : js < 2 ^ m := by
      have : (jt : ℝ) ≤ 2 ^ m := by
        calc (jt : ℝ) ≤ 2 ^ m * t := Nat.floor_le (by positivity)
          _ ≤ 2 ^ m * 1 := by gcongr
          _ = 2 ^ m := mul_one _
      have : jt ≤ 2 ^ m := by exact_mod_cast this
      omega
    have := hw m js hlt
    rw [incr] at this
    convert this using 4
    · rw [dyad, ← hjt, h]; push_cast; ring
    · rw [dyad, ← hjs]

theorem good_middle {A : ℝ} {w : PathSpace} (hw : Good A w) {s t : ℝ} (hs0 : 0 ≤ s)
    (ht1 : t ≤ 1) (hst : s ≤ t) (m : ℕ) (hd : t - s ≤ (1 / 2 : ℝ) ^ m) :
    |ev w (dyad m t) - ev w (dyad m s)| ≤ A * (9 / 10 : ℝ) ^ m :=
  dyadic_middle_of_bounds (a := fun j => A * (9 / 10 : ℝ) ^ j)
    (fun j => mul_nonneg hw.nonneg (by positivity)) hw hs0 ht1 hst m hd

theorem good_modulus {A : ℝ} {w : PathSpace} (hw : Good A w) {s t : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) (hd : |s - t| ≤ (1 / 2 : ℝ) ^ m) :
    |ev w s - ev w t| ≤ 19 * A * (9 / 10 : ℝ) ^ m := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this ht0 ht1 hs0 hs1 (by rwa [abs_sub_comm]) (le_of_not_ge hst)
  have h1 := good_approx hw hs0 hs1 m
  have h2 := good_approx hw ht0 ht1 m
  have h3 := good_middle hw hs0 ht1 hst m (by rw [abs_sub_comm] at hd; exact (le_abs_self _).trans hd)
  have e : ev w s - ev w t = (ev w s - ev w (dyad m s)) - (ev w (dyad m t) - ev w (dyad m s)) -
      (ev w t - ev w (dyad m t)) := by ring
  have h4 := abs_sub ((ev w s - ev w (dyad m s)) - (ev w (dyad m t) - ev w (dyad m s)))
    (ev w t - ev w (dyad m t))
  have h5 := abs_sub (ev w s - ev w (dyad m s)) (ev w (dyad m t) - ev w (dyad m s))
  rw [e]
  linarith

/-! ### The compact sets -/

/-- The candidate compact set: paths starting at `0` whose dyadic increments are controlled. -/
def KSet (A : ℝ) : Set PathSpace := {w | w 0 = 0 ∧ Good A w}

theorem continuous_ev_apply (s : ℝ) : Continuous fun w : PathSpace => ev w s :=
  continuous_eval_const _

theorem isClosed_KSet (A : ℝ) : IsClosed (KSet A) := by
  have : KSet A = {w : PathSpace | w 0 = 0} ∩
      ⋂ k : ℕ, ⋂ i : ℕ, ⋂ (_ : i < 2 ^ k), {w | |incr k i w| ≤ A * (9 / 10 : ℝ) ^ k} := by
    ext w; simp [KSet, Good]
  rw [this]
  refine (isClosed_eq (continuous_eval_const 0) continuous_const).inter ?_
  refine isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact isClosed_le (((continuous_ev_apply _).sub (continuous_ev_apply _)).abs) continuous_const

theorem isCompact_KSet (A : ℝ) : IsCompact (KSet A) := by
  refine isCompact_of_modulus (KSet A) (isClosed_KSet A) (19 * A)
    ?_ (fun m => 19 * A * (9 / 10 : ℝ) ^ m) ?_ ?_
  · rintro w ⟨h0, hw⟩ x
    have := good_modulus hw x.2.1 x.2.2 le_rfl zero_le_one 0
      (by simp only [pow_zero, sub_zero, abs_of_nonneg x.2.1]; exact x.2.2)
    rw [ev_coe, show (0 : ℝ) = ((0 : I) : ℝ) from rfl, ev_coe, h0] at this
    simpa using this
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).const_mul (19 * A)
  · rintro w ⟨-, hw⟩ m x y hxy
    rw [Subtype.dist_eq, Real.dist_eq] at hxy
    have := good_modulus hw x.2.1 x.2.2 y.2.1 y.2.2 m hxy
    rwa [ev_coe, ev_coe] at this

/-! ### Probability estimates -/

theorem prob_incr_le (P : Measure PathSpace) (C : ℝ)
    (hinc : ∀ t₁ t₂ : I, ∀ t : ℝ, 0 < t →
      P {w | t ≤ |w t₂ - w t₁|} ≤
        ENNReal.ofReal (t ^ (-(4 : ℝ)) * |C * (t₂ : ℝ) - C * (t₁ : ℝ)| ^ (2 : ℝ)))
    {A : ℝ} (hA : 0 < A) (k i : ℕ) (hi : i < 2 ^ k) :
    P {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|} ≤
      ENNReal.ofReal (C ^ 2 / A ^ 4 * (5000 / 6561 : ℝ) ^ k / 2 ^ k) := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hik : (i + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast hi
  have m1 : (i : ℝ) / 2 ^ k ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hpos).mpr (by linarith)⟩
  have m2 : ((i : ℝ) + 1) / 2 ^ k ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hpos).mpr hik⟩
  set t₁ : I := ⟨(i : ℝ) / 2 ^ k, m1⟩
  set t₂ : I := ⟨((i : ℝ) + 1) / 2 ^ k, m2⟩
  have hsub : {w : PathSpace | A * (9 / 10 : ℝ) ^ k < |incr k i w|} ⊆
      {w | A * (9 / 10 : ℝ) ^ k ≤ |w t₂ - w t₁|} := by
    intro w hw
    have e : incr k i w = w t₂ - w t₁ := by
      show ev w (t₂ : ℝ) - ev w (t₁ : ℝ) = _
      rw [ev_coe, ev_coe]
    simp only [mem_ofPred_eq, ← e] at hw ⊢
    exact hw.le
  refine (measure_mono hsub).trans ((hinc t₁ t₂ _ (by positivity)).trans (le_of_eq ?_))
  congr 1
  have h4 : (A * (9 / 10 : ℝ) ^ k) ^ (4 : ℝ) = (A * (9 / 10 : ℝ) ^ k) ^ 4 := by
    exact_mod_cast Real.rpow_natCast (A * (9 / 10 : ℝ) ^ k) 4
  rw [Real.rpow_neg (by positivity), h4, Real.rpow_two, sq_abs]
  have hq : (5000 / 6561 : ℝ) ^ k = 1 / (((9 / 10 : ℝ) ^ k) ^ 4 * 2 ^ k) := by
    rw [eq_div_iff (by positivity), ← pow_mul, mul_comm k 4, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  rw [hq]
  simp only [t₁, t₂]
  field_simp
  ring

theorem prob_level_le (P : Measure PathSpace) (C : ℝ)
    (hinc : ∀ t₁ t₂ : I, ∀ t : ℝ, 0 < t →
      P {w | t ≤ |w t₂ - w t₁|} ≤
        ENNReal.ofReal (t ^ (-(4 : ℝ)) * |C * (t₂ : ℝ) - C * (t₁ : ℝ)| ^ (2 : ℝ)))
    {A : ℝ} (hA : 0 < A) (k : ℕ) :
    P (⋃ i ∈ Finset.range (2 ^ k), {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|}) ≤
      ENNReal.ofReal (C ^ 2 / A ^ 4 * (5000 / 6561 : ℝ) ^ k) := by
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i hi =>
    prob_incr_le P C hinc hA k i (Finset.mem_range.mp hi)).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  field_simp

theorem prob_compl_le (P : Measure PathSpace) (C : ℝ) (h0 : ∀ᵐ w ∂P, w 0 = 0)
    (hinc : ∀ t₁ t₂ : I, ∀ t : ℝ, 0 < t →
      P {w | t ≤ |w t₂ - w t₁|} ≤
        ENNReal.ofReal (t ^ (-(4 : ℝ)) * |C * (t₂ : ℝ) - C * (t₁ : ℝ)| ^ (2 : ℝ)))
    {A : ℝ} (hA : 0 < A) :
    P (KSet A)ᶜ ≤ ENNReal.ofReal (C ^ 2 / A ^ 4 * (6561 / 1561)) := by
  have hsub : (KSet A)ᶜ ⊆ {w | ¬ w 0 = 0} ∪
      ⋃ k : ℕ, ⋃ i ∈ Finset.range (2 ^ k), {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|} := by
    intro w hw
    by_cases h : w 0 = 0
    · right
      simp only [KSet, Good, mem_compl_iff, mem_ofPred_eq, h, true_and, not_forall,
        not_le] at hw
      obtain ⟨k, i, hi, hlt⟩ := hw
      simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq]
      exact ⟨k, i, hi, hlt⟩
    · left; exact h
  have h0' : P {w | ¬ w 0 = 0} = 0 := ae_iff.mp h0
  have hsum : Summable fun k : ℕ => C ^ 2 / A ^ 4 * (5000 / 6561 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc P (KSet A)ᶜ
      ≤ P ({w | ¬ w 0 = 0} ∪
          ⋃ k : ℕ, ⋃ i ∈ Finset.range (2 ^ k), {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|}) :=
        measure_mono hsub
    _ ≤ P {w | ¬ w 0 = 0} +
          P (⋃ k : ℕ, ⋃ i ∈ Finset.range (2 ^ k), {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|}) :=
        measure_union_le _ _
    _ = P (⋃ k : ℕ, ⋃ i ∈ Finset.range (2 ^ k), {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|}) := by
        rw [h0', zero_add]
    _ ≤ ∑' k : ℕ, P (⋃ i ∈ Finset.range (2 ^ k), {w | A * (9 / 10 : ℝ) ^ k < |incr k i w|}) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C ^ 2 / A ^ 4 * (5000 / 6561 : ℝ) ^ k) :=
        tsum_le_tsum fun k => prob_level_le P C hinc hA k
    _ = ENNReal.ofReal (∑' k : ℕ, C ^ 2 / A ^ 4 * (5000 / 6561 : ℝ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
    _ = ENNReal.ofReal (C ^ 2 / A ^ 4 * (6561 / 1561)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

/-! ### Billingsley's criterion -/

/-- Billingsley, *Convergence of Probability Measures* (1968), Theorem 12.3, in the special case
`κ = 4`, `θ = 2`, `F(t) = C t`, `X_n(0) = 0`. -/
theorem Theorem_6_4_special (P : ℕ → Measure PathSpace) [∀ n, IsProbabilityMeasure (P n)] (C : ℝ)
    (h0 : ∀ n, ∀ᵐ w ∂(P n), w 0 = 0)
    (hinc : ∀ n, ∀ t₁ t₂ : I, ∀ t : ℝ, 0 < t →
      P n {w | t ≤ |w t₂ - w t₁|} ≤
        ENNReal.ofReal (t ^ (-(4 : ℝ)) * |C * (t₂ : ℝ) - C * (t₁ : ℝ)| ^ (2 : ℝ))) :
    IsTightMeasureSet (range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδpos
  set c : ℝ := C ^ 2 * (6561 / 1561) with hc
  have hc0 : 0 ≤ c := by positivity
  set A : ℝ := 1 + c / δ with hAdef
  have hA1 : 1 ≤ A := by
    have : 0 ≤ c / δ := by positivity
    linarith
  have hA : 0 < A := by linarith
  have key : C ^ 2 / A ^ 4 * (6561 / 1561) ≤ δ := by
    have h4 : A ≤ A ^ 4 := le_self_pow₀ hA1 (by norm_num)
    have hcA : c ≤ δ * A := by
      rw [hAdef, mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
      linarith
    rw [div_mul_eq_mul_div, ← hc, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨KSet A, isCompact_KSet A, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (prob_compl_le (P n) C (h0 n) (hinc n) hA).trans
    ((ENNReal.ofReal_le_ofReal key).trans hδε.le)

end RenormalisationCLT.CitedProofs
