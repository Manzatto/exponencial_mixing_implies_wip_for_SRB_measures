import RenormalisationCLT.Basic

/-!
# Identification of Brownian laws from their dyadic increments

`isBrownianLaw_of_dyadicIncrements_proof`: a law `P` on paths with `w 0 = 0` a.s., whose dyadic
increments at every level `r` are i.i.d. `𝒩(0, σ²/2^r)`, is the law of `σ B`.

The proof does not use the existence of Brownian motion.  On dyadic grids, the finite-dimensional
laws are determined by the increments, and agree with Mathlib's `BrownianReal.projectiveFamily`.
For a general finite set of times `J`, we approximate each time `t` by `⌊2^k t⌋ / 2^k` and compare
characteristic functions (`charFunDual`): on the `P` side we use the continuity of paths
(dominated convergence), on the Gaussian side the bound `E|B_s - B_t| = C √|s - t|`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.CitedProofs

/-! ### Evaluation of paths -/

theorem bm_continuous_ev_const (t : ℝ) : Continuous (fun w : PathSpace => ev w t) :=
  continuous_eval_const _

theorem bm_ev_zero (w : PathSpace) : ev w 0 = w 0 := by
  rw [ev, Set.projIcc_of_le_left _ le_rfl]; rfl

theorem bm_continuous_evalFinset (J : Finset ℝ≥0) : Continuous (evalFinset J) :=
  continuous_pi fun _ => bm_continuous_ev_const _

theorem bm_measurable_evalFinset (J : Finset ℝ≥0) : Measurable (evalFinset J) :=
  (bm_continuous_evalFinset J).measurable

theorem bm_continuous_dyadicIncrements (r : ℕ) : Continuous (dyadicIncrements r) :=
  continuous_pi fun _ => (bm_continuous_ev_const _).sub (bm_continuous_ev_const _)

theorem bm_measurable_dyadicIncrements (r : ℕ) : Measurable (dyadicIncrements r) :=
  (bm_continuous_dyadicIncrements r).measurable

/-! ### Dyadic grids -/

/-- The dyadic grid `{k 2^{-r} ; 0 ≤ k ≤ 2^r}` as a finite set of times. -/
def bm_D (r : ℕ) : Finset ℝ≥0 :=
  (Finset.range (2 ^ r + 1)).image (fun k : ℕ => (k : ℝ≥0) / 2 ^ r)

theorem bm_mem_D (r : ℕ) {k : ℕ} (hk : k ≤ 2 ^ r) : (k : ℝ≥0) / 2 ^ r ∈ bm_D r :=
  Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

theorem bm_D_le_one (r : ℕ) : ∀ t ∈ bm_D r, t ≤ 1 := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
  have hk' : (k : ℝ≥0) ≤ 2 ^ r := by
    have := Finset.mem_range.mp hk; exact_mod_cast Nat.lt_succ_iff.mp this
  exact div_le_one_of_le₀ hk' (by positivity)

/-- The grid point `k 2^{-r}`. -/
def bm_gpt (r : ℕ) (k : ℕ) (hk : k ≤ 2 ^ r) : bm_D r :=
  ⟨(k : ℝ≥0) / 2 ^ r, bm_mem_D r hk⟩

/-- The increments on the grid, as a function of the grid values. -/
def bm_incSel (r : ℕ) (x : bm_D r → ℝ) : Fin (2 ^ r) → ℝ :=
  fun i => x (bm_gpt r (i + 1) i.2) - x (bm_gpt r i i.2.le)

theorem bm_measurable_incSel (r : ℕ) : Measurable (bm_incSel r) := by
  unfold bm_incSel; fun_prop

theorem bm_dyadicIncrements_eq_comp (r : ℕ) :
    dyadicIncrements r = bm_incSel r ∘ evalFinset (bm_D r) := by
  funext w i
  simp [dyadicIncrements, bm_incSel, evalFinset, bm_gpt]

/-- Reconstruction of the grid values from the increments. -/
def bm_recon (r : ℕ) (y : Fin (2 ^ r) → ℝ) : bm_D r → ℝ :=
  fun s => ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) => ((i : ℝ≥0) + 1) / 2 ^ r ≤ (s : ℝ≥0)),
    y i

theorem bm_measurable_recon (r : ℕ) : Measurable (bm_recon r) :=
  Measurable.of_eval fun _ => Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem bm_recon_smul (r : ℕ) (σ : ℝ) (y : Fin (2 ^ r) → ℝ) :
    bm_recon r (σ • y) = σ • bm_recon r y := by
  funext s
  simp [bm_recon, Finset.mul_sum]

/-- Telescoping. -/
theorem bm_telescope (r : ℕ) (f : ℕ → ℝ) {m : ℕ} (hm : m ≤ 2 ^ r) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) => ((i : ℝ≥0) + 1) / 2 ^ r ≤ (m : ℝ≥0) / 2 ^ r),
      (f (i + 1) - f i) = f m - f 0 := by
  have hc : ∀ i : ℕ, (((i : ℝ≥0) + 1) / 2 ^ r ≤ (m : ℝ≥0) / 2 ^ r ↔ i < m) := by
    intro i
    rw [div_le_div_iff_of_pos_right (by positivity)]
    constructor
    · intro h; exact_mod_cast (show ((i + 1 : ℕ) : ℝ≥0) ≤ m by push_cast; exact h)
    · intro h; exact_mod_cast (show i + 1 ≤ m by omega)
  rw [Finset.sum_filter]
  simp_rw [hc]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then f (i + 1) - f i else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (2 ^ r)).filter (fun i => i < m) = Finset.range m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.sum_range_sub]

theorem bm_recon_incSel (r : ℕ) (x : bm_D r → ℝ) (hx : x (bm_gpt r 0 (Nat.zero_le _)) = 0) :
    bm_recon r (bm_incSel r x) = x := by
  funext s
  obtain ⟨m, hm, hs⟩ := Finset.mem_image.mp s.2
  have hm' : m ≤ 2 ^ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hseq : s = bm_gpt r m hm' := Subtype.ext hs.symm
  subst hseq
  let f : ℕ → ℝ := fun j => if hj : j ≤ 2 ^ r then x (bm_gpt r j hj) else 0
  have h1 : bm_recon r (bm_incSel r x) (bm_gpt r m hm') =
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (2 ^ r) => ((i : ℝ≥0) + 1) / 2 ^ r ≤ (m : ℝ≥0) / 2 ^ r),
        (f (i + 1) - f i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bm_incSel, f]
    rw [dite_eq_left (show (i : ℕ) + 1 ≤ 2 ^ r from i.2), dite_eq_left i.2.le]
  rw [h1, bm_telescope r f hm']
  simp only [f, dite_eq_left hm', dite_eq_left (Nat.zero_le (2 ^ r)), hx, sub_zero]

/-! ### The Gaussian side on a dyadic grid -/

theorem bm_nnreal_grid_le (r : ℕ) {k m : ℕ} (h : k ≤ m) :
    (k : ℝ≥0) / 2 ^ r ≤ (m : ℝ≥0) / 2 ^ r := by
  gcongr

/-- The continuous linear version of `bm_incSel`. -/
def bm_incSelCLM (r : ℕ) : (bm_D r → ℝ) →L[ℝ] (Fin (2 ^ r) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : bm_D r => ℝ) (bm_gpt r (i + 1) i.2) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : bm_D r => ℝ) (bm_gpt r i i.2.le)

theorem bm_nndist_gpt (r : ℕ) (i : Fin (2 ^ r)) :
    nndist ((bm_gpt r (i + 1) i.2 : bm_D r) : ℝ≥0) (bm_gpt r i i.2.le : bm_D r) =
      ((1 : ℝ) / 2 ^ r).toNNReal := by
  apply NNReal.eq
  rw [coe_nndist, NNReal.dist_eq, Real.coe_toNNReal _ (by positivity)]
  simp only [bm_gpt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  push_cast
  rw [abs_of_nonneg (by rw [← sub_div]; apply div_nonneg <;> simp)]
  ring

theorem bm_map_incSel_projectiveFamily (r : ℕ) :
    (BrownianReal.projectiveFamily (bm_D r)).map (bm_incSel r) =
      Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 ((1 : ℝ) / 2 ^ r).toNNReal) := by
  set μ := BrownianReal.projectiveFamily (bm_D r)
  have hG : HasGaussianLaw (fun x : bm_D r → ℝ => fun i => bm_incSel r x i) μ := by
    have := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_of_measurable (bm_incSelCLM r)
      (bm_incSelCLM r).continuous.measurable
    have e : (⇑(bm_incSelCLM r) ∘ id) = fun x i => bm_incSel r x i := by funext x i; rfl
    rwa [e] at this
  have hmem : ∀ t : bm_D r, MemLp (fun x : bm_D r → ℝ => x t) 2 μ :=
    fun t => (IsGaussian.hasGaussianLaw_id.eval t).memLp_two
  have hind : iIndepFun (fun i (x : bm_D r → ℝ) => bm_incSel r x i) μ := by
    refine hG.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    simp only [bm_incSel]
    rw [covariance_fun_sub_fun_sub (hmem _) (hmem _) (hmem _) (hmem _)]
    simp only [μ, BrownianReal.covariance_eval_projectiveFamily, bm_gpt]
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · rw [min_eq_left (bm_nnreal_grid_le r (by omega : (i : ℕ) + 1 ≤ j + 1)),
        min_eq_left (bm_nnreal_grid_le r (by omega : (i : ℕ) + 1 ≤ j)),
        min_eq_left (bm_nnreal_grid_le r (by omega : (i : ℕ) ≤ j + 1)),
        min_eq_left (bm_nnreal_grid_le r (by omega : (i : ℕ) ≤ j))]
      ring
    · rw [min_eq_right (bm_nnreal_grid_le r (by omega : (j : ℕ) + 1 ≤ i + 1)),
        min_eq_right (bm_nnreal_grid_le r (by omega : (j : ℕ) ≤ i + 1)),
        min_eq_right (bm_nnreal_grid_le r (by omega : (j : ℕ) + 1 ≤ i)),
        min_eq_right (bm_nnreal_grid_le r (by omega : (j : ℕ) ≤ i))]
      ring
  have hmeas : ∀ i, AEMeasurable (fun x : bm_D r → ℝ => bm_incSel r x i) μ :=
    fun i => (Measurable.aemeasurable (by unfold bm_incSel; fun_prop))
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind]
  congr 1
  funext i
  have := (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily (bm_D r)
    (bm_gpt r (i + 1) i.2) (bm_gpt r i i.2.le)).map_eq
  rw [bm_nndist_gpt] at this
  exact this

theorem bm_pi_gaussian_smul (r : ℕ) (σ : ℝ) :
    (Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 ((1 : ℝ) / 2 ^ r).toNNReal)).map
        (fun y => σ • y) =
      Measure.pi (fun _ : Fin (2 ^ r) => (gaussianReal 0 (σ ^ 2 / 2 ^ r).toNNReal : Measure ℝ)) := by
  have e : (fun y : Fin (2 ^ r) → ℝ => σ • y) = fun y i => σ * y i := by
    funext y i; simp
  rw [e, Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun y : ℝ => σ * y)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring

theorem bm_ae_zero_projectiveFamily (r : ℕ) :
    ∀ᵐ x ∂(BrownianReal.projectiveFamily (bm_D r)), x (bm_gpt r 0 (Nat.zero_le _)) = 0 := by
  have hmp := BrownianReal.measurePreserving_eval_projectiveFamily (I := bm_D r)
    (bm_gpt r 0 (Nat.zero_le _))
  have h0 : ((bm_gpt r 0 (Nat.zero_le _) : bm_D r) : ℝ≥0) = 0 := by simp [bm_gpt]
  rw [h0, gaussianReal_zero_var] at hmp
  exact hmp.quasiMeasurePreserving.ae (p := fun y : ℝ => y = 0)
    (by rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl)

/-- On dyadic grids, the finite-dimensional laws of `P` are those of `σ B`. -/
theorem bm_grid_law {σ : ℝ} (P : Measure PathSpace) (h0 : ∀ᵐ w ∂P, w 0 = 0)
    (h : ∀ r : ℕ, P.map (dyadicIncrements r) =
      Measure.pi (fun _ : Fin (2 ^ r) => (gaussianReal 0 (σ ^ 2 / 2 ^ r).toNNReal : Measure ℝ)))
    (r : ℕ) :
    P.map (evalFinset (bm_D r)) =
      (BrownianReal.projectiveFamily (bm_D r)).map (fun x => σ • x) := by
  have hP : P.map (evalFinset (bm_D r)) = (P.map (dyadicIncrements r)).map (bm_recon r) := by
    rw [Measure.map_map (bm_measurable_recon r) (bm_measurable_dyadicIncrements r)]
    refine Measure.map_congr ?_
    filter_upwards [h0] with w hw
    rw [Function.comp_apply, bm_dyadicIncrements_eq_comp, Function.comp_apply, bm_recon_incSel]
    simp [evalFinset, bm_gpt, bm_ev_zero, hw]
  have hQ : BrownianReal.projectiveFamily (bm_D r) =
      ((BrownianReal.projectiveFamily (bm_D r)).map (bm_incSel r)).map (bm_recon r) := by
    rw [Measure.map_map (bm_measurable_recon r) (bm_measurable_incSel r)]
    conv_lhs => rw [← Measure.map_id (μ := BrownianReal.projectiveFamily (bm_D r))]
    refine Measure.map_congr ?_
    filter_upwards [bm_ae_zero_projectiveFamily r] with x hx
    exact (bm_recon_incSel r x hx).symm
  rw [hP, h r, hQ, bm_map_incSel_projectiveFamily,
    Measure.map_map (by fun_prop) (bm_measurable_recon r)]
  have : (fun x => σ • x) ∘ bm_recon r = bm_recon r ∘ (fun y => σ • y) := by
    funext y; simp [bm_recon_smul]
  rw [this, ← Measure.map_map (bm_measurable_recon r) (by fun_prop), bm_pi_gaussian_smul]

/-! ### Dyadic approximation of times -/

/-- The dyadic approximation `⌊2^k t⌋ / 2^k` of a time `t`. -/
def bm_g (k : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ≥0) / 2 ^ k

theorem bm_g_mem (k : ℕ) {t : ℝ≥0} (ht : t ≤ 1) : bm_g k t ∈ bm_D k := by
  refine bm_mem_D k (Nat.floor_le_of_le ?_)
  calc (2 : ℝ≥0) ^ k * t ≤ 2 ^ k * 1 := by gcongr
    _ = ((2 ^ k : ℕ) : ℝ≥0) := by simp

theorem bm_g_bounds (k : ℕ) (t : ℝ≥0) :
    (t : ℝ) - (1 / 2) ^ k ≤ bm_g k t ∧ (bm_g k t : ℝ) ≤ t := by
  have h1 : (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ≥0) ≤ 2 ^ k * t := Nat.floor_le (zero_le)
  have h2 : (2 : ℝ≥0) ^ k * t < ⌊(2 : ℝ≥0) ^ k * t⌋₊ + 1 := Nat.lt_floor_add_one _
  have h1' : (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ) ≤ 2 ^ k * (t : ℝ) := by exact_mod_cast h1
  have h2' : 2 ^ k * (t : ℝ) < ⌊(2 : ℝ≥0) ^ k * t⌋₊ + 1 := by exact_mod_cast h2
  have hg : (bm_g k t : ℝ) = (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ) / 2 ^ k := by simp [bm_g]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [hg]
  constructor
  · rw [le_div_iff₀ hpos, sub_mul, div_pow, one_pow, div_mul_cancel₀ _ hpos.ne']
    linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem bm_g_tendsto (t : ℝ≥0) : Tendsto (fun k => (bm_g k t : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have hl : Tendsto (fun k : ℕ => (t : ℝ) - (1 / 2) ^ k) atTop (𝓝 ((t : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => (bm_g_bounds k t).1) (fun k => (bm_g_bounds k t).2)

/-- Evaluation at the approximating dyadic times. -/
def bm_phi (J : Finset ℝ≥0) (hJ : ∀ t ∈ J, t ≤ 1) (k : ℕ) (x : bm_D k → ℝ) : J → ℝ :=
  fun t => x ⟨bm_g k t, bm_g_mem k (hJ t t.2)⟩

theorem bm_continuous_phi (J : Finset ℝ≥0) (hJ : ∀ t ∈ J, t ≤ 1) (k : ℕ) :
    Continuous (bm_phi J hJ k) :=
  continuous_pi fun _ => continuous_apply _

/-! ### Characteristic functions -/

theorem bm_norm_exp_sub_le (u v : ℝ) :
    ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ≤ |u - v| := by
  have e : Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I) =
      Complex.exp (v * Complex.I) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

theorem bm_continuous_expL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) : Continuous (fun y : E => Complex.exp (L y * Complex.I)) := by
  have := L.continuous
  fun_prop

/-- The `P` side: continuity of paths and dominated convergence. -/
theorem bm_P_tendsto (P : Measure PathSpace) [IsProbabilityMeasure P] (J : Finset ℝ≥0)
    (hJ : ∀ t ∈ J, t ≤ 1) (L : StrongDual ℝ (J → ℝ)) :
    Tendsto (fun k => ∫ w, Complex.exp (L (bm_phi J hJ k (evalFinset (bm_D k) w)) * Complex.I) ∂P)
      atTop (𝓝 (∫ w, Complex.exp (L (evalFinset J w) * Complex.I) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
    (integrable_const _) (fun k => ?_) ?_
  · exact ((bm_continuous_expL L).comp
      ((bm_continuous_phi J hJ k).comp (bm_continuous_evalFinset _))).aestronglyMeasurable
  · exact Eventually.of_forall fun w => (Complex.norm_exp_ofReal_mul_I _).le
  · refine Eventually.of_forall fun w => ?_
    refine ((bm_continuous_expL L).tendsto _).comp ?_
    refine tendsto_pi_nhds.mpr fun t => ?_
    exact ((continuous_ev_time w).tendsto _).comp (bm_g_tendsto t)

theorem bm_integral_abs_gaussianReal (v : ℝ≥0) :
    ∫ y, |y| ∂(gaussianReal 0 v) = Real.sqrt v * ∫ y, |y| ∂(gaussianReal 0 1) := by
  have e : gaussianReal 0 v = (gaussianReal 0 1).map (fun y => Real.sqrt v * y) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq; simp
  rw [e, integral_map (by fun_prop : Measurable fun y : ℝ => Real.sqrt v * y).aemeasurable
    continuous_abs.aestronglyMeasurable]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact integral_const_mul _ _

theorem bm_integral_abs_sub (K : Finset ℝ≥0) (s t : K) :
    ∫ x, |x s - x t| ∂(BrownianReal.projectiveFamily K) =
      Real.sqrt (nndist (s : ℝ≥0) t) * ∫ y, |y| ∂(gaussianReal 0 1) := by
  have hmp := BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily K s t
  rw [← bm_integral_abs_gaussianReal, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable continuous_abs.aestronglyMeasurable]

theorem bm_integrable_abs_sub (K : Finset ℝ≥0) (s t : K) :
    Integrable (fun x : K → ℝ => |x s - x t|) (BrownianReal.projectiveFamily K) :=
  ((IsGaussian.hasGaussianLaw_id.eval s).integrable.sub
    (IsGaussian.hasGaussianLaw_id.eval t).integrable).abs

/-- The Gaussian side: `E|B_s - B_t| = C √|s - t|`. -/
theorem bm_gauss_tendsto (J : Finset ℝ≥0) (hJ : ∀ t ∈ J, t ≤ 1) (L : StrongDual ℝ (J → ℝ)) :
    Tendsto (fun k => ∫ x, Complex.exp (L (bm_phi J hJ k x) * Complex.I)
        ∂(BrownianReal.projectiveFamily (bm_D k)))
      atTop (𝓝 (∫ x, Complex.exp (L x * Complex.I) ∂(BrownianReal.projectiveFamily J))) := by
  classical
  set C := ∫ y, |y| ∂(gaussianReal 0 1)
  have hbound : ∀ k, ‖(∫ x, Complex.exp (L (bm_phi J hJ k x) * Complex.I)
        ∂(BrownianReal.projectiveFamily (bm_D k))) -
      ∫ x, Complex.exp (L x * Complex.I) ∂(BrownianReal.projectiveFamily J)‖ ≤
      ‖L‖ * ∑ t : J, Real.sqrt |(bm_g k t : ℝ) - t| * C := by
    intro k
    have hD : bm_D k ⊆ J ∪ bm_D k := Finset.subset_union_right
    have hJK : J ⊆ J ∪ bm_D k := Finset.subset_union_left
    set μ := BrownianReal.projectiveFamily (J ∪ bm_D k)
    have hmD := BrownianReal.measurePreserving_restrict_projectiveFamily hD
    have hmJ := BrownianReal.measurePreserving_restrict_projectiveFamily hJK
    have hc0 : Continuous (fun z : bm_D k → ℝ => Complex.exp (L (bm_phi J hJ k z) * Complex.I)) :=
      (bm_continuous_expL L).comp (bm_continuous_phi J hJ k)
    have hrD : Continuous (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) hD) :=
      continuous_pi fun _ => continuous_apply _
    have hrJ : Continuous (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) hJK) :=
      continuous_pi fun _ => continuous_apply _
    have hc1 : Continuous (fun x : ↥(J ∪ bm_D k) → ℝ =>
        Complex.exp (L (bm_phi J hJ k (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) hD x)) * Complex.I)) :=
      hc0.comp hrD
    have hc2 : Continuous (fun x : ↥(J ∪ bm_D k) → ℝ =>
        Complex.exp (L (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) hJK x) * Complex.I)) :=
      (bm_continuous_expL L).comp hrJ
    rw [← hmD.map_eq, ← hmJ.map_eq,
      integral_map hmD.measurable.aemeasurable hc0.aestronglyMeasurable,
      integral_map hmJ.measurable.aemeasurable (bm_continuous_expL L).aestronglyMeasurable]
    have hint1 := Integrable.of_bound (μ := μ) hc1.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    have hint2 := Integrable.of_bound (μ := μ) hc2.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    rw [← integral_sub hint1 hint2]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x : ↥(J ∪ bm_D k) → ℝ,
        ‖Complex.exp (L (bm_phi J hJ k (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) hD x)) * Complex.I) -
          Complex.exp (L (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) hJK x) * Complex.I)‖ ≤
        ‖L‖ * ∑ t : J, |x ⟨bm_g k t, hD (bm_g_mem k (hJ t t.2))⟩ - x ⟨t, hJK t.2⟩| := by
      intro x
      refine (bm_norm_exp_sub_le _ _).trans ?_
      rw [← map_sub, ← Real.norm_eq_abs]
      refine (L.le_opNorm _).trans ?_
      gcongr
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
        fun t => ?_
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum
        (f := fun t : J => |x ⟨bm_g k t, hD (bm_g_mem k (hJ t t.2))⟩ - x ⟨t, hJK t.2⟩|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    have hintR : Integrable (fun x : ↥(J ∪ bm_D k) → ℝ =>
        ‖L‖ * ∑ t : J, |x ⟨bm_g k t, hD (bm_g_mem k (hJ t t.2))⟩ - x ⟨t, hJK t.2⟩|) μ :=
      (MeasureTheory.integrable_finsetSum _ fun t _ => bm_integrable_abs_sub _ _ _).const_mul _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hintR
      (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ (fun t _ => bm_integrable_abs_sub _ _ _)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [bm_integral_abs_sub, coe_nndist, NNReal.dist_eq]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound ?_)
  have : Tendsto (fun k => ‖L‖ * ∑ t : J, Real.sqrt |(bm_g k t : ℝ) - t| * C) atTop
      (𝓝 (‖L‖ * ∑ t : J, Real.sqrt |((t : ℝ≥0) : ℝ) - t| * C)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ =>
      (((Real.continuous_sqrt.comp continuous_abs).tendsto _).comp
        ((bm_g_tendsto t).sub_const _)).mul_const C)
  simpa using this

/-! ### The main theorem -/

/-- A law `P` on paths with `w 0 = 0` a.s., whose dyadic increments at every level `r` are
independent with law `𝒩(0, σ²/2^r)`, is the law of `σ B`.  No existence result for Brownian
motion is used. -/
theorem isBrownianLaw_of_dyadicIncrements_proof {σ : ℝ} (_hσ : 0 ≤ σ) (P : Measure PathSpace)
    [IsProbabilityMeasure P] (h0 : ∀ᵐ w ∂P, w 0 = 0)
    (h : ∀ r : ℕ, P.map (dyadicIncrements r) =
      Measure.pi (fun _ : Fin (2 ^ r) => (gaussianReal 0 (σ ^ 2 / 2 ^ r).toNNReal : Measure ℝ))) :
    IsBrownianLaw σ P := by
  intro J hJ
  have hmJ := bm_measurable_evalFinset J
  apply Measure.ext_of_charFunDual
  funext L
  set L' : StrongDual ℝ (J → ℝ) := L.comp (σ • ContinuousLinearMap.id ℝ (J → ℝ)) with hL'
  have hL : charFunDual (P.map (evalFinset J)) L =
      ∫ w, Complex.exp (L (evalFinset J w) * Complex.I) ∂P := by
    rw [charFunDual_apply, integral_map hmJ.aemeasurable
      (bm_continuous_expL L).aestronglyMeasurable]
  have hR : charFunDual ((BrownianReal.projectiveFamily J).map (fun x => σ • x)) L =
      ∫ x, Complex.exp (L' x * Complex.I) ∂(BrownianReal.projectiveFamily J) := by
    rw [charFunDual_apply, integral_map (by fun_prop) (bm_continuous_expL L).aestronglyMeasurable]
    rfl
  have hk : ∀ k, ∫ w, Complex.exp (L (bm_phi J hJ k (evalFinset (bm_D k) w)) * Complex.I) ∂P =
      ∫ x, Complex.exp (L' (bm_phi J hJ k x) * Complex.I)
        ∂(BrownianReal.projectiveFamily (bm_D k)) := by
    intro k
    have hc : Continuous (fun z : bm_D k → ℝ => Complex.exp (L (bm_phi J hJ k z) * Complex.I)) :=
      (bm_continuous_expL L).comp (bm_continuous_phi J hJ k)
    rw [← integral_map (bm_measurable_evalFinset (bm_D k)).aemeasurable hc.aestronglyMeasurable,
      bm_grid_law P h0 h k, integral_map (by fun_prop) hc.aestronglyMeasurable]
    rfl
  rw [hL, hR]
  refine tendsto_nhds_unique (bm_P_tendsto P J hJ L) ?_
  simp_rw [hk]
  exact bm_gauss_tendsto J hJ L'

end RenormalisationCLT.CitedProofs
