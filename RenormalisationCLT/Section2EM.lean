import RenormalisationCLT.Cited

/-!
# Section 2.4: elementary consequences of exponential mixing

Lemma 2.4, Lemma 2.6 (Green–Kubo variance) and Proposition 2.8 (degenerate observables).
Lemma 2.5 (independence of (EM) from `α`) is only needed in the paper to reduce to `α < 1`;
here `0 < α ≤ 1` is part of the standing hypotheses, see `EMSystem`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### Auxiliary lemmas -/

theorem holderNormLE_mono {X : Type*} [PseudoMetricSpace X] {α : ℝ} {u : X → ℝ} {A B : ℝ}
    (hu : HolderNormLE α u A) (hAB : A ≤ B) : HolderNormLE α u B := by
  obtain ⟨a, h, ha, hh, hah, hb, hH⟩ := hu
  exact ⟨a, h, ha, hh, hah.trans hAB, hb, hH⟩

/-- Bounded Lipschitz functions are Hölder for every exponent in `(0,1]`. -/
theorem holderNormLE_of_bounded_lipschitz {X : Type*} [PseudoMetricSpace X]
    {α A K : ℝ} {u : X → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hbound : ∀ x, |u x| ≤ A) (hlip : ∀ x y, |u x - u y| ≤ K * dist x y) :
    HolderNormLE α u (A + max K (2 * A)) := by
  refine ⟨A, max K (2 * A), hA, hK.trans (le_max_left ..), le_rfl, hbound, ?_⟩
  intro x y
  rcases le_or_gt (dist x y) 1 with h | h
  · calc
      |u x - u y| ≤ K * dist x y := hlip x y
      _ ≤ max K (2 * A) * dist x y ^ α :=
        mul_le_mul (le_max_left ..) (Real.self_le_rpow_of_le_one dist_nonneg h hα1)
          dist_nonneg (hK.trans (le_max_left ..))
  · calc
      |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
      _ ≤ 2 * A := by linarith [hbound x, hbound y]
      _ ≤ max K (2 * A) * dist x y ^ α := by
        simpa only [mul_one] using mul_le_mul (le_max_right K (2 * A))
          (Real.one_le_rpow h.le hα.le) zero_le_one (hK.trans (le_max_left ..))

/-- The exponential-mixing estimate for Lipschitz observables, with the original decay rate. -/
theorem EMBound.lipschitz {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {α C₀ c : ℝ} {T : M → M} {μ : Measure M} (hEM : EMBound α T μ C₀ c)
    (hα : 0 < α) (hα1 : α ≤ 1) {g h : M → ℝ} {A B : ℝ} {K L : ℝ≥0}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ x, |g x| ≤ A) (hh : ∀ x, |h x| ≤ B)
    (hgLip : LipschitzWith K g) (hhLip : LipschitzWith L h) {n : ℕ} (hn : 1 ≤ n) :
    |∫ x, g x * h (T^[n] x) ∂μ - (∫ x, g x ∂μ) * (∫ x, h x ∂μ)| ≤
      C₀ * Real.exp (-c * n) * (A + max (K : ℝ) (2 * A)) * (B + max (L : ℝ) (2 * B)) := by
  refine hEM g h _ _ (holderNormLE_of_bounded_lipschitz hα hα1 hA K.coe_nonneg hg ?_)
    (holderNormLE_of_bounded_lipschitz hα hα1 hB L.coe_nonneg hh ?_) n hn
  · intro x y
    simpa only [Real.dist_eq] using hgLip.dist_le_mul x y
  · intro x y
    simpa only [Real.dist_eq] using hhLip.dist_le_mul x y

private theorem exists_lipschitz_approx_indicator (μ : Measure M) [IsFiniteMeasure μ]
    {s : Set M} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : M → ℝ) (K : ℝ≥0), LipschitzWith K g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∫ x, |g x - s.indicator (1 : M → ℝ) x| ∂μ) < ε := by
  have hhalf : ENNReal.ofReal (ε / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  obtain ⟨F, hFs, hF, hsmallF⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s) hhalf
  obtain ⟨G, hGs, hG, hsmallG⟩ :=
    hs.compl.exists_isCompact_sdiff_lt (measure_ne_top μ sᶜ) hhalf
  have hd : Disjoint F G := disjoint_compl_right.mono hFs hGs
  obtain ⟨δ, hδ, hthick⟩ := hd.exists_thickenings hF hG.isClosed
  let g : M → ℝ := fun x => thickenedIndicator hδ F x
  have hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => ⟨NNReal.coe_nonneg _,
    by exact_mod_cast thickenedIndicator_le_one hδ F x⟩
  refine ⟨g, δ.toNNReal⁻¹, LipschitzWith.of_dist_le_mul (fun x y => ?_), hg, ?_⟩
  · exact (lipschitzWith_thickenedIndicator hδ F).dist_le_mul x y
  let bad := s \ F ∪ sᶜ \ G
  have hbad : MeasurableSet bad := (hs.diff hF.isClosed.measurableSet).union
    (hs.compl.diff hG.isClosed.measurableSet)
  have hpt x : |g x - s.indicator (1 : M → ℝ) x| ≤ bad.indicator (1 : M → ℝ) x := by
    by_cases hx : x ∈ s
    · by_cases hxf : x ∈ F
      · have hgx : g x = 1 := by
          change ((thickenedIndicator hδ F x : ℝ≥0) : ℝ) = 1
          exact_mod_cast thickenedIndicator_one hδ F hxf
        simp [hgx, hx, bad, hxf]
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ bad from Or.inl ⟨hx, hxf⟩)]
        change |g x - 1| ≤ 1
        exact abs_le.mpr ⟨by linarith [(hg x).1], by linarith [(hg x).2]⟩
    · by_cases hxg : x ∈ G
      · have hxt : x ∉ Metric.thickening δ F := fun h =>
          (Set.disjoint_left.mp hthick) h (Metric.self_subset_thickening hδ G hxg)
        have hgx : g x = 0 := by
          change ((thickenedIndicator hδ F x : ℝ≥0) : ℝ) = 0
          exact_mod_cast thickenedIndicator_zero hδ F hxt
        simp [hgx, hx, bad, hxg]
      · rw [indicator_of_notMem hx, indicator_of_mem (show x ∈ bad from Or.inr ⟨hx, hxg⟩),
          sub_zero, abs_of_nonneg (hg x).1]
        exact (hg x).2
  have herr : Integrable (fun x => |g x - s.indicator (1 : M → ℝ) x|) μ :=
    ((integrable_thickenedIndicator F hδ).sub
      ((integrable_const 1).indicator hs)).abs
  have hnorm := integral_mono herr ((integrable_const 1).indicator hbad) hpt
  have hnorm' : (∫ x, |g x - s.indicator (1 : M → ℝ) x| ∂μ) ≤ μ.real bad :=
    hnorm.trans_eq (integral_indicator_one hbad)
  have hreal (u : Set M) (hu : μ u < ENNReal.ofReal (ε / 2)) : μ.real u < ε / 2 := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ ε / 2 by positivity)] using
      ENNReal.toReal_strict_mono (ENNReal.ofReal_ne_top (r := ε / 2)) hu
  exact hnorm'.trans_lt ((measureReal_union_le _ _).trans_lt (by
    linarith [hreal _ hsmallF, hreal _ hsmallG]))

private theorem abs_mul_sub_mul_le_of_mem_unit {a b c d : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    |a * d - b * c| ≤ |a - b| + |d - c| := by
  calc
    |a * d - b * c| = |(a - b) * d + b * (d - c)| := by ring_nf
    _ ≤ |a - b| + |d - c| := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg hb]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd1)
        (mul_le_of_le_one_left (abs_nonneg _) hb1)

/-- Exponential mixing of Hölder observables implies ergodicity of the invariant probability. -/
theorem ExpMixing.ergodic {α : ℝ} {T : M → M} {μ : Measure M} [IsProbabilityMeasure μ]
    (hEM : ExpMixing α T μ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hT : MeasurePreserving T μ μ) : Ergodic T μ := by
  classical
  obtain ⟨C, c, hc, hEM⟩ := hEM
  refine Ergodic.of_preimage_eq hT fun s hs hTs => ?_
  by_contra hne
  obtain ⟨hs0, hsc0⟩ : μ s ≠ 0 ∧ μ sᶜ ≠ 0 := by
    simpa [eventuallyEmptyOrUniv_iff, ae_iff, and_comm] using! hne
  let p := μ.real s
  have hp : 0 < p := ENNReal.toReal_pos hs0 (measure_ne_top μ s)
  have hpc : 0 < 1 - p := by
    have hpos := ENNReal.toReal_pos hsc0 (measure_ne_top μ sᶜ)
    rwa [← show μ.real sᶜ = 1 - p by rw [measureReal_compl hs, probReal_univ]]
  let ε := p * (1 - p) / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g, K, hgLip, hg, herr⟩ := exists_lipschitz_approx_indicator μ hs hε
  let u := s.indicator (1 : M → ℝ)
  have hu (x : M) : 0 ≤ u x ∧ u x ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [u, hx]
  have hiu : Integrable u μ := (integrable_const 1).indicator hs
  have hig : Integrable g μ := Integrable.of_bound hgLip.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg x).1] using (hg x).2)
  have hierr : Integrable (fun x => |g x - u x|) μ := (hig.sub hiu).abs
  have hpint : (∫ x, u x ∂μ) = p := integral_indicator_one hs
  let q := ∫ x, g x ∂μ
  have hq0 : 0 ≤ q := integral_nonneg fun x => (hg x).1
  have hq1 : q ≤ 1 := by
    simpa using integral_mono hig (integrable_const (1 : ℝ)) (fun x => (hg x).2)
  have hqp : |q - p| < ε := by
    rw [← hpint, ← show (∫ x, g x - u x ∂μ) = q - (∫ x, u x ∂μ) from integral_sub hig hiu]
    exact abs_integral_le_integral_abs.trans_lt herr
  have hmeans : |q * q - p * p| ≤ 2 * |q - p| := by
    simpa only [two_mul] using abs_mul_sub_mul_le_of_mem_unit hp.le (by linarith : p ≤ 1) hq0 hq1
      (a := q) (c := p)
  let D := (1 : ℝ) + max (K : ℝ) 2
  have hdecay : Tendsto (fun n : ℕ => C * Real.exp (-c * n) * D * D) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    simpa only [zero_mul, mul_zero, Function.comp_apply, neg_mul] using
      ((he.const_mul C).mul_const D).mul_const D
  obtain ⟨n, hn, hsmall⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (hdecay.eventually (gt_mem_nhds hε))).exists
  have hmix := hEM.lipschitz hα hα1 zero_le_one zero_le_one
    (fun x => (abs_of_nonneg (hg x).1).symm ▸ (hg x).2)
    (fun x => (abs_of_nonneg (hg x).1).symm ▸ (hg x).2) hgLip hgLip hn
  let S := T^[n]
  have hS : MeasurePreserving S μ μ := hT.iterate n
  have hSu : ∀ x, u (S x) = u x := by
    have hinv : S ⁻¹' s = s :=
      (show Function.IsFixedPt (Set.preimage T) s from hTs).preimage_iterate n
    intro x
    by_cases hx : x ∈ s
    · have hx' : S x ∈ s := by change x ∈ S ⁻¹' s; rwa [hinv]
      simp [u, hx, hx']
    · have hx' : S x ∉ s := by change x ∉ S ⁻¹' s; rwa [hinv]
      simp [u, hx, hx']
  have hcorrU : (fun x => u x * u (S x)) = u := by
    funext x
    rw [hSu]
    by_cases hx : x ∈ s <;> simp [u, hx]
  have hgp : Integrable (fun x => g x * g (S x)) μ := by
    refine Integrable.of_bound (hig.aestronglyMeasurable.mul
      ((hgLip.continuous.measurable.comp hS.measurable).aestronglyMeasurable)) 1 ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg x).1, abs_of_nonneg (hg (S x)).1]
      exact (mul_le_of_le_one_left (hg (S x)).1 (hg x).2).trans (hg (S x)).2
  have hierrS : Integrable (fun x => |g (S x) - u (S x)|) μ :=
    hS.integrable_comp_of_integrable hierr
  have hshift : (∫ x, |g (S x) - u (S x)| ∂μ) = ∫ x, |g x - u x| ∂μ := by
    have hm : AEStronglyMeasurable (fun x => |g x - u x|) (μ.map S) := hS.map_eq.symm ▸
      hierr.aestronglyMeasurable
    rw [← integral_map hS.measurable.aemeasurable hm, hS.map_eq]
  have hcorr : |(∫ x, g x * g (S x) ∂μ) - p| ≤
      2 * (∫ x, |g x - u x| ∂μ) := by
    have huProd : Integrable (fun x => u x * u (S x)) μ := hcorrU.symm ▸ hiu
    have huInt : (∫ x, u x * u (S x) ∂μ) = p := by rw [hcorrU, hpint]
    rw [← huInt, ← integral_sub hgp huProd]
    refine abs_integral_le_integral_abs.trans ?_
    have hcomp : (∫ x, |g x * g (S x) - u x * u (S x)| ∂μ) ≤
        ∫ x, |g x - u x| + |g (S x) - u (S x)| ∂μ :=
      integral_mono (hgp.sub huProd).abs (hierr.add hierrS) fun x =>
        abs_mul_sub_mul_le_of_mem_unit (hu x).1 (hu x).2 (hg (S x)).1 (hg (S x)).2
    rwa [integral_add hierr hierrS, hshift, ← two_mul] at hcomp
  have hcsmall : |(∫ x, g x * g (S x) ∂μ) - q * q| < ε := by
    exact (show _ ≤ C * Real.exp (-c * n) * D * D by
      simpa [S, q, D] using hmix).trans_lt hsmall
  have hmass : p * (1 - p) < 5 * ε := by
    linarith [(abs_le.mp hcorr).1, (abs_lt.mp hcsmall).2, (abs_le.mp hmeans).2]
  dsimp [ε] at hmass
  linarith [mul_pos hp hpc]

/-- `d(T^k x, T^k y) ≤ L^k d(x, y)`. -/
theorem EMSystem.dist_iterate_le (E : EMSystem M) (k : ℕ) (x y : M) :
    dist (E.T^[k] x) (E.T^[k] y) ≤ E.L ^ k * dist x y := by
  have hL0 : 0 ≤ E.L := by linarith [E.two_le_L]
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ]
    calc dist (E.T^[k] (E.T x)) (E.T^[k] (E.T y)) ≤ E.L ^ k * dist (E.T x) (E.T y) := ih _ _
      _ ≤ E.L ^ k * (E.L * dist x y) :=
          mul_le_mul_of_nonneg_left (E.lip x y) (pow_nonneg hL0 k)
      _ = E.L ^ k * E.L * dist x y := by ring

/-- `L^{α k} = (L^k)^α`. -/
theorem EMSystem.rpow_eq (E : EMSystem M) (k : ℕ) : E.L ^ (E.α * k) = (E.L ^ k) ^ E.α := by
  have hL0 : 0 ≤ E.L := by linarith [E.two_le_L]
  rw [mul_comm, Real.rpow_mul hL0, Real.rpow_natCast]

/-- `L^{α k} ≤ L^k`. -/
theorem EMSystem.rpow_le_pow (E : EMSystem M) (k : ℕ) : E.L ^ (E.α * k) ≤ E.L ^ k := by
  have hL1 : 1 ≤ E.L := by linarith [E.two_le_L]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL1
    (mul_le_of_le_one_left (Nat.cast_nonneg k) E.α_le_one)

/-- Hölder seminorm of `u ∘ T^k`. -/
theorem EMSystem.holder_iterate (E : EMSystem M) {u : M → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hH : ∀ x y, |u x - u y| ≤ h * dist x y ^ E.α) (k : ℕ) (x y : M) :
    |u (E.T^[k] x) - u (E.T^[k] y)| ≤ h * E.L ^ (E.α * k) * dist x y ^ E.α := by
  have hL0 : 0 ≤ E.L := by linarith [E.two_le_L]
  calc |u (E.T^[k] x) - u (E.T^[k] y)| ≤ h * dist (E.T^[k] x) (E.T^[k] y) ^ E.α := hH _ _
    _ ≤ h * (E.L ^ k * dist x y) ^ E.α := by
        refine mul_le_mul_of_nonneg_left ?_ hh
        exact Real.rpow_le_rpow dist_nonneg (E.dist_iterate_le k x y) E.α_pos.le
    _ = h * E.L ^ (E.α * k) * dist x y ^ E.α := by
        rw [Real.mul_rpow (pow_nonneg hL0 k) dist_nonneg, E.rpow_eq]; ring

theorem geom_sum_le_pow {L : ℝ} (hL : 2 ≤ L) (i : ℕ) :
    ∑ k ∈ Finset.range i, L ^ k ≤ L ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ L ^ i := pow_nonneg (by linarith) i
    nlinarith

theorem nat_le_pow {L : ℝ} (hL : 2 ≤ L) (i : ℕ) : (i : ℝ) ≤ L ^ i := by
  have h1 : (i : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) hL i)

/-- **Lemma 2.4**. -/
theorem Lemma_2_4 (E : EMSystem M) {u : M → ℝ} {A : ℝ} (hu : HolderNormLE E.α u A) (i : ℕ)
    (_hi : 1 ≤ i) :
    HolderNormLE E.α (fun x => u (E.T^[i] x)) (E.L ^ (E.α * i) * A) ∧
    HolderNormLE E.α (fun x => u (E.T^[i] x)) (E.L ^ i * A) ∧
    HolderNormLE E.α (birkhoffSum E.T u i) (E.L ^ i * A) := by
  obtain ⟨a, h, ha, hh, hah, hb, hH⟩ := hu
  have hL1 : 1 ≤ E.L := by linarith [E.two_le_L]
  have hL0 : 0 ≤ E.L := by linarith
  have hA : 0 ≤ A := by linarith
  have hpow1 : 1 ≤ E.L ^ (E.α * i) :=
    Real.one_le_rpow hL1 (mul_nonneg E.α_pos.le (Nat.cast_nonneg _))
  have h1 : HolderNormLE E.α (fun x => u (E.T^[i] x)) (E.L ^ (E.α * i) * A) := by
    refine ⟨a, h * E.L ^ (E.α * i), ha, mul_nonneg hh (by linarith), ?_, fun x => hb _,
      E.holder_iterate hh hH i⟩
    nlinarith [mul_nonneg (show (0:ℝ) ≤ E.L ^ (E.α * i) by linarith)
      (show 0 ≤ A - a - h by linarith), mul_nonneg ha (show 0 ≤ E.L ^ (E.α * i) - 1 by linarith)]
  refine ⟨h1, holderNormLE_mono h1 (mul_le_mul_of_nonneg_right (E.rpow_le_pow i) hA), ?_⟩
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range i, E.L ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg hL0 k
  refine ⟨i * a, h * ∑ k ∈ Finset.range i, E.L ^ k, mul_nonneg (Nat.cast_nonneg _) ha,
    mul_nonneg hh hsum0, ?_, ?_, ?_⟩
  · have hiL := nat_le_pow E.two_le_L i
    have hgL := geom_sum_le_pow E.two_le_L i
    nlinarith [mul_le_mul_of_nonneg_right hiL ha, mul_le_mul_of_nonneg_left hgL hh,
      mul_le_mul_of_nonneg_left hah (pow_nonneg hL0 i)]
  · intro x
    simp only [birkhoffSum]
    calc |∑ k ∈ Finset.range i, u (E.T^[k] x)| ≤ ∑ k ∈ Finset.range i, |u (E.T^[k] x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range i, a := Finset.sum_le_sum fun k _ => hb _
      _ = i * a := by simp
  · intro x y
    simp only [birkhoffSum]
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range i, (u (E.T^[k] x) - u (E.T^[k] y))|
        ≤ ∑ k ∈ Finset.range i, |u (E.T^[k] x) - u (E.T^[k] y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range i, h * E.L ^ k * dist x y ^ E.α := by
          refine Finset.sum_le_sum fun k _ => (E.holder_iterate hh hH k x y).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          exact mul_le_mul_of_nonneg_left (E.rpow_le_pow k) hh
      _ = h * (∑ k ∈ Finset.range i, E.L ^ k) * dist x y ^ E.α := by
          rw [Finset.mul_sum, Finset.sum_mul]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Hölder functions are continuous. -/
theorem isHolder_continuous {α : ℝ} (hα : 0 < α) {u : M → ℝ} (hu : IsHolder α u) :
    Continuous u := by
  obtain ⟨A, a, h, -, hh, -, -, hH⟩ := hu
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous fun y => h * dist y x ^ α :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      fun _ => Or.inr hα.le)
  have h0 : Tendsto (fun y => h * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    have := hc.tendsto x
    simpa [Real.zero_rpow hα.ne'] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun y => by rw [Real.norm_eq_abs]; exact hH y x) h0

/-- Continuous functions on the compact space `M` are integrable for finite measures. -/
theorem continuous_integrable {μ : Measure M} [IsFiniteMeasure μ] {g : M → ℝ}
    (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem EMSystem.measurableEmbedding_iterate (E : EMSystem M) (n : ℕ) :
    MeasurableEmbedding (E.T^[n]) := by
  induction n with
  | zero => exact MeasurableEmbedding.id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp E.T.measurableEmbedding

/-- **Lemma 2.6**. Here `V_f = ∑_{i ∈ ℤ} |μ(f f∘T^i)| = |μ(f²)| + 2 ∑_{i ≥ 1} |μ(f f∘T^i)|`. -/
theorem Lemma_2_6 (S : Standing M) :
    Summable (fun i : ℕ => |S.corr i|) ∧
    0 ≤ S.sigmaSq ∧
    (∀ n : ℕ, 1 ≤ n → ∫ x, S.Sn n x ^ 2 ∂S.μ ≤
      (|S.corr 0| + 2 * ∑' i : ℕ, |S.corr (i + 1)|) * n) ∧
    (∃ Cf : ℝ, ∀ n : ℕ, 1 ≤ n → |∫ x, S.Sn n x ^ 2 ∂S.μ - n * S.sigmaSq| ≤ Cf) ∧
    Tendsto (fun n : ℕ => (∫ x, S.Sn n x ^ 2 ∂S.μ) / n) atTop (𝓝 S.sigmaSq) := by
  have hf : Continuous S.f := isHolder_continuous S.α_pos S.f_holder
  have hT : Continuous S.T := S.T.continuous
  have hTk : ∀ k, Continuous (S.T^[k]) := fun k => hT.iterate k
  have hSn : ∀ n, Continuous (S.Sn n) := fun n => by
    show Continuous fun x => ∑ k ∈ Finset.range n, S.f (S.T^[k] x)
    exact continuous_finsetSum _ fun k _ => hf.comp (hTk k)
  have hinv : ∀ g : M → ℝ, ∫ x, g (S.T x) ∂S.μ = ∫ x, g x ∂S.μ :=
    fun g => S.inv.integral_comp S.T.measurableEmbedding g
  -- the recursion `μ(S_{n+1}²) = μ(S_n²) + D n`
  set D : ℕ → ℝ := fun m => S.corr 0 + 2 * ∑ k ∈ Finset.range m, S.corr (k + 1) with hD
  have hrec : ∀ n, ∫ x, S.Sn (n + 1) x ^ 2 ∂S.μ = ∫ x, S.Sn n x ^ 2 ∂S.μ + D n := by
    intro n
    have e1 : ∀ x, S.Sn (n + 1) x ^ 2 =
        S.f x * S.f x + 2 * (S.f x * S.Sn n (S.T x)) + S.Sn n (S.T x) ^ 2 := by
      intro x; simp only [Standing.Sn, birkhoffSum_succ_apply']; ring
    have e2 : ∫ x, S.f x * S.Sn n (S.T x) ∂S.μ = ∑ k ∈ Finset.range n, S.corr (k + 1) := by
      simp only [Standing.Sn, birkhoffSum, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Standing.corr, Function.iterate_succ_apply]
      · intro k _
        exact continuous_integrable (hf.mul (hf.comp ((hTk k).comp hT)))
    simp_rw [e1]
    have i1 : Integrable (fun x => S.f x * S.f x) S.μ := continuous_integrable (hf.mul hf)
    have i2 : Integrable (fun x => 2 * (S.f x * S.Sn n (S.T x))) S.μ :=
      continuous_integrable (continuous_const.mul (hf.mul ((hSn n).comp hT)))
    have i3 : Integrable (fun x => S.Sn n (S.T x) ^ 2) S.μ :=
      continuous_integrable (((hSn n).comp hT).pow 2)
    have i12 : Integrable (fun x => S.f x * S.f x + 2 * (S.f x * S.Sn n (S.T x))) S.μ :=
      i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, e2,
      hinv (fun y => S.Sn n y ^ 2)]
    simp only [hD, Standing.corr, Function.iterate_zero, id]
    ring
  have hQ : ∀ n, ∫ x, S.Sn n x ^ 2 ∂S.μ = ∑ m ∈ Finset.range n, D m := by
    intro n
    induction n with
    | zero => simp [Standing.Sn]
    | succ n ih => rw [hrec, ih, Finset.sum_range_succ]
  -- exponential decay of correlations
  obtain ⟨A, hA⟩ := S.f_holder
  set r := Real.exp (-S.c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [S.c_pos])
  set K := |S.C₀| * A ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hcorr : ∀ i : ℕ, |S.corr (i + 1)| ≤ K * r ^ (i + 1) := by
    intro i
    have h := S.em S.f S.f A A hA hA (i + 1) (by omega)
    rw [S.f_centred, mul_zero, sub_zero] at h
    have he : Real.exp (-S.c * ((i + 1 : ℕ) : ℝ)) = r ^ (i + 1) := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [he] at h
    have hpos : 0 ≤ r ^ (i + 1) * A * A := by
      rw [mul_assoc]; exact mul_nonneg (pow_nonneg hr0 _) (mul_self_nonneg A)
    calc |S.corr (i + 1)| ≤ S.C₀ * r ^ (i + 1) * A * A := h
      _ = S.C₀ * (r ^ (i + 1) * A * A) := by ring
      _ ≤ |S.C₀| * (r ^ (i + 1) * A * A) := mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ = K * r ^ (i + 1) := by rw [hK]; ring
  have hgeom : Summable fun i : ℕ => r ^ i := summable_geometric_of_lt_one hr0 hr1
  have hsumabs : Summable fun i : ℕ => |S.corr (i + 1)| := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) hcorr ?_
    exact ((summable_nat_add_iff 1).mpr hgeom).mul_left K
  have hsum0 : Summable fun i : ℕ => |S.corr i| := (summable_nat_add_iff 1).mp hsumabs
  have hsc : Summable fun i : ℕ => S.corr (i + 1) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hsumabs)
  -- the tails
  have hσ : S.sigmaSq = S.corr 0 + 2 * ∑' i : ℕ, S.corr (i + 1) := S.sigmaSq_eq
  have htail : ∀ m : ℕ, |D m - S.sigmaSq| ≤ 2 * K * r / (1 - r) * r ^ m := by
    intro m
    have hsplit := hsc.sum_add_tsum_nat_add m
    have hdiff : D m - S.sigmaSq = -(2 * ∑' k : ℕ, S.corr (k + m + 1)) := by
      simp only [hD]; rw [hσ, ← hsplit]; ring
    have hb : ∀ k : ℕ, |S.corr (k + m + 1)| ≤ (K * r ^ (m + 1)) * r ^ k := by
      intro k
      calc |S.corr (k + m + 1)| ≤ K * r ^ (k + m + 1) := hcorr (k + m)
        _ = (K * r ^ (m + 1)) * r ^ k := by ring
    have hsabs : Summable fun k : ℕ => |S.corr (k + m + 1)| :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _) hb (hgeom.mul_left _)
    have h1 : |∑' k : ℕ, S.corr (k + m + 1)| ≤ ∑' k : ℕ, |S.corr (k + m + 1)| := by
      have := norm_tsum_le_tsum_norm (f := fun k : ℕ => S.corr (k + m + 1))
        (by simpa [Real.norm_eq_abs] using hsabs)
      simpa [Real.norm_eq_abs] using this
    have h2 : ∑' k : ℕ, |S.corr (k + m + 1)| ≤ (K * r ^ (m + 1)) * (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
      exact hsabs.tsum_le_tsum hb (hgeom.mul_left _)
    rw [hdiff, abs_neg, abs_mul, abs_two]
    calc 2 * |∑' k : ℕ, S.corr (k + m + 1)| ≤ 2 * ((K * r ^ (m + 1)) * (1 - r)⁻¹) := by
          linarith
      _ = 2 * K * r / (1 - r) * r ^ m := by rw [pow_succ]; field_simp
  set Cf := 2 * K * r / (1 - r) * (1 - r)⁻¹ with hCf
  have hbound : ∀ n : ℕ, |∫ x, S.Sn n x ^ 2 ∂S.μ - n * S.sigmaSq| ≤ Cf := by
    intro n
    have hc0 : 0 ≤ 2 * K * r / (1 - r) := by
      have : 0 < 1 - r := by linarith
      positivity
    rw [hQ, show (n : ℝ) * S.sigmaSq = ∑ m ∈ Finset.range n, S.sigmaSq by simp,
      ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.range n, (D m - S.sigmaSq)|
        ≤ ∑ m ∈ Finset.range n, |D m - S.sigmaSq| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range n, 2 * K * r / (1 - r) * r ^ m := Finset.sum_le_sum fun m _ => htail m
      _ = 2 * K * r / (1 - r) * ∑ m ∈ Finset.range n, r ^ m := by rw [Finset.mul_sum]
      _ ≤ 2 * K * r / (1 - r) * ∑' m : ℕ, r ^ m := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          exact hgeom.sum_le_tsum _ fun m _ => pow_nonneg hr0 m
      _ = Cf := by rw [tsum_geometric_of_lt_one hr0 hr1]
  have hlim : Tendsto (fun n : ℕ => (∫ x, S.Sn n x ^ 2 ∂S.μ) / n) atTop (𝓝 S.sigmaSq) := by
    have h1 : Tendsto (fun n : ℕ => S.sigmaSq + (∫ x, S.Sn n x ^ 2 ∂S.μ - n * S.sigmaSq) / n)
        atTop (𝓝 (S.sigmaSq + 0)) := by
      refine tendsto_const_nhds.add
        (squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat Cf))
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
      gcongr
      exact hbound n
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp
    ring
  refine ⟨hsum0, ?_, ?_, ⟨Cf, fun n _ => hbound n⟩, hlim⟩
  · exact ge_of_tendsto' hlim fun n =>
      div_nonneg (integral_nonneg fun x => sq_nonneg _) (Nat.cast_nonneg n)
  · intro n _
    rw [hQ]
    have hDle : ∀ m : ℕ, D m ≤ |S.corr 0| + 2 * ∑' i : ℕ, |S.corr (i + 1)| := by
      intro m
      have h1 : ∑ k ∈ Finset.range m, S.corr (k + 1) ≤ ∑ k ∈ Finset.range m, |S.corr (k + 1)| :=
        Finset.sum_le_sum fun k _ => le_abs_self _
      have h2 : ∑ k ∈ Finset.range m, |S.corr (k + 1)| ≤ ∑' i : ℕ, |S.corr (i + 1)| :=
        hsumabs.sum_le_tsum _ fun k _ => abs_nonneg _
      have h3 := le_abs_self (S.corr 0)
      simp only [hD]
      linarith
    calc ∑ m ∈ Finset.range n, D m
        ≤ ∑ m ∈ Finset.range n, (|S.corr 0| + 2 * ∑' i : ℕ, |S.corr (i + 1)|) :=
          Finset.sum_le_sum fun m _ => hDle m
      _ = (|S.corr 0| + 2 * ∑' i : ℕ, |S.corr (i + 1)|) * n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- **Proposition 2.8**. -/
theorem Proposition_2_8 (S : Standing M) :
    S.sigmaSq = 0 ↔ ∃ g : M → ℝ, MemLp g 2 S.μ ∧ S.f =ᵐ[S.μ] fun x => g x - g (S.T x) := by
  obtain ⟨-, -, -, ⟨Cf, hCf⟩, hlim⟩ := Lemma_2_6 S
  have hf : Continuous S.f := isHolder_continuous S.α_pos S.f_holder
  have hT : Continuous S.T := S.T.continuous
  have hSnc : ∀ n, Continuous (S.Sn n) := fun n => by
    show Continuous fun x => ∑ k ∈ Finset.range n, S.f (S.T^[k] x)
    exact continuous_finsetSum _ fun k _ => hf.comp (hT.iterate k)
  constructor
  · intro h0
    have hcoe : (S.T.toMeasurableEquiv : M → M) = S.T := Homeomorph.toMeasurableEquiv_coe _
    have hbdd : ∃ C : ℝ, ∀ N : ℕ,
        ∫ y, (∑ n ∈ Finset.range N, S.f (S.T.toMeasurableEquiv^[n] y)) ^ 2 ∂S.μ ≤ C := by
      refine ⟨max Cf 0, fun N => ?_⟩
      have e : ∀ y, (∑ n ∈ Finset.range N, S.f (S.T.toMeasurableEquiv^[n] y)) = S.Sn N y := by
        intro y; rw [hcoe]; rfl
      simp_rw [e]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [Standing.Sn]
      · have := hCf N hN
        rw [h0, mul_zero, sub_zero] at this
        exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hF : MeasurePreserving S.T.toMeasurableEquiv S.μ S.μ := by
      rw [hcoe]; exact S.inv
    obtain ⟨A, a, h, -, -, -, hb, -⟩ := S.f_holder
    have hmem : MemLp S.f 2 S.μ :=
      MemLp.of_bound hf.aestronglyMeasurable a
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
    obtain ⟨B, hB, hfB⟩ := Theorem_2_7 S.μ S.T.toMeasurableEquiv hF S.f hmem S.f_centred hbdd
    refine ⟨-B, hB.neg, ?_⟩
    filter_upwards [hfB] with x hx
    rw [hx, hcoe]
    simp only [Pi.neg_apply]
    ring
  · rintro ⟨g, hg, hfg⟩
    have hk : ∀ k : ℕ, ∀ᵐ x ∂S.μ, S.f (S.T^[k] x) = g (S.T^[k] x) - g (S.T^[k + 1] x) := by
      intro k
      have := (S.inv.iterate k).quasiMeasurePreserving.ae_eq_comp hfg
      filter_upwards [this] with x hx
      simp only [Function.comp_apply] at hx
      rw [hx, Function.iterate_succ_apply']
    have hall : ∀ᵐ x ∂S.μ, ∀ k : ℕ,
        S.f (S.T^[k] x) = g (S.T^[k] x) - g (S.T^[k + 1] x) := ae_all_iff.mpr hk
    have hSn : ∀ n, ∀ᵐ x ∂S.μ, S.Sn n x = g x - g (S.T^[n] x) := by
      intro n
      filter_upwards [hall] with x hx
      show ∑ k ∈ Finset.range n, S.f (S.T^[k] x) = _
      rw [Finset.sum_congr rfl (fun k _ => hx k)]
      exact (Finset.sum_range_sub' (fun i => g (S.T^[i] x)) n).trans (by simp)
    have hg2 : Integrable (fun x => g x ^ 2) S.μ := hg.integrable_sq
    have hgT : ∀ n, Integrable (fun x => g (S.T^[n] x) ^ 2) S.μ := fun n =>
      ((S.inv.iterate n).integrable_comp_emb (S.measurableEmbedding_iterate n)).mpr hg2
    have hgTint : ∀ n, ∫ x, g (S.T^[n] x) ^ 2 ∂S.μ = ∫ x, g x ^ 2 ∂S.μ := fun n =>
      (S.inv.iterate n).integral_comp (S.measurableEmbedding_iterate n) (fun y => g y ^ 2)
    have hbound : ∀ n, ∫ x, S.Sn n x ^ 2 ∂S.μ ≤ 4 * ∫ x, g x ^ 2 ∂S.μ := by
      intro n
      calc ∫ x, S.Sn n x ^ 2 ∂S.μ ≤ ∫ x, (2 * g x ^ 2 + 2 * g (S.T^[n] x) ^ 2) ∂S.μ := by
            refine integral_mono_ae (continuous_integrable ((hSnc n).pow 2))
              ((hg2.const_mul 2).add ((hgT n).const_mul 2)) ?_
            filter_upwards [hSn n] with x hx
            rw [hx]
            nlinarith [sq_nonneg (g x + g (S.T^[n] x))]
        _ = 4 * ∫ x, g x ^ 2 ∂S.μ := by
            rw [integral_add (hg2.const_mul 2) ((hgT n).const_mul 2), integral_const_mul,
              integral_const_mul, hgTint]
            ring
    have h0 : Tendsto (fun n : ℕ => (∫ x, S.Sn n x ^ 2 ∂S.μ) / n) atTop (𝓝 0) :=
      squeeze_zero (fun n => div_nonneg (integral_nonneg fun x => sq_nonneg _) (Nat.cast_nonneg _))
        (fun n => div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg _))
        (tendsto_const_div_atTop_nhds_zero_nat _)
    exact tendsto_nhds_unique hlim h0

end RenormalisationCLT
