import RenormalisationCLT.Section7Expansion

/-!
# Local growth over fixed blocks

We use preservation of measure to control the total logarithmic growth over a sequence of
blocks. This turns the macroscopic image estimate into a lower bound on mean local growth.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [MetricSpace M] [CompactSpace M] [BorelSpace M] in
private theorem measureReal_compl_ge_half {μ : Measure M} [IsProbabilityMeasure μ]
    {f : M → ℝ} (hf : Measurable f) (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : 0 < b) (hmean : (∫ x, f x ∂μ) ≤ b / 2) :
    (1 / 2 : ℝ) ≤ μ.real {x | f x ≤ b} := by
  have hbad : μ {x | b < f x} ≤ ENNReal.ofReal (1 / 2) := by
    calc
      μ {x | b < f x} ≤ ENNReal.ofReal (∫ x, b⁻¹ * f x ∂μ) :=
        (hfi.const_mul _).measure_le_integral
          (ae_of_all _ fun x => mul_nonneg (inv_nonneg.mpr hb.le) (hf0 x)) (fun x hx => by
            rw [← div_eq_inv_mul, le_div_iff₀ hb, one_mul]
            exact hx.le)
      _ ≤ ENNReal.ofReal (1 / 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul, ← div_eq_inv_mul, div_le_iff₀ hb]
        linarith
  have hbadReal : μ.real {x | b < f x} ≤ 1 / 2 := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
    exact ENNReal.toReal_mono (by simp) hbad
  have hs : MeasurableSet {x | f x ≤ b} := measurableSet_le hf measurable_const
  have hsum := measureReal_add_measureReal_compl (μ := μ) hs
  have hcompl : {x | f x ≤ b}ᶜ = {x | b < f x} := by ext x; simp
  rw [hcompl, probReal_univ] at hsum
  linarith

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Iterating a local bound by the exponential of a nonnegative cost. The total cost bounds
all intermediate distances, so the local bound remains applicable throughout. -/
private theorem dist_iterate_block_le (B : M → M) (q : M → ℝ) (hq : ∀ x, 0 ≤ q x)
    {δ : ℝ} (hB : ∀ x y, dist y x < δ → dist (B y) (B x) ≤ Real.exp (q x) * dist y x)
    {x y : M} {k : ℕ}
    (hsmall : Real.exp (∑ j ∈ Finset.range k, q (B^[j] x)) * dist y x < δ) :
    dist (B^[k] y) (B^[k] x) ≤ Real.exp (∑ j ∈ Finset.range k, q (B^[j] x)) * dist y x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsum : (∑ j ∈ Finset.range k, q (B^[j] x)) ≤
          ∑ j ∈ Finset.range (k + 1), q (B^[j] x) := by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (hq _)
      have hprev := ih ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) dist_nonneg).trans_lt hsmall)
      have hdelta : dist (B^[k] y) (B^[k] x) < δ :=
        hprev.trans_lt ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) dist_nonneg).trans_lt hsmall)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.sum_range_succ,
        Real.exp_add]
      calc
        dist (B (B^[k] y)) (B (B^[k] x)) ≤ Real.exp (q (B^[k] x)) * dist (B^[k] y) (B^[k] x) :=
          hB _ _ hdelta
        _ ≤ Real.exp (q (B^[k] x)) * (Real.exp (∑ j ∈ Finset.range k, q (B^[j] x)) * dist y x) :=
          mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
        _ = _ := by ring

/-- A non-atomic exponentially mixing system cannot have arbitrarily small mean local growth
over fixed blocks. Here `q x` is an upper bound on the logarithmic Lipschitz cost of one block
at `x` inside a ball of uniform radius. -/
theorem mean_block_growth_lower (E : EMSystem M) (Mdl : ManifoldModel M)
    (hatoms : ∀ x, E.μ {x} = 0) {η : ℝ} (hη : 0 < η)
    (hrate : η * ((Mdl.dim : ℝ) + 1) < E.c)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {q : M → ℝ}
    (hq : Measurable q) (hqi : Integrable q E.μ) (hq0 : ∀ x, 0 ≤ q x)
    (hB : ∀ x y, dist y x < δ →
      dist (E.T^[m] y) (E.T^[m] x) ≤ Real.exp (q x) * dist y x) :
    η * m / 4 < ∫ x, q x ∂E.μ := by
  by_contra! hmean
  obtain ⟨ρ, hρ, hexpand⟩ := exists_macroscopic_ball_image E Mdl hatoms hη hrate
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let B := (E.T : M → M)^[m]
  have hBiter (j : ℕ) : B^[j] = (E.T : M → M)^[m * j] := (Function.iterate_mul _ _ _).symm
  have hpres (j : ℕ) : MeasurePreserving (B^[j]) E.μ E.μ := by
    rw [hBiter]; exact E.inv.iterate _
  have hemb (j : ℕ) : MeasurableEmbedding (B^[j]) := by
    rw [hBiter]
    exact E.measurableEmbedding_iterate _
  have hmTop : Tendsto (fun k : ℕ => m * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun i => ⟨i, fun k hk => hk.trans (Nat.le_mul_of_pos_left k hm)⟩
  have hdecay : Tendsto (fun k : ℕ => 2 * Real.exp (-(η / 2) * (m * k : ℕ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => (m * k : ℕ) : ℕ → ℝ) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hmTop
    have he := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (show -(η / 2) < 0 by linarith)).2 ht)
    simpa using he.const_mul (2 : ℝ)
  obtain ⟨k, hexp, hsmall, hk⟩ := ((hmTop.eventually hexpand).and
    ((hdecay.eventually (eventually_lt_nhds (lt_min hδ hρ))).and
      (eventually_gt_atTop (0 : ℕ)))).exists
  let total : M → ℝ := fun x => ∑ j ∈ Finset.range k, q (B^[j] x)
  let b := η / 2 * (m * k : ℕ)
  have hb : 0 < b := by dsimp [b]; positivity
  have htotal : Measurable total :=
    Finset.measurable_sum _ fun j _ => hq.comp (hpres j).measurable
  have htotali : Integrable total E.μ :=
    integrable_finsetSum _ fun j _ => (hpres j).integrable_comp_of_integrable hqi
  have htotal0 (x : M) : 0 ≤ total x := Finset.sum_nonneg fun _ _ => hq0 _
  have htotMean : (∫ x, total x ∂E.μ) ≤ b / 2 := by
    change (∫ x, ∑ j ∈ Finset.range k, (q ∘ B^[j]) x ∂E.μ) ≤ b / 2
    rw [integral_finsetSum _ (fun j _ => (hpres j).integrable_comp_of_integrable hqi)]
    simp only [Function.comp_apply, fun j : ℕ => (hpres j).integral_comp (hemb j) q, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    calc
      (k : ℝ) * (∫ x, q x ∂E.μ) ≤ k * (η * m / 4) :=
        mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
      _ = b / 2 := by dsimp [b]; push_cast; ring
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    hexp _ (measureReal_compl_ge_half htotal htotali htotal0 hb htotMean)
  have hx' : total x ≤ b := hx
  have hy' : dist y x < 2 * Real.exp (-η * (m * k : ℕ)) := hy
  have hbound : Real.exp (total x) * dist y x ≤
      2 * Real.exp (-(η / 2) * (m * k : ℕ)) := by
    calc
      _ ≤ Real.exp b * (2 * Real.exp (-η * (m * k : ℕ))) :=
        mul_le_mul (Real.exp_le_exp.mpr hx') hy'.le dist_nonneg (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        dsimp [b]
        ring
  have hfinal := dist_iterate_block_le B q hq0 hB (hbound.trans_lt (hsmall.trans_le (min_le_left _ _)))
  rw [hBiter] at hfinal
  exact (not_lt_of_ge hxy) (hfinal.trans_lt (hbound.trans_lt (hsmall.trans_le (min_le_right _ _))))

end RenormalisationCLT
