import RenormalisationCLT.Pesin.Maldonado.Basic

/-!
# Counterexample to the original metric-space statement of a4

The fields of `LyapunovCharts` never relate the *images* of two different charts: nothing says
that `h_x(𝒩_τ(0))` meets `h_y(𝒩_{𝔯(y)}(0))` when `x, y ∈ 𝒫_τ` are close.  The second conjunct of
(a4) (`h_x(a, η_{x,y}(a)) ∈ W^u(y)` for `|a| < τ/2`) then fails already at `a = 0`.

Counterexample: `du = ds = 0` (so `Coord 0 0` is a point) and `M = Spike`, the natural numbers
with the metric `d(m,n) = max(1/(m+1), 1/(n+1))` (`m ≠ n`).  Its topology is discrete, but
`d(N, N+1) → 0`.  The chart at `x` is the constant map to `x` (its target `{x}` is open), all
dynamics is the identity.  Every field of `LyapunovCharts` holds trivially, `𝒫_τ = M` for
`τ ≤ 1`, but `h_x(0, η 0) = x ≠ y` while `W^u(y) ⊆ {y}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

namespace ChartBA4

/-- The natural numbers with a discrete metric in which `n` and `n+1` get arbitrarily close. -/
@[ext] structure Spike where
  /-- the underlying natural number -/
  val : ℕ

/-- The distance on `Spike`. -/
def spikeDist (m n : ℕ) : ℝ := if m = n then 0 else max (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1))

lemma spikeDist_nonneg (m n : ℕ) : 0 ≤ spikeDist m n := by
  unfold spikeDist; split_ifs
  · exact le_rfl
  · exact le_max_of_le_left (by positivity)

lemma spikeDist_ge (m n : ℕ) (h : m ≠ n) : 1 / ((m : ℝ) + 1) ≤ spikeDist m n := by
  unfold spikeDist; simp only [h, ↓reduceIte]; exact le_max_left _ _

lemma spikeDist_triangle (m n p : ℕ) : spikeDist m p ≤ spikeDist m n + spikeDist n p := by
  by_cases hmp : m = p
  · subst hmp; unfold spikeDist; simp only [↓reduceIte]
    exact add_nonneg (spikeDist_nonneg _ _) (spikeDist_nonneg _ _)
  · have h1 : spikeDist m p = max (1 / ((m : ℝ) + 1)) (1 / ((p : ℝ) + 1)) := by
      unfold spikeDist; simp only [hmp, ↓reduceIte]
    rw [h1]
    by_cases hmn : m = n
    · subst hmn
      have hnp : m ≠ p := hmp
      have h2 : spikeDist m p = max (1 / ((m : ℝ) + 1)) (1 / ((p : ℝ) + 1)) := by
        unfold spikeDist; simp only [hnp, ↓reduceIte]
      rw [← h2]; linarith [spikeDist_nonneg m m]
    · by_cases hnp : n = p
      · subst hnp
        linarith [spikeDist_nonneg n n, h1 ▸ (show spikeDist m n = _ from rfl)]
      · have h2 : spikeDist m n = max (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1)) := by
          unfold spikeDist; simp only [hmn, ↓reduceIte]
        have h3 : spikeDist n p = max (1 / ((n : ℝ) + 1)) (1 / ((p : ℝ) + 1)) := by
          unfold spikeDist; simp only [hnp, ↓reduceIte]
        rw [h2, h3]
        have a : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
        have b : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        have c : 0 ≤ 1 / ((p : ℝ) + 1) := by positivity
        apply max_le
        · exact le_add_of_le_of_nonneg (le_max_left _ _) (le_max_of_le_left b)
        · exact le_add_of_nonneg_of_le (le_max_of_le_left a) (le_max_right _ _)

instance : MetricSpace Spike where
  dist m n := spikeDist m.val n.val
  dist_self m := by show spikeDist m.val m.val = 0; unfold spikeDist; simp
  dist_comm m n := by
    show spikeDist m.val n.val = spikeDist n.val m.val
    unfold spikeDist
    by_cases h : m.val = n.val
    · rw [h]
    · simp only [h, (Ne.symm h), ↓reduceIte, max_comm]
  dist_triangle m n p := spikeDist_triangle m.val n.val p.val
  eq_of_dist_eq_zero {m n} h := by
    by_contra hmn
    have hv : m.val ≠ n.val := fun e => hmn (Spike.ext e)
    have := spikeDist_ge m.val n.val hv
    have h' : spikeDist m.val n.val = 0 := h
    have : 0 < 1 / ((m.val : ℝ) + 1) := by positivity
    linarith

instance : MeasurableSpace Spike := ⊤

lemma spike_dist_def (m n : Spike) : dist m n = spikeDist m.val n.val := rfl

lemma isOpen_singleton_spike (x : Spike) : IsOpen ({x} : Set Spike) := by
  rw [Metric.isOpen_iff]
  intro m hm
  rw [mem_singleton_iff] at hm; subst hm
  refine ⟨1 / ((m.val : ℝ) + 1), by positivity, fun k hk => ?_⟩
  rw [mem_ball, spike_dist_def] at hk
  by_contra hne
  have hv : k.val ≠ m.val := fun e => hne (Spike.ext e)
  have h2 : 1 / ((m.val : ℝ) + 1) ≤ spikeDist k.val m.val := by
    unfold spikeDist; simp only [hv, ↓reduceIte]; exact le_max_right _ _
  linarith

lemma spike_dist_succ (N : ℕ) : dist (⟨N⟩ : Spike) ⟨N + 1⟩ = 1 / ((N : ℝ) + 1) := by
  rw [spike_dist_def]; unfold spikeDist
  simp only [(Nat.succ_ne_self N).symm, ↓reduceIte]
  push_cast
  exact max_eq_left (one_div_le_one_div_of_le (by positivity) (by linarith))

instance : Subsingleton (Coord 0 0) := by
  unfold Coord Eu; infer_instance

/-- The constant chart `Coord 0 0 → {x}`. -/
def constChart (x : Spike) : OpenPartialHomeomorph (Coord 0 0) Spike where
  toFun := fun _ => x
  invFun := fun _ => 0
  source := univ
  target := {x}
  map_source' := fun _ _ => rfl
  map_target' := fun _ _ => trivial
  left_inv' := fun _ _ => Subsingleton.elim (α := Coord 0 0) _ _
  right_inv' := fun _ h => h.symm
  open_source := isOpen_univ
  open_target := isOpen_singleton_spike x
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

@[simp] lemma constChart_apply (x : Spike) (p : Coord 0 0) : constChart x p = x := rfl

lemma norm_coord00 (p : Coord 0 0) : ‖p‖ = 0 := by
  rw [Subsingleton.elim p 0, norm_zero]

lemma norm_eu0 (a : Eu 0) : ‖a‖ = 0 := by
  rw [Subsingleton.elim a 0, norm_zero]

lemma norm_clm00 (A : Coord 0 0 →L[ℝ] Coord 0 0) : ‖A‖ = 0 := by
  have : A = 0 := ContinuousLinearMap.ext fun p => Subsingleton.elim (α := Coord 0 0) _ _
  rw [this, norm_zero]

/-- The trivial chart system on `Spike`. -/
def trivialCharts (lam δ : ℝ) (hδ : 0 ≤ δ) :
    LyapunovCharts (Homeomorph.refl Spike) (0 : Measure Spike) lam δ 0 0 where
  α₂ := 1
  α₂_pos := one_pos
  α₂_le_one := le_rfl
  K := 1
  one_le_K := le_rfl
  reg := univ
  measurableSet_reg := MeasurableSet.univ
  measure_reg_compl := by simp
  apply_mem_reg_iff := fun _ => by simp
  rad := fun _ => 1
  measurable_rad := measurable_const
  rad_pos := fun _ _ => one_pos
  rad_le_one := fun _ => le_rfl
  rad_apply_le := fun _ _ => by simpa using Real.one_le_exp hδ
  le_rad_apply := fun _ _ => by simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)
  chart := constChart
  chart_zero := fun _ _ => rfl
  ball_subset_source := fun _ _ => subset_univ _
  dist_chart_le := fun x _ p _ q _ => by
    simp only [constChart_apply, dist_self]; positivity
  dist_le_chart := fun x _ p _ q _ => by
    rw [Subsingleton.elim p q, dist_self]; simp
  fext := fun _ => Homeomorph.refl _
  contDiff_fext := fun _ => contDiff_id
  contDiff_fext_symm := fun _ => contDiff_id
  fext_zero := fun _ => rfl
  chart_fext := fun _ _ _ _ => ⟨trivial, rfl⟩
  chart_fext_symm := fun _ _ _ _ => ⟨trivial, rfl⟩
  lin := fun _ => ContinuousLinearMap.id ℝ _
  fderiv_fext_zero := fun _ => fderiv_id
  lin_inl_snd := fun _ _ => rfl
  lin_inr_fst := fun _ _ => rfl
  norm_lin_le := fun _ _ => by rw [norm_clm00]; exact zero_le_one
  norm_fderiv_symm_le := fun _ _ => by rw [norm_clm00]; exact zero_le_one
  lin_expand := fun _ _ a => by rw [norm_eu0 a]; simp
  lin_contract := fun _ _ b => by rw [norm_eu0 b]; simp [norm_eu0]
  lipschitz_pert := fun _ _ => LipschitzWith.of_dist_le_mul fun p q => by
    rw [Subsingleton.elim p q]; simp
  lipschitz_pert_symm := fun _ _ => LipschitzWith.of_dist_le_mul fun p q => by
    rw [Subsingleton.elim p q]; simp
  holder_fderiv := fun _ _ p q => by rw [norm_clm00]; positivity
  changeCoord := ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ _ _ _ _ => by
    rw [norm_clm00]; simp⟩⟩

/-- The original metric-space statement of a4 fails for `M = Spike` and `lam = 1`.
Use `du = ds = 0`, the trivial chart system, and two distinct close points `x = N`, `y = N + 1`. -/
theorem not_unstable_graph_in_chart :
    ¬ (∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : Spike ≃ₜ Spike) (μ : Measure Spike) (du ds : ℕ)
      (C : LyapunovCharts T μ 1 δ du ds), ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁,
      ∃ α₅ ε Cτ : ℝ, 0 < α₅ ∧ 0 < ε ∧ ∀ x ∈ C.pesinSet τ, ∃ η : Spike → Eu du → Eu ds,
        (∀ y ∈ C.pesinSet τ, dist x y < ε →
          IsC1Hol α₅ Cτ (η y) ∧
          (∀ a : Eu du, ‖a‖ < τ / 2 → C.chart x (a, η y a) ∈ C.localUnstable y (C.rad y)) ∧
          ∀ p ∈ ball (0 : Coord du ds) (C.rad x), ‖p.1‖ < τ / 2 →
            C.chart x p ∈ C.localUnstable y (C.rad y) → p.2 = η y p.1) ∧
        ∀ y₁ ∈ C.pesinSet τ, ∀ y₂ ∈ C.pesinSet τ, dist x y₁ < ε → dist x y₂ < ε →
          ∀ z₁ z₂ : Eu du, ‖z₁‖ < τ / 2 → ‖z₂‖ < τ / 2 →
            ‖fderiv ℝ (η y₁) z₁ - fderiv ℝ (η y₂) z₂‖ ≤
              Cτ * ‖((z₁, η y₁ z₁) : Coord du ds) - (z₂, η y₂ z₂)‖ ^ α₅) := by
  rintro ⟨δ₁, hδ₁, h⟩
  obtain ⟨τ₁, hτ₁, h2⟩ := h (δ₁ / 2) ⟨by positivity, by linarith⟩ (Homeomorph.refl _) 0 0 0
    (trivialCharts 1 (δ₁ / 2) (by positivity))
  have hτpos : 0 < min τ₁ 1 / 2 := by positivity
  have hτlt : min τ₁ 1 / 2 < τ₁ := by
    have := min_le_left τ₁ 1; linarith
  have hτle : min τ₁ 1 / 2 ≤ 1 := by
    have := min_le_right τ₁ 1; linarith
  obtain ⟨α₅, ε, Cτ, -, hε, h3⟩ := h2 (min τ₁ 1 / 2) ⟨hτpos, hτlt⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hx : (⟨N⟩ : Spike) ∈ (trivialCharts 1 (δ₁ / 2) (by positivity)).pesinSet (min τ₁ 1 / 2) :=
    ⟨trivial, hτle⟩
  have hy : (⟨N + 1⟩ : Spike) ∈
      (trivialCharts 1 (δ₁ / 2) (by positivity)).pesinSet (min τ₁ 1 / 2) := ⟨trivial, hτle⟩
  obtain ⟨η, h4, -⟩ := h3 _ hx
  have hmem := (h4 _ hy (by rw [spike_dist_succ]; exact hN)).2.1 0 (by rw [norm_eu0]; positivity)
  obtain ⟨p, -, hp⟩ := hmem
  have hp' : (⟨N + 1⟩ : Spike) = ⟨N⟩ := hp
  exact Nat.succ_ne_self N (congrArg Spike.val hp')

end ChartBA4

end RenormalisationCLT.Pesin.Maldonado
