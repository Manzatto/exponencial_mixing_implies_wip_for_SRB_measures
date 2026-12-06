import RenormalisationCLT.Section7

/-!
# Macroscopic images of exponentially small balls

The expansion estimate from Dolgopyat, Kanigowski and Rodriguez-Hertz, Lemma 3.1.
The estimate needs exponential mixing, absence of atoms and a packing bound.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A set of mass at least one half contains a centre with a quantitative lower ball mass. -/
theorem exists_ball_centered_in_set_measure_lower (μ : Measure M) [IsProbabilityMeasure μ]
    (Mdl : ManifoldModel M) {S : Set M} (hS : (1 / 2 : ℝ) ≤ μ.real S)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ x ∈ S, r ^ Mdl.dim / (2 * max 1 Mdl.CM) ≤ μ.real (Metric.ball x r) := by
  classical
  obtain ⟨F, hcard, hcover⟩ := exists_cover_finset Mdl hr hr1
  let m := r ^ Mdl.dim / (2 * max 1 Mdl.CM)
  have hQ : 0 < max 1 Mdl.CM := one_pos.trans_le (le_max_left _ _)
  have hm : 0 < m := by dsimp [m]; positivity
  have hsub : S ⊆ ⋃ z ∈ F, Metric.ball z (r / 2) ∩ S := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := hcover x
    exact Set.mem_biUnion hz ⟨hxz, hx⟩
  have hhalf : (1 / 2 : ℝ) ≤ ∑ z ∈ F, μ.real (Metric.ball z (r / 2) ∩ S) :=
    hS.trans ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _))
  have hF : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hhalf
    norm_num at hhalf
  by_contra! h
  have hsmall : ∀ z ∈ F, μ.real (Metric.ball z (r / 2) ∩ S) < m := by
    intro z _
    rcases (Metric.ball z (r / 2) ∩ S).eq_empty_or_nonempty with he | ⟨x, hxz, hxS⟩
    · simpa [he] using hm
    · have hball : Metric.ball z (r / 2) ∩ S ⊆ Metric.ball x r := by
        intro y hy
        have hyz : dist y z < r / 2 := hy.1
        have hxz' : dist z x < r / 2 := dist_comm x z ▸ hxz
        exact (dist_triangle y z x).trans_lt (by linarith)
      exact (measureReal_mono hball).trans_lt (h x hxS)
  have hsum := Finset.sum_lt_sum_of_nonempty hF hsmall
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hbound : (F.card : ℝ) * m ≤ 1 / 2 := by
    calc
      (F.card : ℝ) * m ≤ (max 1 Mdl.CM * r ^ (-(Mdl.dim : ℝ))) * m := by
        apply mul_le_mul_of_nonneg_right _ hm.le
        exact hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hr.le _))
      _ = 1 / 2 := by
        rw [Real.rpow_neg hr.le, Real.rpow_natCast]
        dsimp [m]
        field_simp
  exact (not_lt_of_ge hhalf) (hsum.trans_le hbound)

/-- If the image of a ball stays near the image of its centre, mixing bounds the inner ball mass. -/
private theorem ball_mass_of_small_image (E : EMSystem M) (Mdl : ManifoldModel M)
    {r ρ : ℝ} (hr : 0 < r) (hrM : r ≤ Mdl.ρM) (hρ : 0 < ρ) (hρM : ρ ≤ Mdl.ρM)
    {n : ℕ} (hn : 1 ≤ n) (x : M) (htarget : E.μ.real (Metric.ball (E.T^[n] x) (2 * ρ)) ≤ 1 / 2)
    (himage : ∀ y ∈ Metric.ball x (2 * r), E.T^[n] y ∈ Metric.ball (E.T^[n] x) ρ) :
    E.μ.real (Metric.ball x r) / 2 ≤ (9 * |E.C₀| / ρ) * Real.exp (-E.c * n) / r := by
  obtain ⟨φ, _, hφ, hφone, hφzero, hφcont, hφH⟩ :=
    exists_bump Mdl E.α_pos E.α_le_one x hr hrM
  obtain ⟨ψ, _, hψ, hψone, hψzero, _, hψH⟩ :=
    exists_bump Mdl E.α_pos E.α_le_one (E.T^[n] x) hρ hρM
  have heq : ∀ y, φ y * ψ (E.T^[n] y) = φ y := by
    intro y
    by_cases hy : y ∈ Metric.ball x (2 * r)
    · rw [hψone _ (himage y hy), mul_one]
    · rw [hφzero _ hy, zero_mul]
  have hsource : E.μ.real (Metric.ball x r) ≤ ∫ y, φ y ∂E.μ :=
    measureReal_le_integral_of_eq_one E.μ measurableSet_ball (fun y => (hφ y).1)
      (hφcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y hy => (hφone y hy).ge)
  have htargetInt : (∫ y, ψ y ∂E.μ) ≤ 1 / 2 :=
    (integral_le_measureReal_of_eq_zero E.μ measurableSet_ball (fun y => (hψ y).1)
      (fun y => (hψ y).2) hψzero).trans htarget
  have hcorr := E.em φ ψ (3 / r) (3 / ρ) hφH hψH n hn
  simp only [heq] at hcorr
  have hφInt : 0 ≤ ∫ y, φ y ∂E.μ := integral_nonneg fun y => (hφ y).1
  have hprod := mul_le_mul_of_nonneg_left htargetInt hφInt
  calc
    E.μ.real (Metric.ball x r) / 2 ≤
        (∫ y, φ y ∂E.μ) - (∫ y, φ y ∂E.μ) * (∫ y, ψ y ∂E.μ) := by linarith
    _ ≤ E.C₀ * Real.exp (-E.c * n) * (3 / r) * (3 / ρ) :=
      (le_abs_self _).trans hcorr
    _ ≤ |E.C₀| * Real.exp (-E.c * n) * (3 / r) * (3 / ρ) := by
      gcongr
      exact le_abs_self _
    _ = (9 * |E.C₀| / ρ) * Real.exp (-E.c * n) / r := by ring

/-- Every set of mass at least one half contains the centre of an exponentially small ball
whose image reaches a uniform positive distance from the image of its centre. -/
theorem exists_macroscopic_ball_image (E : EMSystem M) (Mdl : ManifoldModel M)
    (hatoms : ∀ x, E.μ {x} = 0) {η : ℝ} (hη : 0 < η)
    (hrate : η * ((Mdl.dim : ℝ) + 1) < E.c) :
    ∃ ρ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ S : Set M, (1 / 2 : ℝ) ≤ E.μ.real S →
      ∃ x ∈ S, ∃ y ∈ Metric.ball x (2 * Real.exp (-η * n)),
        ρ ≤ dist (E.T^[n] y) (E.T^[n] x) := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_uniform_small_ball E.μ hatoms (ε := ENNReal.ofReal (1 / 2)) (by positivity)
  let ρ := min (δ / 2) Mdl.ρM
  have hρ : 0 < ρ := lt_min (by positivity) Mdl.ρM_pos
  have hρM : ρ ≤ Mdl.ρM := min_le_right _ _
  have hρδ : 2 * ρ ≤ δ := by dsimp [ρ]; linarith [min_le_left (δ / 2) Mdl.ρM]
  have hmass : ∀ z, E.μ.real (Metric.ball z (2 * ρ)) ≤ 1 / 2 := by
    intro z
    calc
      E.μ.real (Metric.ball z (2 * ρ)) ≤ (ENNReal.ofReal (1 / 2)).toReal :=
        ENNReal.toReal_mono (by simp) ((measure_mono (Metric.ball_subset_ball hρδ)).trans (hsmall z).le)
      _ = 1 / 2 := ENNReal.toReal_ofReal (by positivity)
  let Q := max 1 Mdl.CM
  let K := 1 / (4 * Q)
  let R := 9 * |E.C₀| / ρ
  have hQ : 0 < Q := one_pos.trans_le (le_max_left _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  have hexp (a : ℝ) (ha : a < 0) : Tendsto (fun n : ℕ => Real.exp (a * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).2 tendsto_natCast_atTop_atTop)
  have hrM : ∀ᶠ n : ℕ in atTop, Real.exp (-η * n) < Mdl.ρM :=
    (hexp (-η) (neg_lt_zero.mpr hη)).eventually (eventually_lt_nhds Mdl.ρM_pos)
  have herror : ∀ᶠ n : ℕ in atTop, R * Real.exp ((η * ((Mdl.dim : ℝ) + 1) - E.c) * n) < K := by
    apply Tendsto.eventually _ (eventually_lt_nhds hK)
    simpa using tendsto_const_nhds.mul (hexp _ (sub_lt_zero.mpr hrate))
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hrM, herror, eventually_ge_atTop 1] with n hnr hnerror hn S hS
  let r := Real.exp (-η * n)
  have hr : 0 < r := Real.exp_pos _
  obtain ⟨x, hxS, hxball⟩ :=
    exists_ball_centered_in_set_measure_lower E.μ Mdl hS hr (hnr.le.trans Mdl.ρM_le_one)
  refine ⟨x, hxS, ?_⟩
  by_contra! h
  have hupper := ball_mass_of_small_image E Mdl hr hnr.le hρ hρM hn x (hmass _) h
  have hlower : K * r ^ (Mdl.dim + 1) ≤ R * Real.exp (-E.c * n) := by
    calc
      K * r ^ (Mdl.dim + 1) = (r ^ Mdl.dim / (2 * Q) / 2) * r := by
        rw [pow_succ]
        dsimp [K]
        ring
      _ ≤ (E.μ.real (Metric.ball x r) / 2) * r := by
        gcongr
      _ ≤ R * Real.exp (-E.c * n) := (le_div_iff₀ hr).mp hupper
  have hrpow : r ^ (Mdl.dim + 1) = Real.exp (-η * (((Mdl.dim : ℝ) + 1)) * n) := by
    rw [show r = Real.exp (-η * n) from rfl, ← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hproduct : Real.exp ((η * ((Mdl.dim : ℝ) + 1) - E.c) * n) * r ^ (Mdl.dim + 1) =
      Real.exp (-E.c * n) := by
    rw [hrpow, ← Real.exp_add]
    congr 1
    ring
  have hstrict := mul_lt_mul_of_pos_right hnerror (pow_pos hr (Mdl.dim + 1))
  rw [mul_assoc, hproduct] at hstrict
  exact (not_lt_of_ge hlower) hstrict

end RenormalisationCLT
