import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace RenormalisationCLT.CitedProofs

/-- In a real Hilbert space, a decreasing sequence of nonempty closed convex sets contained in a
common ball has nonempty intersection (via the minimal-norm points and the parallelogram law). -/
theorem exists_mem_all_of_antitone_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ℕ → Set E) (hK : Antitone K)
    (hne : ∀ n, (K n).Nonempty) (hcl : ∀ n, IsClosed (K n)) (hcv : ∀ n, Convex ℝ (K n))
    (R : ℝ) (hR : ∀ n, ∀ x ∈ K n, ‖x‖ ≤ R) : ∃ p, ∀ n, p ∈ K n := by
  -- minimal-norm points
  have hmin : ∀ n, ∃ v ∈ K n, ∀ w ∈ K n, ‖v‖ ≤ ‖w‖ := by
    intro n
    obtain ⟨v, hv, hveq⟩ :=
      exists_norm_eq_iInf_of_complete_convex (hne n) (hcl n).isComplete (hcv n) 0
    refine ⟨v, hv, fun w hw => ?_⟩
    have h1 : ‖(0 : E) - v‖ ≤ ‖(0 : E) - w‖ := by
      rw [hveq]
      exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K n)
    simpa using h1
  choose p hpK hpmin using hmin
  set a : ℕ → ℝ := fun n => ‖p n‖ ^ 2 with ha
  have hmono : Monotone a := by
    intro n m hnm
    have := hpmin n (p m) (hK hnm (hpK m))
    simp only [ha]
    gcongr
  have hbdd : BddAbove (Set.range a) := by
    refine ⟨R ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [ha]
    gcongr
    exact hR n _ (hpK n)
  set L := ⨆ n, a n
  have haL : ∀ n, a n ≤ L := fun n => le_ciSup hbdd n
  have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  -- key estimate
  have key : ∀ n m, n ≤ m → dist (p n) (p m) ≤ Real.sqrt (2 * (L - a n)) := by
    intro n m hnm
    have hm : p m ∈ K n := hK hnm (hpK m)
    have hmid : (1 / 2 : ℝ) • p n + (1 / 2 : ℝ) • p m ∈ K n :=
      hcv n (hpK n) hm (by norm_num) (by norm_num) (by norm_num)
    have h1 := hpmin n _ hmid
    have h2 : (1 / 2 : ℝ) • p n + (1 / 2 : ℝ) • p m = (1 / 2 : ℝ) • (p n + p m) := by
      rw [smul_add]
    rw [h2, norm_smul] at h1
    have h3 : 2 * ‖p n‖ ≤ ‖p n + p m‖ := by
      have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [this] at h1; linarith
    have hpar := parallelogram_law_with_norm ℝ (p n) (p m)
    have h4 : (2 * ‖p n‖) ^ 2 ≤ ‖p n + p m‖ ^ 2 := by
      gcongr
    have h5 : ‖p n - p m‖ ^ 2 ≤ 2 * (L - a n) := by
      have := haL m
      simp only [ha] at this ⊢
      nlinarith
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le h5
  have hcauchy : CauchySeq p := by
    refine cauchySeq_of_le_tendsto_0' _ key ?_
    have : Tendsto (fun n => Real.sqrt (2 * (L - a n))) atTop (𝓝 (Real.sqrt (2 * (L - L)))) :=
      ((tendsto_const_nhds.sub hlim).const_mul 2).sqrt
    simpa using this
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨q, fun n => (hcl n).mem_of_tendsto hq ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hK hm (hpK m)

/-- **Theorem 2.7** (Leonov; Dolgopyat–Dong–Kanigowski–Nándori, Prop. 9.1): an `L²` observable
with bounded `L²` Birkhoff sums is an `L²` coboundary. -/
theorem Theorem_2_7_proof.{u} {Y : Type u} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m]
    (F : Y ≃ᵐ Y) (hF : MeasurePreserving F m m) (A : Y → ℝ) (hA : MemLp A 2 m)
    (_hA0 : ∫ y, A y ∂m = 0)
    (hbdd : ∃ C : ℝ, ∀ N : ℕ, ∫ y, (∑ n ∈ Finset.range N, A (F^[n] y)) ^ 2 ∂m ≤ C) :
    ∃ B : Y → ℝ, MemLp B 2 m ∧ A =ᵐ[m] fun y => B (F y) - B y := by
  obtain ⟨C, hC⟩ := hbdd
  let U : (Y →₂[m] ℝ) →L[ℝ] (Y →₂[m] ℝ) :=
    (Lp.compMeasurePreservingₗᵢ ℝ F hF).toContinuousLinearMap
  have hUae : ∀ g : Y →₂[m] ℝ, (U g : Y → ℝ) =ᵐ[m] (g : Y → ℝ) ∘ F := fun g =>
    Lp.coeFn_compMeasurePreserving g hF
  set a : Y →₂[m] ℝ := hA.toLp A with ha_def
  have hpow : ∀ n : ℕ, ((U ^ n) a : Y → ℝ) =ᵐ[m] fun y => A (F^[n] y) := by
    intro n
    induction n with
    | zero => simpa using hA.coeFn_toLp
    | succ n ih =>
      rw [pow_succ']
      change (U ((U ^ n) a) : Y → ℝ) =ᵐ[m] _
      refine (hUae _).trans ?_
      refine (hF.quasiMeasurePreserving.ae_eq_comp ih).trans ?_
      refine Filter.Eventually.of_forall fun y => ?_
      simp [Function.iterate_succ_apply]
  let G : ℕ → ((Y →₂[m] ℝ) →L[ℝ] (Y →₂[m] ℝ)) := fun k => ∑ n ∈ Finset.range k, U ^ n
  let S : ℕ → Y →₂[m] ℝ := fun k => G k a
  have hSae : ∀ k, (S k : Y → ℝ) =ᵐ[m] fun y => ∑ n ∈ Finset.range k, A (F^[n] y) := by
    intro k
    have h1 : S k = ∑ n ∈ Finset.range k, (U ^ n) a := by
      simp [S, G]
    rw [h1]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.2 hpow] with y hy
    exact Finset.sum_congr rfl fun n _ => hy n
  set R : ℝ := Real.sqrt C with hR_def
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hSnorm : ∀ k, ‖S k‖ ≤ R := by
    intro k
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq ?_) (hC k)
    refine integral_congr_ae ?_
    filter_upwards [hSae k] with y hy
    simp [hy, sq]
  let T : (Y →₂[m] ℝ) →L[ℝ] (Y →₂[m] ℝ) := U - 1
  let h : ℕ → Y →₂[m] ℝ := fun N => (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, S (k + 1)
  have hhnorm : ∀ N, ‖h N‖ ≤ R := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [h, hR0]
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      calc ‖h N‖ = (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, S (k + 1)‖ := by
            simp [h, norm_smul]
        _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖S (k + 1)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, R := by
            gcongr with k; exact hSnorm _
        _ = R := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN'.ne', one_mul]
  have hTS : ∀ k, T (S k) = (U ^ k) a - a := by
    intro k
    have : T * G k = U ^ k - 1 := mul_geom_sum U k
    have h2 := congrArg (fun L : (Y →₂[m] ℝ) →L[ℝ] (Y →₂[m] ℝ) => L a) this
    simpa [S] using h2
  have hTsum : ∀ N, T (∑ k ∈ Finset.range N, S (k + 1)) = S (N + 1) - a - (N : ℝ) • a := by
    intro N
    rw [map_sum]
    simp_rw [hTS]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have : S (N + 1) = ∑ k ∈ Finset.range N, (U ^ (k + 1)) a + a := by
      simp [S, G, Finset.sum_range_succ']
    rw [this, Nat.cast_smul_eq_nsmul]
    abel
  have hTh : ∀ N, N ≠ 0 → T (h N) + a = (N : ℝ)⁻¹ • (S (N + 1) - a) := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    simp only [h, map_smul, hTsum]
    rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hN', one_smul]
    abel
  set c : ℝ := R + ‖a‖ with hc_def
  have hc0 : 0 ≤ c := add_nonneg hR0 (norm_nonneg _)
  let K : ℕ → Set (Y →₂[m] ℝ) := fun n =>
    Metric.closedBall 0 R ∩ T ⁻¹' Metric.closedBall (-a) (c * (1 / ((n : ℝ) + 1)))
  have hK : Antitone K := by
    intro n n' hnn'
    refine Set.inter_subset_inter le_rfl (Set.preimage_mono ?_)
    refine Metric.closedBall_subset_closedBall ?_
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
    gcongr
  have hmemK : ∀ n, h (n + 1) ∈ K n := by
    intro n
    refine ⟨by simpa using hhnorm (n + 1), ?_⟩
    show dist (T (h (n + 1))) (-a) ≤ _
    rw [dist_eq_norm, sub_neg_eq_add, hTh (n + 1) (Nat.succ_ne_zero n), norm_smul]
    have h1 : ‖S (n + 1 + 1) - a‖ ≤ c :=
      (norm_sub_le _ _).trans (by simp only [hc_def]; gcongr; exact hSnorm _)
    have h2 : ‖((((n + 1 : ℕ)) : ℝ))⁻¹‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_inv]; push_cast; rw [Real.norm_of_nonneg (by positivity), one_div]
    rw [h2, mul_comm]
    gcongr
  obtain ⟨p, hp⟩ := exists_mem_all_of_antitone_convex K hK (fun n => ⟨_, hmemK n⟩)
    (fun n => Metric.isClosed_closedBall.inter
      (Metric.isClosed_closedBall.preimage T.continuous))
    (fun n => (convex_closedBall _ _).inter
      ((convex_closedBall _ _).linear_preimage T.toLinearMap))
    R (fun n x hx => by simpa using hx.1)
  have hTp : T p + a = 0 := by
    have hle : ∀ n : ℕ, ‖T p + a‖ ≤ c * (1 / ((n : ℝ) + 1)) := by
      intro n
      have := (hp n).2
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at this
      exact this
    have hlim : Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    rw [mul_zero] at hlim
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)
  have ha_eq : a = p - U p := by
    have : U p - p + a = 0 := by simpa [T] using hTp
    rw [← sub_eq_zero]
    rw [← this]; abel
  refine ⟨fun y => -(p : Y → ℝ) y, (Lp.memLp p).neg, ?_⟩
  filter_upwards [hA.coeFn_toLp, Lp.coeFn_sub p (U p), hUae p] with y h1 h2 h3
  rw [← h1, ← ha_def, ha_eq, h2]
  simp only [Pi.sub_apply, h3, Function.comp_apply]
  ring

end RenormalisationCLT.CitedProofs
