import RenormalisationCLT.Pesin.Unstable.LeafAssembly

/-! Assembly of an unstable leaf when the chart radii vary along the orbit. -/

open Set Filter Metric Topology

noncomputable section

namespace RenormalisationCLT.PesinUnstable

open PesinCore DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  {sys : DominatedSystem U S} {r : sys.Rate}
  {X : Type*} {T : X ≃ X} {Φ : ℤ → U × S → X} {ρ : ℕ → ℝ}

/-- The charts along the backward orbit represent the dynamics on balls
with the indicated radii. -/
def RealizesOnBackwardRadii (_r : sys.Rate) (T : X ≃ X) (Φ : ℤ → U × S → X)
    (ρ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ p : U × S, ‖p‖ < ρ (k + 1) →
    T (Φ (-((k : ℤ) + 1)) p) = Φ (-(k : ℤ)) (sys.F (-((k : ℤ) + 1)) p)

private theorem term_succ_on_radius (hR : RealizesOnBackwardRadii r T Φ ρ) {k : ℕ} {u : U}
    (hk : ‖preIter r (k + 1) u‖ < ρ (k + 1)) :
    term r T Φ (k + 1) u = term r T Φ k u := by
  unfold term
  rw [Function.iterate_succ_apply]
  congr 1
  have h := hR k (gpt r (-((k : ℤ) + 1)) (preIter r (k + 1) u)) (by rw [norm_gpt]; exact hk)
  rw [F_gpt_preIter] at h
  push_cast
  exact h

variable {η : ℝ} (hs : ∀ k, Real.exp (-η) * ρ k ≤ ρ (k + 1))

include hs in
private theorem preIter_lt_radius_persists (hη : η ≤ r.γ) {u : U} {k l : ℕ}
    (hkl : k ≤ l) (hk : ‖preIter r k u‖ < ρ k) : ‖preIter r l u‖ < ρ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact hk
  | succ l _ ih =>
    rw [preIter_succ]
    exact (norm_pre_le r _ _).trans_lt
      (((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hη)) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left ih (Real.exp_pos _))).trans_le (hs l))

include hs in
theorem exists_preIter_lt_radius_from (hη : η < r.γ) (hρ : 0 < ρ 0) (u : U) (N : ℕ) :
    ∃ k ≥ N, ‖preIter r k u‖ < ρ k := by
  have hLower (k : ℕ) : Real.exp (-(η * k)) * ρ 0 ≤ ρ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, neg_add, Real.exp_add, mul_comm _ (Real.exp (-η)), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (hs k)
  have hg : 0 < r.γ - η := sub_pos.mpr hη
  have hLim : Tendsto (fun k : ℕ => Real.exp (-((r.γ - η) * k)) * ‖u‖) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hg)).mul_const ‖u‖
    simpa only [Function.comp_apply, zero_mul] using h
  have hev : ∀ᶠ k : ℕ in atTop, Real.exp (-((r.γ - η) * k)) * ‖u‖ < ρ 0 :=
    hLim.eventually (Iio_mem_nhds hρ)
  obtain ⟨k, hk, hN⟩ := (hev.and (eventually_ge_atTop N)).exists
  refine ⟨k, hN, (norm_preIter_le r k u).trans_lt ?_⟩
  have h := mul_lt_mul_of_pos_left hk (Real.exp_pos (-(η * k)))
  have heq : Real.exp (-(η * k)) * (Real.exp (-((r.γ - η) * k)) * ‖u‖) =
      Real.exp (-(r.γ * k)) * ‖u‖ := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq] at h
  exact h.trans_le (hLower k)

open Classical in
/-- Parametrize the union of the unstable plaques with varying radii by the
unstable coordinate at time zero. -/
def leafParamOnRadii (r : sys.Rate) (T : X ≃ X) (Φ : ℤ → U × S → X)
    (ρ : ℕ → ℝ) (u : U) : X :=
  if h : ∃ k, ‖preIter r k u‖ < ρ k then term r T Φ (Nat.find h) u else Φ 0 (gpt r 0 u)

include hs

theorem leafParamOnRadii_eq_term (hR : RealizesOnBackwardRadii r T Φ ρ)
    (hη : η ≤ r.γ) {k : ℕ} {u : U} (hk : ‖preIter r k u‖ < ρ k) :
    leafParamOnRadii r T Φ ρ u = term r T Φ k u := by
  classical
  have h : ∃ k, ‖preIter r k u‖ < ρ k := ⟨k, hk⟩
  rw [leafParamOnRadii, dite_eq_left h]
  have hstable : ∀ l ≥ Nat.find h, term r T Φ l u = term r T Φ (Nat.find h) u := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      rw [term_succ_on_radius hR (preIter_lt_radius_persists hs hη (hl.trans l.le_succ)
        (Nat.find_spec h)), ih]
  exact (hstable k (Nat.find_min' h hk)).symm

omit hs in
/-- Finite backward segments in graph coordinates are continuous. -/
theorem continuous_preIter (r : sys.Rate) (k : ℕ) : Continuous (preIter r k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact (continuous_pre r (-((k : ℤ) + 1))).comp ih

/-- Near a point with an admissible backward segment, a single term gives
the leaf parametrisation throughout a neighbourhood. -/
theorem leafParamOnRadii_eventuallyEq_term (hR : RealizesOnBackwardRadii r T Φ ρ)
    (hη : η ≤ r.γ) {k : ℕ} {u : U} (hk : ‖preIter r k u‖ < ρ k) :
    leafParamOnRadii r T Φ ρ =ᶠ[𝓝 u] term r T Φ k := by
  have hnear : ∀ᶠ u' in 𝓝 u, ‖preIter r k u'‖ < ρ k :=
    ((continuous_preIter r k).norm.continuousAt).eventually_lt_const hk
  exact hnear.mono (fun _ hv => leafParamOnRadii_eq_term hs hR hη hv)

theorem leafParamOnRadii_zero (hR : RealizesOnBackwardRadii r T Φ ρ) (hη : η ≤ r.γ) (hρ : 0 < ρ 0) :
    leafParamOnRadii r T Φ ρ 0 = Φ 0 0 := by
  rw [leafParamOnRadii_eq_term hs hR hη (k := 0) (by simpa using hρ)]
  simp [term, gpt_zero]

theorem leafParamOnRadii_injective (hR : RealizesOnBackwardRadii r T Φ ρ) (hη : η < r.γ)
    (hρ : 0 < ρ 0) (hinj : ∀ k : ℕ, InjOn (Φ (-(k : ℤ))) (ball 0 (ρ k))) :
    Function.Injective (leafParamOnRadii r T Φ ρ) := by
  intro u v h
  obtain ⟨n, _, hn⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
  obtain ⟨k, hk, hv⟩ := exists_preIter_lt_radius_from hs hη hρ v n
  have hu := preIter_lt_radius_persists hs hη.le hk hn
  rw [leafParamOnRadii_eq_term hs hR hη.le hu, leafParamOnRadii_eq_term hs hR hη.le hv, term, term] at h
  have h' := T.injective.iterate k h
  have hu' : gpt r (-(k : ℤ)) (preIter r k u) ∈ ball 0 (ρ k) := by
    rwa [mem_ball_zero_iff, norm_gpt]
  have hv' : gpt r (-(k : ℤ)) (preIter r k v) ∈ ball 0 (ρ k) := by
    rwa [mem_ball_zero_iff, norm_gpt]
  exact preIter_injective r k (gpt_injective r _ (hinj k hu' hv' h'))

theorem range_leafParamOnRadii (hR : RealizesOnBackwardRadii r T Φ ρ) (hη : η < r.γ) (hρ : 0 < ρ 0) :
    range (leafParamOnRadii r T Φ ρ) =
      ⋃ k : ℕ, (⇑T)^[k] '' (Φ (-(k : ℤ)) '' {p | p ∈ sys.unstableSet r.γ (-(k : ℤ)) ∧ ‖p‖ < ρ k}) := by
  ext y
  simp only [mem_range, mem_iUnion, mem_image]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
    refine ⟨k, Φ (-(k : ℤ)) (gpt r (-(k : ℤ)) (preIter r k u)),
      ⟨_, ⟨gpt_mem r _ _, by rwa [norm_gpt]⟩, rfl⟩, ?_⟩
    rw [leafParamOnRadii_eq_term hs hR hη.le hk]
    rfl
  · rintro ⟨k, _, ⟨p, ⟨hu, hp⟩, rfl⟩, rfl⟩
    obtain ⟨u, hu'⟩ := preIter_surjective r k p.1
    have heq : gpt r (-(k : ℤ)) p.1 = p := Prod.ext rfl ((sys.mem_unstableSet_iff r _ _).mp hu).symm
    have hnorm : ‖preIter r k u‖ < ρ k := by rwa [hu', ← norm_gpt r (-(k : ℤ)), heq]
    refine ⟨u, ?_⟩
    rw [leafParamOnRadii_eq_term hs hR hη.le hnorm, term, hu', heq]

/-- Once a backward orbit has entered a local plaque, all earlier points
are given by the graph coordinates in the corresponding charts. -/
theorem symm_iterate_leafParamOnRadii (hR : RealizesOnBackwardRadii r T Φ ρ)
    (hη : η ≤ r.γ) {u : U} {k i : ℕ} (hk : ‖preIter r k u‖ < ρ k) (hki : k ≤ i) :
    (⇑T.symm)^[i] (leafParamOnRadii r T Φ ρ u) =
      Φ (-(i : ℤ)) (gpt r (-(i : ℤ)) (preIter r i u)) := by
  rw [leafParamOnRadii_eq_term hs hR hη (preIter_lt_radius_persists hs hη hki hk), term]
  exact T.left_inv.iterate i _

section Metric

variable [PseudoMetricSpace X]

/-- A tempered bound on local chart distortion gives exponential backward
decay after a point first belongs to a local plaque. -/
theorem dist_symm_iterate_leafParamOnRadii_le (hR : RealizesOnBackwardRadii r T Φ ρ)
    (hη : η ≤ r.γ) (hρ : 0 < ρ 0) {K ε : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ i : ℕ, ∀ p : U × S, ‖p‖ < ρ i →
      dist (Φ (-(i : ℤ)) 0) (Φ (-(i : ℤ)) p) ≤ K * Real.exp (ε * i) * ‖p‖)
    {u : U} {k i : ℕ} (hk : ‖preIter r k u‖ < ρ k) (hki : k ≤ i) :
    dist ((⇑T.symm)^[i] (Φ 0 0)) ((⇑T.symm)^[i] (leafParamOnRadii r T Φ ρ u)) ≤
      K * ‖u‖ * Real.exp (-((r.γ - ε) * i)) := by
  have hc := symm_iterate_leafParamOnRadii hs hR hη (u := 0) (k := 0) (i := i)
    (by simp [hρ]) (Nat.zero_le _)
  rw [leafParamOnRadii_zero hs hR hη hρ, preIter_zero_eq, gpt_zero] at hc
  rw [hc, symm_iterate_leafParamOnRadii hs hR hη hk hki]
  have hp : ‖gpt r (-(i : ℤ)) (preIter r i u)‖ < ρ i := by
    rw [norm_gpt]
    exact preIter_lt_radius_persists hs hη hki hk
  calc
    _ ≤ K * Real.exp (ε * i) * ‖gpt r (-(i : ℤ)) (preIter r i u)‖ := hlip i _ hp
    _ ≤ K * Real.exp (ε * i) * (Real.exp (-(r.γ * i)) * ‖u‖) := by
      rw [norm_gpt]
      exact mul_le_mul_of_nonneg_left (norm_preIter_le r i u) (mul_nonneg hK (Real.exp_pos _).le)
    _ = K * ‖u‖ * Real.exp (-((r.γ - ε) * i)) := by
      rw [show -((r.γ - ε) * (i : ℝ)) = ε * i + -(r.γ * i) by ring, Real.exp_add]
      ring

end Metric

end RenormalisationCLT.PesinUnstable
