import RenormalisationCLT.Pesin.Regularity.UnstableC1
import RenormalisationCLT.Pesin.Core.LocalUnstable

/-!
# Assembling the global unstable leaf from the local unstable graphs

Let `sys : DominatedSystem U S` be the (cut-off) system of the maps of `T` in Lyapunov charts
along the backward orbit of a point `x`, with an admissible rate `r` (`γ = r.γ > 0`), and let
`Φ n : U × S → X` be the charts at `T^n x` (`Φ n 0 = T^n x`), realising the dynamics on the
`ρ`-ball: `T (Φ n p) = Φ (n+1) (F n p)` for `‖p‖ ≤ ρ`.

The dynamics on the unstable graphs is a global expansion of `U`; its backward iterates
`preIter r k : U → U` (from time `0` to time `-k`) contract at rate `e^{-γ}`.  The global leaf is
parametrised by `U` itself:

  `leafParam u = T^k (Φ (-k) (u_k, ψ_{-k} u_k))`, `u_k = preIter r k u`, any `k` with `‖u_k‖ ≤ ρ`

(independent of `k`).  This is the classical `W^u(x) = ⋃ₖ T^k W^u_loc(T^{-k} x)`, parametrised by
the unstable coordinate at time `0`.

Main results:
* `leafParam_eq_term` : the formula above, for every admissible `k`;
* `leafParam_zero` : `leafParam 0 = Φ 0 0`;
* `leafParam_injective` : injectivity (from injectivity of `T` and of the charts on the ball);
* `range_leafParam` : `range leafParam = ⋃ₖ T^k (Φ (-k) '' localDisc r ρ (-k))`;
* `symm_iterate_leafParam` : the backward orbit of a leaf point, read in the charts;
* `exists_backward_rate` : with tempered Lipschitz bounds on the charts (`ε < γ`), every leaf
  point approaches the base orbit backward exponentially (`range leafParam ⊆ W^u(x)`);
* `dist_symm_iterate_leafParam_le` : the backward contraction (4.2) on the time-0 local disc.
-/

noncomputable section

namespace RenormalisationCLT.PesinUnstable

open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open Set Filter Topology Metric

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace U] [CompleteSpace S]
  {sys : DominatedSystem U S}

/-! ### The backward dynamics on the unstable graphs -/

theorem gpt_zero (r : sys.Rate) (n : ℤ) : gpt r n (0 : U) = 0 := by
  simp [gpt, graphMap_zero]

theorem norm_gpt (r : sys.Rate) (n : ℤ) (u : U) : ‖gpt r n u‖ = ‖u‖ := by
  simpa [gpt_zero] using norm_gpt_sub r n u 0

theorem gpt_injective (r : sys.Rate) (n : ℤ) : Function.Injective (gpt r n : U → U × S) :=
  fun _ _ h => congrArg Prod.fst h

theorem pre_injective (r : sys.Rate) (n : ℤ) : Function.Injective (pre r n : U → U) := by
  intro u u' h
  have := F_gpt_pre r n u
  rw [h, F_gpt_pre r n u'] at this
  exact (gpt_injective r _ this).symm

theorem pre_surjective (r : sys.Rate) (n : ℤ) : Function.Surjective (pre r n : U → U) := by
  intro w
  set P := sys.F n (gpt r n w)
  have hP : P ∈ sys.unstableSet r.γ (n + 1) := sys.F_mem_unstableSet (gpt_mem r n w)
  have hP' : gpt r (n + 1) P.1 = P := Prod.ext rfl ((sys.mem_unstableSet_iff r _ _).1 hP).symm
  refine ⟨P.1, gpt_injective r n (sys.injOn_F_unstableSet r n (gpt_mem r n _) (gpt_mem r n w) ?_)⟩
  rw [F_gpt_pre, hP']

theorem pre_zero (r : sys.Rate) (n : ℤ) : pre r n (0 : U) = 0 := by
  apply gpt_injective r n
  refine sys.injOn_F_unstableSet r n (gpt_mem r n _) (gpt_mem r n 0) ?_
  rw [F_gpt_pre, gpt_zero, gpt_zero, F_zero]

omit [CompleteSpace U] [CompleteSpace S] in
theorem exp_le_lam (r : sys.Rate) : Real.exp r.γ ≤ sys.lam := by
  have := r.gap; rw [lam]; linarith

theorem norm_pre_le (r : sys.Rate) (n : ℤ) (u : U) :
    ‖pre r n u‖ ≤ Real.exp (-r.γ) * ‖u‖ := by
  have h := pre_lip r n u 0
  rw [pre_zero, sub_zero, sub_zero] at h
  have h2 : Real.exp r.γ * ‖pre r n u‖ ≤ ‖u‖ :=
    (mul_le_mul_of_nonneg_right (exp_le_lam r) (norm_nonneg _)).trans h
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h2

/-- Backward iterates of the graph dynamics, from time `0` to time `-k`. -/
def preIter (r : sys.Rate) : ℕ → U → U
  | 0, u => u
  | k + 1, u => pre r (-((k : ℤ) + 1)) (preIter r k u)

@[simp] theorem preIter_zero (r : sys.Rate) (u : U) : preIter r 0 u = u := rfl

theorem preIter_succ (r : sys.Rate) (k : ℕ) (u : U) :
    preIter r (k + 1) u = pre r (-((k : ℤ) + 1)) (preIter r k u) := rfl

theorem F_gpt_preIter (r : sys.Rate) (k : ℕ) (u : U) :
    sys.F (-((k : ℤ) + 1)) (gpt r (-((k : ℤ) + 1)) (preIter r (k + 1) u)) =
      gpt r (-(k : ℤ)) (preIter r k u) := by
  rw [preIter_succ, F_gpt_pre]
  congr 1; ring

theorem norm_preIter_le (r : sys.Rate) (k : ℕ) (u : U) :
    ‖preIter r k u‖ ≤ Real.exp (-(r.γ * k)) * ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [preIter_succ]
    refine (norm_pre_le r _ _).trans ?_
    calc Real.exp (-r.γ) * ‖preIter r k u‖ ≤ Real.exp (-r.γ) * (Real.exp (-(r.γ * k)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

theorem norm_preIter_succ_le (r : sys.Rate) (hγ : 0 ≤ r.γ) (k : ℕ) (u : U) :
    ‖preIter r (k + 1) u‖ ≤ ‖preIter r k u‖ := by
  rw [preIter_succ]
  refine (norm_pre_le r _ _).trans ?_
  have : Real.exp (-r.γ) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (one_mul _).le

theorem norm_preIter_anti (r : sys.Rate) (hγ : 0 ≤ r.γ) (u : U) {k l : ℕ} (hkl : k ≤ l) :
    ‖preIter r l u‖ ≤ ‖preIter r k u‖ := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (norm_preIter_succ_le r hγ l u).trans ih

theorem preIter_add (r : sys.Rate) (k j : ℕ) (u : U) :
    ‖preIter r (k + j) u‖ ≤ Real.exp (-(r.γ * j)) * ‖preIter r k u‖ := by
  -- shifted version of `norm_preIter_le`
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, preIter_succ]
    refine (norm_pre_le r _ _).trans ?_
    calc Real.exp (-r.γ) * ‖preIter r (k + j) u‖ ≤
          Real.exp (-r.γ) * (Real.exp (-(r.γ * j)) * ‖preIter r k u‖) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

theorem preIter_injective (r : sys.Rate) (k : ℕ) : Function.Injective (preIter r k : U → U) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => exact (pre_injective r _).comp ih

theorem preIter_surjective (r : sys.Rate) (k : ℕ) :
    Function.Surjective (preIter r k : U → U) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact (pre_surjective r _).comp ih

theorem preIter_zero_eq (r : sys.Rate) (k : ℕ) : preIter r k (0 : U) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [preIter_succ, ih, pre_zero]

/-! ### The global parametrisation -/

variable {X : Type*}

/-- The candidate `T^k (Φ (-k) (gpt (preIter k u)))`. -/
def term (r : sys.Rate) (T : X ≃ X) (Φ : ℤ → U × S → X) (k : ℕ) (u : U) : X :=
  (⇑T)^[k] (Φ (-(k : ℤ)) (gpt r (-(k : ℤ)) (preIter r k u)))

/-- Realisation hypothesis: the charts conjugate `T` to the system on the `ρ`-ball. -/
def Realizes (_r : sys.Rate) (T : X ≃ X) (Φ : ℤ → U × S → X) (ρ : ℝ) : Prop :=
  ∀ (n : ℤ) (p : U × S), ‖p‖ ≤ ρ → T (Φ n p) = Φ (n + 1) (sys.F n p)

variable {r : sys.Rate} {T : X ≃ X} {Φ : ℤ → U × S → X} {ρ : ℝ}

theorem term_succ (hR : Realizes r T Φ ρ) {k : ℕ} {u : U} (hk : ‖preIter r (k + 1) u‖ ≤ ρ) :
    term r T Φ (k + 1) u = term r T Φ k u := by
  unfold term
  rw [Function.iterate_succ_apply]
  congr 1
  have h := hR (-((k : ℤ) + 1)) (gpt r (-((k : ℤ) + 1)) (preIter r (k + 1) u))
    (by rw [norm_gpt]; exact hk)
  rw [F_gpt_preIter, show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring] at h
  push_cast
  exact h

theorem term_eq_of_le (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) {k l : ℕ} {u : U}
    (hkl : k ≤ l) (hk : ‖preIter r k u‖ ≤ ρ) : term r T Φ l u = term r T Φ k u := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [term_succ hR ((norm_preIter_anti r hγ u (hl.trans (Nat.le_succ l))).trans hk), ih]

theorem exists_preIter_le (hγ : 0 < r.γ) (hρ : 0 < ρ) (u : U) :
    ∃ k : ℕ, ‖preIter r k u‖ ≤ ρ := by
  have ht : Tendsto (fun k : ℕ => Real.exp (-(r.γ * k)) * ‖u‖) atTop (𝓝 (0 * ‖u‖)) := by
    refine Tendsto.mul_const _ ?_
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  rw [zero_mul] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (ge_mem_nhds hρ)).exists
  exact ⟨k, (norm_preIter_le r k u).trans hk⟩

open Classical in
/-- **The global parametrisation of the unstable leaf** by the unstable coordinate at time `0`. -/
def leafParam (r : sys.Rate) (T : X ≃ X) (Φ : ℤ → U × S → X) (ρ : ℝ) (u : U) : X :=
  if h : ∃ k : ℕ, ‖preIter r k u‖ ≤ ρ then term r T Φ (Nat.find h) u else Φ 0 (gpt r 0 u)

theorem leafParam_eq_term (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) {k : ℕ} {u : U}
    (hk : ‖preIter r k u‖ ≤ ρ) : leafParam r T Φ ρ u = term r T Φ k u := by
  classical
  have h : ∃ k : ℕ, ‖preIter r k u‖ ≤ ρ := ⟨k, hk⟩
  rw [leafParam]
  simp only [h, ↓reduceDIte]
  exact (term_eq_of_le hR hγ (Nat.find_min' h hk) (Nat.find_spec h)).symm

theorem leafParam_eq_of_norm_le (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) {u : U}
    (hu : ‖u‖ ≤ ρ) : leafParam r T Φ ρ u = Φ 0 (gpt r 0 u) := by
  rw [leafParam_eq_term hR hγ (k := 0) hu]
  simp [term]

theorem leafParam_zero (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) (hρ : 0 ≤ ρ) :
    leafParam r T Φ ρ 0 = Φ 0 0 := by
  rw [leafParam_eq_of_norm_le hR hγ (by simpa using hρ), gpt_zero]

theorem leafParam_injective (hR : Realizes r T Φ ρ) (hγ : 0 < r.γ) (hρ : 0 < ρ)
    (hinj : ∀ n, InjOn (Φ n) (closedBall 0 ρ)) :
    Function.Injective (leafParam r T Φ ρ) := by
  intro u u' h
  obtain ⟨k, hk⟩ := exists_preIter_le hγ hρ u
  obtain ⟨k', hk'⟩ := exists_preIter_le hγ hρ u'
  set m := max k k'
  have hm : ‖preIter r m u‖ ≤ ρ := (norm_preIter_anti r hγ.le u (le_max_left _ _)).trans hk
  have hm' : ‖preIter r m u'‖ ≤ ρ :=
    (norm_preIter_anti r hγ.le u' (le_max_right _ _)).trans hk'
  rw [leafParam_eq_term hR hγ.le hm, leafParam_eq_term hR hγ.le hm', term, term] at h
  have h1 := (T.injective.iterate m) h
  have h2 := hinj _ (by rw [mem_closedBall, dist_zero_right, norm_gpt]; exact hm)
    (by rw [mem_closedBall, dist_zero_right, norm_gpt]; exact hm') h1
  exact preIter_injective r m (gpt_injective r _ h2)

/-- **The leaf is the union of the forward images of the local unstable discs.** -/
theorem range_leafParam (hR : Realizes r T Φ ρ) (hγ : 0 < r.γ) (hρ : 0 < ρ) :
    range (leafParam r T Φ ρ) =
      ⋃ k : ℕ, (⇑T)^[k] '' (Φ (-(k : ℤ)) '' DominatedSystem.localDisc r ρ (-(k : ℤ))) := by
  ext y
  simp only [mem_range, mem_iUnion, mem_image]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := exists_preIter_le hγ hρ u
    refine ⟨k, Φ (-(k : ℤ)) (gpt r (-(k : ℤ)) (preIter r k u)),
      ⟨gpt r (-(k : ℤ)) (preIter r k u), ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [leafParam_eq_term hR hγ.le hk]; rfl
  · rintro ⟨k, z, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := preIter_surjective r k p.1
    refine ⟨u, ?_⟩
    rw [leafParam_eq_term hR hγ.le (k := k) (by rw [hu]; exact hp1), term, hu]
    congr 2
    exact Prod.ext rfl hp2.symm

/-- The backward orbit of a leaf point, read in the charts. -/
theorem symm_iterate_leafParam (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) {k : ℕ} {u : U}
    (hk : ‖preIter r k u‖ ≤ ρ) (j : ℕ) :
    (⇑T.symm)^[k + j] (leafParam r T Φ ρ u) =
      Φ (-((k + j : ℕ) : ℤ)) (gpt r (-((k + j : ℕ) : ℤ)) (preIter r (k + j) u)) := by
  rw [leafParam_eq_term hR hγ ((norm_preIter_anti r hγ u (Nat.le_add_right k j)).trans hk), term]
  exact T.left_inv.iterate (k + j) _


theorem symm_iterate_center (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) (hρ : 0 ≤ ρ) (i : ℕ) :
    (⇑T.symm)^[i] (Φ 0 0) = Φ (-(i : ℤ)) 0 := by
  have h := symm_iterate_leafParam hR hγ (k := 0) (u := 0) (by simpa using hρ) i
  rw [leafParam_zero hR hγ hρ, zero_add, preIter_zero_eq, gpt_zero] at h
  exact h

/-! ### Backward exponential approach (metric part) -/

section Metric

variable [PseudoMetricSpace X]

/-- Tempered Lipschitz bound of the charts at the backward base points. -/
def TemperedLip (Φ : ℤ → U × S → X) (ρ K ε : ℝ) : Prop :=
  ∀ (i : ℕ) (p : U × S), ‖p‖ ≤ ρ →
    dist (Φ (-(i : ℤ)) 0) (Φ (-(i : ℤ)) p) ≤ K * Real.exp (ε * i) * ‖p‖

theorem dist_symm_iterate_le (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) (hρ : 0 ≤ ρ) {K ε : ℝ}
    (hK : 0 ≤ K) (hlip : TemperedLip Φ ρ K ε) {k : ℕ} {u : U} (hk : ‖preIter r k u‖ ≤ ρ)
    (j : ℕ) :
    dist ((⇑T.symm)^[k + j] (Φ 0 0)) ((⇑T.symm)^[k + j] (leafParam r T Φ ρ u)) ≤
      K * Real.exp (ε * (k + j : ℕ)) * (Real.exp (-(r.γ * j)) * ‖preIter r k u‖) := by
  rw [symm_iterate_center hR hγ hρ, symm_iterate_leafParam hR hγ hk]
  have hp : ‖gpt r (-((k + j : ℕ) : ℤ)) (preIter r (k + j) u)‖ ≤
      Real.exp (-(r.γ * j)) * ‖preIter r k u‖ := by
    rw [norm_gpt]; exact preIter_add r k j u
  have hp' : ‖gpt r (-((k + j : ℕ) : ℤ)) (preIter r (k + j) u)‖ ≤ ρ := by
    rw [norm_gpt]; exact (norm_preIter_anti r hγ u (Nat.le_add_right k j)).trans hk
  exact (hlip (k + j) _ hp').trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hK (Real.exp_pos _).le))

/-- **Backward contraction (4.2) on the time-`0` local disc.** -/
theorem dist_symm_iterate_leafParam_le (hR : Realizes r T Φ ρ) (hγ : 0 ≤ r.γ) (hρ : 0 ≤ ρ)
    {K ε : ℝ} (hK : 0 ≤ K) (hlip : TemperedLip Φ ρ K ε) {u : U} (hu : ‖u‖ ≤ ρ) (i : ℕ) :
    dist ((⇑T.symm)^[i] (Φ 0 0)) ((⇑T.symm)^[i] (leafParam r T Φ ρ u)) ≤
      K * Real.exp (-((r.γ - ε) * i)) * ‖u‖ := by
  have h := dist_symm_iterate_le hR hγ hρ hK hlip (k := 0) (u := u) hu i
  rw [zero_add, preIter_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc K, mul_assoc K, ← mul_assoc (Real.exp _), ← Real.exp_add]
  ring_nf

theorem eventually_mul_exp_le {C g : ℝ} (hg : 0 < g) :
    ∀ᶠ i : ℕ in atTop, C * Real.exp (-(g * i)) ≤ Real.exp (-(g / 2 * i)) := by
  have ht : Tendsto (fun i : ℕ => Real.exp (g / 2 * i)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  filter_upwards [ht.eventually_ge_atTop C] with i hi
  have e : Real.exp (-(g / 2 * i)) = Real.exp (g / 2 * i) * Real.exp (-(g * i)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

/-- **Every leaf point approaches the base orbit exponentially in the past**, i.e.
`range leafParam ⊆ W^u(Φ 0 0)` (Definition 5.3), provided the tempering rate `ε` of the charts
is below the rate `γ`. -/
theorem exists_backward_rate (hR : Realizes r T Φ ρ) (hγ : 0 < r.γ) (hρ : 0 < ρ) {K ε : ℝ}
    (hK : 0 ≤ K) (hε : ε < r.γ) (hlip : TemperedLip Φ ρ K ε) (u : U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      dist ((⇑T.symm)^[i] (Φ 0 0)) ((⇑T.symm)^[i] (leafParam r T Φ ρ u)) ≤
        Real.exp (-c * i) := by
  obtain ⟨k, hk⟩ := exists_preIter_le hγ hρ u
  set g := r.γ - ε with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  refine ⟨g / 2, by positivity, ?_⟩
  filter_upwards [eventually_mul_exp_le (C := K * Real.exp (r.γ * k) * ρ) hg0,
    eventually_ge_atTop k] with i hi hik
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
  refine (dist_symm_iterate_le hR hγ.le hρ.le hK hlip hk j).trans ?_
  refine le_trans ?_ (hi.trans (le_of_eq (by ring_nf)))
  have hpre : K * Real.exp (ε * (k + j : ℕ)) * (Real.exp (-(r.γ * j)) * ‖preIter r k u‖) ≤
      K * Real.exp (ε * (k + j : ℕ)) * (Real.exp (-(r.γ * j)) * ρ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)
      (mul_nonneg hK (Real.exp_pos _).le)
  refine hpre.trans (le_of_eq ?_)
  have e : Real.exp (ε * (k + j : ℕ)) * Real.exp (-(r.γ * j)) =
      Real.exp (r.γ * k) * Real.exp (-(g * (k + j : ℕ))) := by
    rw [← Real.exp_add, ← Real.exp_add, hg]; push_cast; ring_nf
  calc K * Real.exp (ε * (k + j : ℕ)) * (Real.exp (-(r.γ * j)) * ρ)
      = K * (Real.exp (ε * (k + j : ℕ)) * Real.exp (-(r.γ * j))) * ρ := by ring
    _ = _ := by rw [e]; ring

end Metric

end RenormalisationCLT.PesinUnstable
