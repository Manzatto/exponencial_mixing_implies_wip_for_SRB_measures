import RenormalisationCLT.Pesin.Regularity.GraphTransform
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# `C¹` and `C^{1+β}` regularity of the unstable graphs

Let `sys : DominatedSystem U S` (with `U` finite dimensional, `U`, `S` complete) and
`r : sys.Rate`.  Put `λ = e^a - δ` (`sys.lam`) and `θ = (e^b + 2δ)/λ` (`sys.theta`).

* `hasFDerivAt_graphMap`: if every `h n` is differentiable and `θ < 1`
  (i.e. `e^b + 3δ < e^a`), then each unstable graph `graphMap r n` is differentiable, and its
  derivative at `u` is the limit of the tangent planes `plane r N n u` obtained by pushing the
  horizontal plane `U × {0}` forward `N` times by the linearised maps along the backward orbit:
  `‖D(graphMap r n)(u) - plane r N n u‖ ≤ θ^N`.
* `norm_fderiv_graphMap_le`: `‖D(graphMap r n)(u)‖ ≤ 1`.
* `contDiff_graphMap`: if every `h n` is `C¹` and `θ < 1`, then every `graphMap r n` is `C¹`.
* `holder_fderiv_graphMap`: if moreover `‖Dh n p - Dh n q‖ ≤ H ‖p - q‖^β` (uniformly in `n`)
  and the bunching condition `θ < λ^β` holds, then
  `‖D(graphMap r n)(u) - D(graphMap r n)(u')‖ ≤ K ‖u - u'‖^β` with
  `K = 2H / (λ (λ^β - θ))` independent of `n`.
* `exists_holder_fderiv_graphMap`: without any bunching assumption (only `θ < 1`), for
  `β > 0` there is `β' ∈ (0, β]` and `K` with `D(graphMap r n)` uniformly `β'`-Hölder.

Proof: the fibre contraction / graph transform argument.  The planes `plane r N n u` are
defined by `plane 0 = 0`, `plane (N+1) n u = Γ_{n-1}(Dh(z₁), plane N (n-1) u₁)` where
`z₁ = (u₁, ψ_{n-1} u₁)` is the preimage on the unstable graph.  An error-propagation
estimate along the backward orbit (`approx_graphMap`) shows that `plane N n u` is a
`θ^N`-approximate derivative; an abstract lemma (`hasFDerivAt_of_approx`) turns this into
differentiability.  Continuity/Hölder continuity follow from the Lipschitz dependence of the
graph transform on `(Dh, L)` by the usual telescoping estimate.
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal
open Filter Topology Metric

/-- **Approximate derivatives.**  If for every `N` the linear map `L N` is an
`ε N`-approximate derivative of `f` at `x` and `ε N → 0`, then `f` is differentiable at `x`
and its derivative is `ε N`-close to `L N`. -/
theorem hasFDerivAt_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x : E} (L : ℕ → E →L[ℝ] F) (ε : ℕ → ℝ) (hε0 : ∀ N, 0 ≤ ε N)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ N, ∀ η : ℝ, 0 < η → ∀ᶠ v in 𝓝 (0 : E),
      ‖f (x + v) - f x - L N v‖ ≤ (ε N + η) * ‖v‖) :
    ∃ L' : E →L[ℝ] F, HasFDerivAt f L' x ∧ ∀ N, ‖L' - L N‖ ≤ ε N := by
  have hdiff : ∀ N M, ‖L N - L M‖ ≤ ε N + ε M := by
    intro N M
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((h N (η / 4) (by positivity)).and (h M (η / 4) (by positivity)))
    have : ‖L N - L M‖ ≤ ε N + ε M + η / 2 := by
      refine ContinuousLinearMap.opNorm_le_of_ball hρ
        (by linarith [hε0 N, hε0 M]) fun v hv => ?_
      obtain ⟨a1, a2⟩ := hball v hv
      have e : (L N - L M) v = (f (x + v) - f x - L M v) - (f (x + v) - f x - L N v) := by
        simp only [sub_apply]; abel
      rw [e]
      calc _ ≤ ‖f (x + v) - f x - L M v‖ + ‖f (x + v) - f x - L N v‖ := norm_sub_le _ _
        _ ≤ (ε M + η / 4) * ‖v‖ + (ε N + η / 4) * ‖v‖ := add_le_add a2 a1
        _ = _ := by ring
    linarith
  have hcauchy : CauchySeq L := by
    rw [Metric.cauchySeq_iff']
    intro e he
    obtain ⟨N0, hN0⟩ := (eventually_atTop.1
      (hε.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < e / 2))))
    refine ⟨N0, fun n hn => ?_⟩
    rw [dist_eq_norm]
    linarith [hdiff n N0, hN0 n hn, hN0 N0 le_rfl]
  obtain ⟨L', hL'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbound : ∀ N, ‖L' - L N‖ ≤ ε N := by
    intro N
    have t : Tendsto (fun M => ‖L M - L N‖) atTop (𝓝 ‖L' - L N‖) := (hL'.sub_const _).norm
    have t2 : Tendsto (fun M => ε M + ε N) atTop (𝓝 (0 + ε N)) := hε.add_const _
    rw [zero_add] at t2
    exact le_of_tendsto_of_tendsto' t t2 fun M => hdiff M N
  refine ⟨L', ?_, hbound⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := (hε.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 3))).exists
  filter_upwards [h N (c / 3) (by positivity)] with v hv
  have e : f (x + v) - f x - L' v = (f (x + v) - f x - L N v) - (L' - L N) v := by
    simp only [sub_apply]; abel
  rw [e]
  have h2 : ‖(L' - L N) v‖ ≤ ε N * ‖v‖ :=
    ((L' - L N).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound N) (norm_nonneg _))
  calc _ ≤ ‖f (x + v) - f x - L N v‖ + ‖(L' - L N) v‖ := norm_sub_le _ _
    _ ≤ (ε N + c / 3) * ‖v‖ + ε N * ‖v‖ := add_le_add hv h2
    _ ≤ c * ‖v‖ := by nlinarith [norm_nonneg v]

/-- A map whose increments are controlled by those of continuous maps is continuous. -/
theorem continuous_of_norm_sub_le {X E F G : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {g : X → E} {f₁ : X → F} {f₂ : X → G} (α β : ℝ) (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂)
    (h : ∀ x y, ‖g y - g x‖ ≤ α * ‖f₁ y - f₁ x‖ + β * ‖f₂ y - f₂ x‖) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have t1 : Tendsto (fun y => ‖f₁ y - f₁ x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hf₁.tendsto x).sub_const (f₁ x)).norm
  have t2 : Tendsto (fun y => ‖f₂ y - f₂ x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hf₂.tendsto x).sub_const (f₂ x)).norm
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => h x y)
    (by simpa using (t1.const_mul α).add (t2.const_mul β))

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace U] [CompleteSpace S]
  {sys : DominatedSystem U S}

/-! ### The graph points and the backward step on the unstable graphs -/

/-- The point of the unstable graph at time `n` over `u`. -/
def gpt (r : sys.Rate) (n : ℤ) (u : U) : U × S := (u, graphMap r n u)

/-- The `U`-coordinate of the unique preimage in `W n` of the graph point `gpt r (n+1) u`. -/
def pre (r : sys.Rate) (n : ℤ) (u : U) : U :=
  (Classical.choose (sys.exists_preimage (sys.mem_unstableSet_graph r (n + 1) u))).1

theorem gpt_mem (r : sys.Rate) (n : ℤ) (u : U) : gpt r n u ∈ sys.unstableSet r.γ n :=
  sys.mem_unstableSet_graph r n u

theorem F_gpt_pre (r : sys.Rate) (n : ℤ) (u : U) :
    sys.F n (gpt r n (pre r n u)) = gpt r (n + 1) u := by
  obtain ⟨hmem, hF⟩ :=
    Classical.choose_spec (sys.exists_preimage (sys.mem_unstableSet_graph r (n + 1) u))
  have h2 := (sys.mem_unstableSet_iff r n _).1 hmem
  have e : gpt r n (pre r n u) =
      Classical.choose (sys.exists_preimage (sys.mem_unstableSet_graph r (n + 1) u)) :=
    Prod.ext rfl h2.symm
  rw [e, hF]; rfl

theorem F_gpt_pre' (r : sys.Rate) (n : ℤ) (u : U) :
    sys.F (n - 1) (gpt r (n - 1) (pre r (n - 1) u)) = gpt r n u := by
  have := F_gpt_pre r (n - 1) u
  rwa [sub_add_cancel] at this

theorem norm_gpt_sub (r : sys.Rate) (n : ℤ) (w w' : U) :
    ‖gpt r n w - gpt r n w'‖ = ‖w - w'‖ :=
  sys.norm_sub_eq_fst r (gpt_mem r n w) (gpt_mem r n w')

theorem pre_lip (r : sys.Rate) (n : ℤ) (u u' : U) :
    sys.lam * ‖pre r n u - pre r n u'‖ ≤ ‖u - u'‖ := by
  have h := sys.step_expansion r (gpt_mem r n (pre r n u)) (gpt_mem r n (pre r n u'))
  rwa [F_gpt_pre, F_gpt_pre, norm_gpt_sub, norm_gpt_sub] at h

theorem norm_pre_sub_le (r : sys.Rate) (n : ℤ) (u u' : U) :
    ‖pre r n u - pre r n u'‖ ≤ ‖u - u'‖ / sys.lam := by
  have hpos : 0 < sys.lam := r.pos
  rw [le_div_iff₀ hpos, mul_comm]; exact pre_lip r n u u'

theorem continuous_gpt (r : sys.Rate) (n : ℤ) : Continuous (gpt (sys := sys) r n) :=
  continuous_id.prodMk (graphMap_lipschitz r n).continuous

theorem continuous_pre (r : sys.Rate) (n : ℤ) : Continuous (pre (sys := sys) r n) :=
  continuous_of_norm_sub_le (f₁ := id) (f₂ := id) (1 / sys.lam) 0 continuous_id continuous_id
    fun x y => by
      simp only [id, zero_mul, add_zero]
      rw [one_div_mul_eq_div]; exact norm_pre_sub_le r n y x

/-! ### The linearised maps -/

omit [CompleteSpace U] [CompleteSpace S] in
theorem F_eq (m : ℤ) : sys.F m = fun p => sys.J m p + sys.h m p := rfl

omit [CompleteSpace U] [CompleteSpace S] in
theorem hasFDerivAt_F {m : ℤ} {p : U × S} (hd : DifferentiableAt ℝ (sys.h m) p) :
    HasFDerivAt (sys.F m) (sys.J m + fderiv ℝ (sys.h m) p) p := by
  rw [F_eq]; exact (sys.J m).hasFDerivAt.add hd.hasFDerivAt

omit [CompleteSpace U] [CompleteSpace S] in
theorem norm_fderiv_h_le (m : ℤ) (p : U × S) : ‖fderiv ℝ (sys.h m) p‖ ≤ sys.δ :=
  norm_fderiv_le_of_lipschitz ℝ (sys.h_lip m)

/-- The approximate tangent planes: `plane r N n u` is the image of the horizontal plane
`U × {0}` at the point `N` steps back along the backward orbit of `gpt r n u`, pushed
forward `N` times by the linearised maps. -/
def plane (r : sys.Rate) : ℕ → ℤ → U → (U →L[ℝ] S)
  | 0, _, _ => 0
  | N + 1, n, u => sys.graphTransform (n - 1)
      (fderiv ℝ (sys.h (n - 1)) (gpt r (n - 1) (pre r (n - 1) u)))
      (plane r N (n - 1) (pre r (n - 1) u))

variable [FiniteDimensional ℝ U]

theorem norm_plane_le (r : sys.Rate) (N : ℕ) : ∀ n u, ‖plane r N n u‖ ≤ 1 := by
  induction N with
  | zero => intro n u; simp [plane]
  | succ N ih =>
    intro n u
    exact norm_graphTransform_le r (norm_fderiv_h_le _ _) (ih _ _)

omit [CompleteSpace U] [CompleteSpace S] [FiniteDimensional ℝ U] in
/-- The spectral condition `θ < 1` is `e^b + 3δ < e^a`. -/
theorem theta_lt_one (r : sys.Rate) (h : Real.exp sys.b + 3 * sys.δ < Real.exp sys.a) :
    sys.theta < 1 := by
  have hpos : 0 < sys.lam := r.pos
  rw [theta, div_lt_one hpos, lam]; linarith

omit [CompleteSpace U] [CompleteSpace S] [FiniteDimensional ℝ U] in
theorem theta_nonneg (r : sys.Rate) : 0 ≤ sys.theta := by
  have := r.pos; rw [theta]; exact div_nonneg (by positivity) this.le

/-- **Main estimate.** `plane r N n u` is a `θ^N`-approximate derivative of `graphMap r n`
at `u`. -/
theorem approx_graphMap (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta ≤ 1) (N : ℕ) :
    ∀ (n : ℤ) (u : U) (η : ℝ), 0 < η → ∀ᶠ v in 𝓝 (0 : U),
      ‖graphMap r n (u + v) - graphMap r n u - plane r N n u v‖ ≤
        (sys.theta ^ N + η) * ‖v‖ := by
  have hpos : 0 < sys.lam := r.pos
  have hθ0 := theta_nonneg r
  induction N with
  | zero =>
    intro n u η hη
    refine Filter.Eventually.of_forall fun v => ?_
    simp only [plane, zero_apply, sub_zero, pow_zero]
    have := (graphMap_lipschitz r n).dist_le_mul (u + v) u
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, NNReal.coe_one, one_mul] at this
    nlinarith [norm_nonneg v]
  | succ N ih =>
    intro n u η hη
    set m := n - 1 with hm
    set u₁ := pre r m u with hu₁
    set p := gpt r m u₁ with hp
    set D := fderiv ℝ (sys.h m) p with hD
    set T := sys.J m + D with hT
    set vv : U → U := fun v => pre r m (u + v) - u₁ with hvv_def
    have hvv : ∀ v, ‖vv v‖ ≤ ‖v‖ / sys.lam := fun v => by
      have := norm_pre_sub_le r m (u + v) u
      rwa [add_sub_cancel_left] at this
    have tvv : Tendsto vv (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm hvv ?_
      simpa using (continuous_norm.div_const sys.lam).tendsto (0 : U)
    set q : U → U × S := fun v => gpt r m (u₁ + vv v) with hq_def
    have hq : ∀ v, sys.F m (q v) = gpt r n (u + v) := fun v => by
      simp only [q, vv, add_sub_cancel]
      exact F_gpt_pre' r n (u + v)
    have hpF : sys.F m p = gpt r n u := F_gpt_pre' r n u
    have hqn : ∀ v, ‖q v - p‖ = ‖vv v‖ := fun v => by
      rw [hq_def, hp, norm_gpt_sub, add_sub_cancel_left]
    have tq : Tendsto q (𝓝 0) (𝓝 p) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [hqn]
      simpa using tvv.norm
    have hTd : HasFDerivAt (sys.F m) T p := hasFDerivAt_F ((hd m) p)
    have e2 := tq.eventually (hTd.isLittleO.def (by positivity : 0 < η * sys.lam / 4))
    have e3 := tvv.eventually (ih m u₁ (η / 2) (by positivity))
    filter_upwards [e2, e3] with v h2 h3
    -- notation
    set d := q v - p with hd_def
    set ρ := sys.F m (q v) - sys.F m p - T d with hρ
    set Γ := plane r (N + 1) n u with hΓ
    have hΓ' : Γ = sys.graphTransform m D (plane r N m u₁) := rfl
    have hL : ‖plane r N m u₁‖ ≤ 1 := norm_plane_le r N m u₁
    have hDn : ‖D‖ ≤ sys.δ := norm_fderiv_h_le _ _
    have hΓn : ‖Γ‖ ≤ 1 := by rw [hΓ']; exact norm_graphTransform_le r hDn hL
    have hsplit : gpt r n (u + v) - gpt r n u = T d + ρ := by
      rw [← hq, ← hpF, hρ]; abel
    have hfst : (gpt r n (u + v) - gpt r n u).1 = v := by simp [gpt]
    have hsnd : (gpt r n (u + v) - gpt r n u).2 = graphMap r n (u + v) - graphMap r n u := by
      simp [gpt]
    have key : graphMap r n (u + v) - graphMap r n u - Γ v =
        ((T d).2 - Γ (T d).1) + (ρ.2 - Γ ρ.1) := by
      have e : graphMap r n (u + v) - graphMap r n u - Γ v =
          (gpt r n (u + v) - gpt r n u).2 - Γ (gpt r n (u + v) - gpt r n u).1 := by
        rw [hsnd, hfst]
      rw [e, hsplit, Prod.snd_add, Prod.fst_add, map_add]; abel
    rw [key]
    have herr := err_graphTransform (n := m) r hDn hL d
    rw [← hΓ'] at herr
    have hd1 : d.1 = vv v := by simp [d, q, p, gpt]
    have hd2 : d.2 = graphMap r m (u₁ + vv v) - graphMap r m u₁ := by simp [d, q, p, gpt]
    rw [hd1, hd2] at herr
    have hρn : ‖ρ.2 - Γ ρ.1‖ ≤ 2 * ‖ρ‖ := by
      have : ‖Γ ρ.1‖ ≤ ‖ρ‖ :=
        calc ‖Γ ρ.1‖ ≤ ‖Γ‖ * ‖ρ.1‖ := Γ.le_opNorm _
          _ ≤ 1 * ‖ρ‖ := mul_le_mul hΓn (norm_fst_le _) (norm_nonneg _) zero_le_one
          _ = ‖ρ‖ := one_mul _
      linarith [norm_sub_le ρ.2 (Γ ρ.1), norm_snd_le ρ]
    have h2' : ‖ρ‖ ≤ η * sys.lam / 4 * ‖vv v‖ := by
      rw [hd_def, hqn] at h2; exact h2
    set w := ‖vv v‖ with hw
    have hw0 : 0 ≤ w := norm_nonneg _
    have hwv : sys.lam * w ≤ ‖v‖ := by
      have := hvv v; rw [le_div_iff₀ hpos] at this; linarith
    have hc : Real.exp sys.b + 2 * sys.δ = sys.theta * sys.lam := by
      rw [theta]; field_simp
    rw [hc] at herr
    have hA : sys.theta * sys.lam * ((sys.theta ^ N + η / 2) * w) ≤
        sys.theta * (sys.theta ^ N + η / 2) * ‖v‖ := by
      have : sys.theta * (sys.theta ^ N + η / 2) * (sys.lam * w) ≤
          sys.theta * (sys.theta ^ N + η / 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_left hwv (by positivity)
      linarith
    have hB : 2 * (η * sys.lam / 4 * w) ≤ η / 2 * ‖v‖ := by nlinarith
    have hC : sys.theta * (η / 2) ≤ η / 2 := by nlinarith
    calc _ ≤ ‖(T d).2 - Γ (T d).1‖ + ‖ρ.2 - Γ ρ.1‖ := norm_add_le _ _
      _ ≤ sys.theta * sys.lam * ((sys.theta ^ N + η / 2) * w) + 2 * (η * sys.lam / 4 * w) := by
          gcongr
          · exact herr.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          · exact hρn.trans (by linarith)
      _ ≤ sys.theta * (sys.theta ^ N + η / 2) * ‖v‖ + η / 2 * ‖v‖ := add_le_add hA hB
      _ ≤ (sys.theta ^ (N + 1) + η) * ‖v‖ := by
          rw [pow_succ]; nlinarith [norm_nonneg v]

/-- **Differentiability of the unstable graphs.** -/
theorem hasFDerivAt_graphMap (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta < 1) (n : ℤ) (u : U) :
    ∃ L : U →L[ℝ] S, HasFDerivAt (graphMap r n) L u ∧
      ∀ N, ‖L - plane r N n u‖ ≤ sys.theta ^ N :=
  hasFDerivAt_of_approx (fun N => plane r N n u) (fun N => sys.theta ^ N)
    (fun N => pow_nonneg (theta_nonneg r) N)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (theta_nonneg r) hθ)
    fun N η hη => approx_graphMap r hd hθ.le N n u η hη

theorem differentiable_graphMap (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta < 1) (n : ℤ) : Differentiable ℝ (graphMap r n) := fun u =>
  (hasFDerivAt_graphMap r hd hθ n u).choose_spec.1.differentiableAt

theorem norm_fderiv_graphMap_sub_plane (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta < 1) (n : ℤ) (u : U) (N : ℕ) :
    ‖fderiv ℝ (graphMap r n) u - plane r N n u‖ ≤ sys.theta ^ N := by
  obtain ⟨L, hL, hN⟩ := hasFDerivAt_graphMap r hd hθ n u
  rw [hL.fderiv]; exact hN N

omit [FiniteDimensional ℝ U] in
/-- The derivative of an unstable graph has norm `≤ 1`. -/
theorem norm_fderiv_graphMap_le (r : sys.Rate) (n : ℤ) (u : U) :
    ‖fderiv ℝ (graphMap r n) u‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (graphMap_lipschitz r n) (x₀ := u)

/-! ### `C¹` regularity -/

theorem continuous_plane (r : sys.Rate) (hc : ∀ n, Continuous (fderiv ℝ (sys.h n))) (N : ℕ) :
    ∀ n, Continuous (plane r N n) := by
  induction N with
  | zero => intro n; simpa [plane] using continuous_const
  | succ N ih =>
    intro n
    refine continuous_of_norm_sub_le
      (f₁ := fun u => fderiv ℝ (sys.h (n - 1)) (gpt r (n - 1) (pre r (n - 1) u)))
      (f₂ := fun u => plane r N (n - 1) (pre r (n - 1) u)) (2 / sys.lam) sys.theta
      ((hc _).comp ((continuous_gpt r _).comp (continuous_pre r _)))
      ((ih _).comp (continuous_pre r _)) fun x y => ?_
    exact norm_graphTransform_sub r (norm_fderiv_h_le _ _) (norm_fderiv_h_le _ _)
      (norm_plane_le r _ _ _) (norm_plane_le r _ _ _)

/-- **`C¹` regularity of the unstable graphs.** If every `h n` is `C¹` and
`θ = (e^b + 2δ)/(e^a - δ) < 1`, every unstable graph `graphMap r n` is `C¹`. -/
theorem contDiff_graphMap (r : sys.Rate) (hC1 : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) (n : ℤ) : ContDiff ℝ 1 (graphMap r n) := by
  have hd : ∀ n, Differentiable ℝ (sys.h n) := fun n => (contDiff_one_iff_fderiv.1 (hC1 n)).1
  have hc : ∀ n, Continuous (fderiv ℝ (sys.h n)) := fun n =>
    (contDiff_one_iff_fderiv.1 (hC1 n)).2
  refine contDiff_one_iff_fderiv.2 ⟨differentiable_graphMap r hd hθ n, ?_⟩
  have hU : TendstoUniformly (fun N => plane r N n) (fderiv ℝ (graphMap r n)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (theta_nonneg r) hθ).eventually
      (gt_mem_nhds hε)] with N hN u
    rw [dist_eq_norm]
    exact (norm_fderiv_graphMap_sub_plane r hd hθ n u N).trans_lt hN
  exact hU.continuous (Frequently.of_forall fun N => continuous_plane r hc N n)

/-! ### Hölder continuity of the derivative -/

theorem holder_plane (r : sys.Rate) {H β : ℝ} (hH0 : 0 ≤ H) (hβ : 0 ≤ β)
    (hH : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H * ‖p - q‖ ^ β)
    (hbunch : sys.theta < sys.lam ^ β) (N : ℕ) :
    ∀ n u u', ‖plane r N n u - plane r N n u'‖ ≤
      2 * H / (sys.lam * (sys.lam ^ β - sys.theta)) * ‖u - u'‖ ^ β := by
  have hpos : 0 < sys.lam := r.pos
  have hθ0 := theta_nonneg r
  have hg : 0 < sys.lam ^ β - sys.theta := sub_pos.2 hbunch
  have hlb : 0 < sys.lam ^ β := Real.rpow_pos_of_pos hpos β
  set K := 2 * H / (sys.lam * (sys.lam ^ β - sys.theta)) with hK
  have hK0 : 0 ≤ K := by positivity
  induction N with
  | zero => intro n u u'; simp only [plane, sub_self, norm_zero]; positivity
  | succ N ih =>
    intro n u u'
    set m := n - 1
    have h1 := norm_graphTransform_sub (n := m) r (norm_fderiv_h_le m (gpt r m (pre r m u)))
      (norm_fderiv_h_le m (gpt r m (pre r m u'))) (norm_plane_le r N m (pre r m u))
      (norm_plane_le r N m (pre r m u'))
    have h2 := hH m (gpt r m (pre r m u)) (gpt r m (pre r m u'))
    rw [norm_gpt_sub] at h2
    have h3 := ih m (pre r m u) (pre r m u')
    have h4 : ‖pre r m u - pre r m u'‖ ^ β ≤ ‖u - u'‖ ^ β / sys.lam ^ β := by
      rw [← Real.div_rpow (norm_nonneg _) hpos.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_pre_sub_le r m u u') hβ
    set x := ‖u - u'‖ ^ β
    set y := ‖pre r m u - pre r m u'‖ ^ β
    have hy0 : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
    have hKeq : 2 / sys.lam * H + sys.theta * K = K * sys.lam ^ β := by
      rw [hK]; field_simp; ring
    show ‖sys.graphTransform m _ _ - sys.graphTransform m _ _‖ ≤ K * x
    calc _ ≤ 2 / sys.lam * ‖fderiv ℝ (sys.h m) (gpt r m (pre r m u)) -
            fderiv ℝ (sys.h m) (gpt r m (pre r m u'))‖ +
          sys.theta * ‖plane r N m (pre r m u) - plane r N m (pre r m u')‖ := h1
      _ ≤ 2 / sys.lam * (H * y) + sys.theta * (K * y) := by gcongr
      _ = (2 / sys.lam * H + sys.theta * K) * y := by ring
      _ ≤ (2 / sys.lam * H + sys.theta * K) * (x / sys.lam ^ β) := by
          gcongr
      _ = K * x := by rw [hKeq]; field_simp

/-- **`C^{1+β}` regularity of the unstable graphs.** Assume every `h n` is differentiable,
`θ = (e^b + 2δ)/(e^a - δ) < 1`, the derivatives `D h n` are `β`-Hölder with a uniform
constant `H`, and the bunching condition `θ < λ^β` (`λ = e^a - δ`) holds, i.e.
`e^b + 2δ < (e^a - δ)^{1+β}`.  Then `D (graphMap r n)` is `β`-Hölder with the constant
`K = 2H / (λ (λ^β - θ))`, uniform in `n`. -/
theorem holder_fderiv_graphMap (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta < 1) {H β : ℝ} (hH0 : 0 ≤ H) (hβ : 0 ≤ β)
    (hH : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H * ‖p - q‖ ^ β)
    (hbunch : sys.theta < sys.lam ^ β) (n : ℤ) (u u' : U) :
    ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) u'‖ ≤
      2 * H / (sys.lam * (sys.lam ^ β - sys.theta)) * ‖u - u'‖ ^ β := by
  set K := 2 * H / (sys.lam * (sys.lam ^ β - sys.theta))
  have hb : ∀ N : ℕ, ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) u'‖ ≤
      K * ‖u - u'‖ ^ β + 2 * sys.theta ^ N := by
    intro N
    have h1 := norm_fderiv_graphMap_sub_plane r hd hθ n u N
    have h2 := norm_fderiv_graphMap_sub_plane r hd hθ n u' N
    have h3 := holder_plane r hH0 hβ hH hbunch N n u u'
    have e : fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) u' =
        (fderiv ℝ (graphMap r n) u - plane r N n u) + (plane r N n u - plane r N n u') -
          (fderiv ℝ (graphMap r n) u' - plane r N n u') := by abel
    rw [e]
    calc _ ≤ ‖(fderiv ℝ (graphMap r n) u - plane r N n u) + (plane r N n u - plane r N n u')‖ +
          ‖fderiv ℝ (graphMap r n) u' - plane r N n u'‖ := norm_sub_le _ _
      _ ≤ ‖fderiv ℝ (graphMap r n) u - plane r N n u‖ + ‖plane r N n u - plane r N n u'‖ +
          ‖fderiv ℝ (graphMap r n) u' - plane r N n u'‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have t : Tendsto (fun N : ℕ => K * ‖u - u'‖ ^ β + 2 * sys.theta ^ N) atTop
      (𝓝 (K * ‖u - u'‖ ^ β + 2 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (theta_nonneg r) hθ).const_mul 2).const_add _
  rw [mul_zero, add_zero] at t
  exact ge_of_tendsto' t hb

/-- **`C^{1+β'}` regularity without bunching.** If every `h n` is differentiable with
`β`-Hölder derivative (`β > 0`, uniform constant `H`) and `θ < 1`, there are `β' ∈ (0, β]`
and `K ≥ 0` such that every `D (graphMap r n)` is `β'`-Hölder with constant `K`. -/
theorem exists_holder_fderiv_graphMap (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta < 1) {H β : ℝ} (hH0 : 0 ≤ H) (hβ : 0 < β)
    (hH : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H * ‖p - q‖ ^ β) :
    ∃ β' K : ℝ, 0 < β' ∧ β' ≤ β ∧ 0 ≤ K ∧ ∀ n u u',
      ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) u'‖ ≤ K * ‖u - u'‖ ^ β' := by
  have hpos : 0 < sys.lam := r.pos
  have hθ0 := theta_nonneg r
  have hc : ContinuousAt (fun t : ℝ => sys.lam ^ t) 0 := Real.continuousAt_const_rpow hpos.ne'
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), sys.theta < sys.lam ^ t :=
    hc.eventually (lt_mem_nhds (by simp only [Real.rpow_zero]; exact hθ))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set β' := min β (ε / 2) with hβ'
  have hβ'0 : 0 < β' := lt_min hβ (by positivity)
  have hβ'β : β' ≤ β := min_le_left _ _
  have hbunch : sys.theta < sys.lam ^ β' := by
    refine hball β' ?_
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ'0]
    exact (min_le_right _ _).trans_lt (by linarith)
  set H' := max H (2 * (sys.δ : ℝ)) with hH'def
  have hH'0 : 0 ≤ H' := hH0.trans (le_max_left _ _)
  have hH' : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H' * ‖p - q‖ ^ β' := by
    intro n p q
    rcases le_or_gt ‖p - q‖ 1 with hx | hx
    · calc _ ≤ H * ‖p - q‖ ^ β := hH n p q
        _ ≤ H' * ‖p - q‖ ^ β' :=
          mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hx hβ'0.le hβ'β)
            (Real.rpow_nonneg (norm_nonneg _) _) hH'0
    · have h1 : 1 ≤ ‖p - q‖ ^ β' := Real.one_le_rpow hx.le hβ'0.le
      have hp1 : ‖fderiv ℝ (sys.h n) p‖ ≤ sys.δ := norm_fderiv_h_le n p
      have hq1 : ‖fderiv ℝ (sys.h n) q‖ ≤ sys.δ := norm_fderiv_h_le n q
      calc _ ≤ ‖fderiv ℝ (sys.h n) p‖ + ‖fderiv ℝ (sys.h n) q‖ := norm_sub_le _ _
        _ ≤ 2 * (sys.δ : ℝ) := by linarith
        _ ≤ H' * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H' * ‖p - q‖ ^ β' := mul_le_mul_of_nonneg_left h1 hH'0
  refine ⟨β', 2 * H' / (sys.lam * (sys.lam ^ β' - sys.theta)), hβ'0, hβ'β, ?_,
    fun n u u' => holder_fderiv_graphMap r hd hθ hH'0 hβ'0.le hH' hbunch n u u'⟩
  exact div_nonneg (by positivity) (mul_nonneg hpos.le (sub_pos.2 hbunch).le)

end DominatedSystem
end RenormalisationCLT.PesinCore
