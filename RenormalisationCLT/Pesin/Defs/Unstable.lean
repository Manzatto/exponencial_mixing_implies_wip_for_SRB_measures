import RenormalisationCLT.Pesin.Defs.Lyapunov

/-!
# Unstable manifolds (Definition 5.3) and Pesin's theorem (Theorem 5.4)

* `globalUnstable T x` : the global unstable set `W^u(x)` of Definition 5.3,
  `{y ; limsup (1/n) log d(T^{-n}x, T^{-n}y) < 0}`, written without logarithms as
  "`d(T^{-n}x, T^{-n}y) ≤ e^{-c n}` eventually, for some `c > 0`" (equivalent, with the convention
  `log 0 = -∞`; it also gives `x ∈ W^u(x)`).

* `ImmersedLeaf I M β` : an injectively immersed `C^{1+β}` submanifold, presented by a
  parametrisation `param : ℝ^u → M` (`ℝ^u = EuclideanSpace ℝ (Fin u)`) which is `C^{1+β}`,
  injective, and has injective derivative everywhere.  Pesin's theorem asserts that a.e. global
  unstable manifold is such a leaf with `u = dim E^u(x)` (it is the increasing union
  `⋃ₙ Tⁿ W^u_loc(T^{-n} x)` of embedded discs, which is diffeomorphic to `ℝ^u`).
  The intrinsic objects of Definition 5.3 are defined *for the leaf*, i.e. for the immersed
  structure, which is what "intrinsic" means in the paper:
  - `ImmersedLeaf.edist` : the intrinsic (Riemannian) distance: the infimum of the Riemannian
    lengths in `M` of the curves `param ∘ γ`, `γ` a `C¹` path in the parameter space.  This is the
    Riemannian distance of the pulled-back metric, i.e. of `W^u(x)` with its induced metric.
  - `ImmersedLeaf.ball r` : the intrinsic ball `W^u_r(x)` about `x = param 0`.
  - `ImmersedLeaf.volume` : the Riemannian volume `m^u_x`, taken to be the `u`-dimensional
    Hausdorff measure of `M` (for the Riemannian distance) restricted to the leaf.  By the area
    formula this is the Riemannian volume of the leaf up to the constant normalising factor
    of Mathlib's `μH[u]`; only absolute continuity w.r.t. `m^u_x` is used, so this is harmless.
    (The Hausdorff measure is the same for the ambient and the intrinsic distance, since they
    agree to first order.)

* `IsUnstableLeaf T x L` : `L` parametrises `W^u(x)` with `x = L.param 0`.

* Theorem 5.4 is proved as `pesin_unstable` in `Pesin.Unstable.PesinTheorem`.

Why a parametrisation rather than a bare subset: the paper's `W^u_r(x)` and "neighbourhood in the
intrinsic topology" refer to the immersed-submanifold structure, which in pathological cases is
not determined by the subset `W^u(x) ⊆ M` alone.  Carrying the parametrisation makes these notions
exact; Theorem 5.4 then provides the (dynamically canonical) parametrisation.
-/

open Set Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

/-! ## The global unstable set -/

section Global

variable {M : Type*} [MetricSpace M]

/-- **Definition 5.3.**  The global unstable manifold
`W^u(x) = {y ; limsup_{n→∞} (1/n) log d(T^{-n}x, T^{-n}y) < 0}`. -/
def globalUnstable (T : M ≃ₜ M) (x : M) : Set M :=
  {y | ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    dist (T.symm^[n] x) (T.symm^[n] y) ≤ Real.exp (-c * n)}

theorem mem_globalUnstable_self (T : M ≃ₜ M) (x : M) : x ∈ globalUnstable T x :=
  ⟨1, one_pos, Eventually.of_forall fun n => by simp [(Real.exp_pos _).le]⟩

theorem mem_globalUnstable_symm {T : M ≃ₜ M} {x y : M} (h : y ∈ globalUnstable T x) :
    x ∈ globalUnstable T y := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.mono fun n hn => by simpa only [dist_comm] using hn⟩

theorem mem_globalUnstable_trans {T : M ≃ₜ M} {x y z : M}
    (hxy : y ∈ globalUnstable T x) (hyz : z ∈ globalUnstable T y) :
    z ∈ globalUnstable T x := by
  obtain ⟨c, hc, hxy⟩ := hxy
  obtain ⟨d, hd, hyz⟩ := hyz
  let e := min c d / 2
  have he : 0 < e := half_pos (lt_min hc hd)
  have hc' : 2 * e ≤ c := by dsimp [e]; linarith [min_le_left c d]
  have hd' : 2 * e ≤ d := by dsimp [e]; linarith [min_le_right c d]
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ e * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop he).eventually_ge_atTop _
  refine ⟨e, he, ?_⟩
  filter_upwards [hxy, hyz, hlarge] with n hnxy hnyz hn
  have hbound {r : ℝ} (hr : 2 * e ≤ r) :
      Real.exp (-r * (n : ℝ)) ≤ Real.exp (-2 * e * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n : 0 ≤ (n : ℝ))])
  calc
    _ ≤ dist (T.symm^[n] x) (T.symm^[n] y) + dist (T.symm^[n] y) (T.symm^[n] z) :=
      dist_triangle _ _ _
    _ ≤ Real.exp (-2 * e * (n : ℝ)) + Real.exp (-2 * e * (n : ℝ)) :=
      add_le_add (hnxy.trans (hbound hc')) (hnyz.trans (hbound hd'))
    _ = Real.exp (Real.log 2 + -2 * e * (n : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    _ ≤ Real.exp (-e * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- The global unstable set is independent of the choice of base point on it. -/
theorem globalUnstable_eq_of_mem {T : M ≃ₜ M} {x y : M} (hy : y ∈ globalUnstable T x) :
    globalUnstable T y = globalUnstable T x := by
  ext z
  exact ⟨mem_globalUnstable_trans hy, mem_globalUnstable_trans (mem_globalUnstable_symm hy)⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The global unstable relation is Borel. A positive rational contraction rate suffices in its
definition, so the eventual backward estimates give a countable description. -/
theorem measurableSet_globalUnstable (T : M ≃ₜ M) :
    MeasurableSet {p : M × M | p.2 ∈ globalUnstable T p.1} := by
  let R (q : ℚ) (n : ℕ) : Set (M × M) :=
    {p | dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ Real.exp (-(q : ℝ) * n)}
  have hdescr : {p : M × M | p.2 ∈ globalUnstable T p.1} =
      ⋃ (q : {q : ℚ // 0 < q}) (N : ℕ), ⋂ (n : ℕ) (_ : N ≤ n), R q n := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter, R]
    constructor
    · rintro ⟨c, hc, hc'⟩
      obtain ⟨q, hq, hqc⟩ := exists_rat_btwn hc
      obtain ⟨N, hN⟩ := eventually_atTop.1 hc'
      refine ⟨⟨q, by exact_mod_cast hq⟩, N, fun n hn => (hN n hn).trans ?_⟩
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hqc.le) (Nat.cast_nonneg n))
    · rintro ⟨q, N, hN⟩
      exact ⟨q, by exact_mod_cast q.property, eventually_atTop.2 ⟨N, hN⟩⟩
  rw [hdescr]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le
    (((T.symm.continuous.iterate n).measurable.comp measurable_fst).dist
      ((T.symm.continuous.iterate n).measurable.comp measurable_snd)) measurable_const

end Global

/-! ## Injectively immersed leaves and their intrinsic geometry -/

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- An injectively immersed `C^{1+β}` submanifold of `M` of dimension `dim`, given by an injective
`C^{1+β}` immersion `param : ℝ^dim → M`. -/
structure ImmersedLeaf (β : ℝ) where
  /-- the dimension `u` of the leaf -/
  dim : ℕ
  /-- the parametrisation `ℝ^u → M` -/
  param : EuclideanSpace ℝ (Fin dim) → M
  holder : IsC1PlusHolder 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) I β param
  injective : Function.Injective param
  /-- `param` is an immersion: its derivative is injective at every point -/
  immersion : ∀ a, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) I param a)

namespace ImmersedLeaf

variable {I M} {β : ℝ} (L : ImmersedLeaf I M β)

/-- The base point `param 0` of the leaf. -/
def center : M := L.param 0

/-- The intrinsic extended distance between the points `param a` and `param b` of the leaf:
the infimum of the Riemannian lengths `∫ ‖(param ∘ γ)'(t)‖ dt` over `C¹` paths `γ` from `a` to `b`
in the parameter space.  (Same shape as Mathlib's `riemannianEDist`.) -/
def edist (a b : EuclideanSpace ℝ (Fin L.dim)) : ℝ≥0∞ :=
  ⨅ (γ : Path a b) (_ : CMDiff 1 γ), ∫⁻ t, ‖mfderiv% (L.param ∘ γ) t 1‖ₑ

/-- The intrinsic ball `W^u_r(x)` of radius `r` about `x = L.center`. -/
def ball (r : ℝ) : Set M := L.param '' {a | L.edist 0 a < ENNReal.ofReal r}

/-- The closed intrinsic ball, in the parameter space. -/
def closedBallParam (r : ℝ) : Set (EuclideanSpace ℝ (Fin L.dim)) := {a | L.edist 0 a ≤ ENNReal.ofReal r}

theorem ball_mono {r r' : ℝ} (h : r ≤ r') : L.ball r ⊆ L.ball r' :=
  image_mono fun _ ha => lt_of_lt_of_le ha (ENNReal.ofReal_le_ofReal h)

/-- `S` contains a neighbourhood of the centre in the intrinsic topology of the leaf
(equivalently, an intrinsic ball of positive radius, since the intrinsic distance induces the
manifold topology of the parameter space). -/
def IsIntrinsicNhd (S : Set M) : Prop := ∃ r : ℝ, 0 < r ∧ L.ball r ⊆ S

/-- `W^u_r(x)` is an embedded disc: the closed intrinsic ball of radius `r` in the parameter
space is compact and `param` restricted to it is a topological embedding into `M`.
(It is a `C^{1+β}` disc because `param` is a `C^{1+β}` immersion.) -/
def IsEmbeddedDisc (r : ℝ) : Prop :=
  IsCompact (L.closedBallParam r) ∧ Topology.IsEmbedding ((L.closedBallParam r).domRestrict L.param)

variable [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian volume `m^u_x` of the leaf: the `dim`-dimensional Hausdorff measure of `M`
restricted to the leaf. -/
def volume : Measure M := (μH[(L.dim : ℝ)]).restrict (range L.param)

end ImmersedLeaf

/-- `L` is (a parametrisation of) the global unstable manifold of `x`. -/
def IsUnstableLeaf {β : ℝ} (T : M ≃ₜ M) (x : M) (L : ImmersedLeaf I M β) : Prop :=
  L.center = x ∧ range L.param = globalUnstable T x

end RenormalisationCLT.Pesin
