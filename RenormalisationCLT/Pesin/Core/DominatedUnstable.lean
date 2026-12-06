import RenormalisationCLT.Pesin.Core.LeanShared.HyperbolicBackwardGraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unstable graphs for nonautonomous perturbations of dominated linear maps

This is the core analytic step of Pesin's unstable manifold theorem, in Lyapunov
charts.  We are given, for every time `n : ℤ`,

* a linear isomorphism `A n : U ≃L[ℝ] U` with `‖(A n)⁻¹‖ ≤ e^{-a}`,
* a linear map `B n : S →L[ℝ] S` with `‖B n‖ ≤ e^{b}`,
* a `δ`-Lipschitz map `h n : U × S → U × S` with `h n 0 = 0`,

and put `F n (u, s) = (A n u, B n s) + h n (u, s)` (a map from the fibre at time `n`
to the fibre at time `n + 1`).  Only a *dominated* splitting is assumed: `b < a`,
and `b` (and even `a`) may be nonnegative/nonpositive, so zero Lyapunov exponents are
allowed.  `U × S` carries the max norm.

Fix a rate `γ` with `e^b + δ < e^γ` and `e^{γ - a} + δ e^{-γ} < 1` (possible as soon
as `b < a` and `δ` is small, see `exists_rate`).  The *unstable set* at time `n` is
the set of points admitting a backward orbit `z` (`F (n-k-1) (z (k+1)) = z k`) with
`‖z k‖ ≤ C e^{-γ k}`.  We prove:

* `mem_unstableSet_iff`: the unstable set at time `n` is the graph of an explicit map
  `graphMap n : U → S` (existence and uniqueness, Lyapunov–Perron);
* `graphMap_lipschitz`: `graphMap n` is `1`-Lipschitz; `graphMap_zero`: it vanishes at `0`;
* `image_F_unstableSet`: `F n (W n) = W (n+1)` and `injOn_F_unstableSet`;
* `backward_contraction`: two backward orbits in the unstable sets approach each other
  at rate `(e^a - δ)⁻¹ < e^{-γ}`;
* `exists_unstable_graphs`: packaged statement.

The existence part reduces, by the exponential rescaling `w k = e^{γ k} z k`, to the
uniformly hyperbolic Lyapunov–Perron theorem copied in `LeanShared/HyperbolicBackwardGraph`.
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal BoundedContinuousFunction
open Filter Topology

/-- A nonautonomous sequence of Lipschitz perturbations of linear maps with a dominated
splitting `U × S`. -/
structure DominatedSystem (U S : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup S] [NormedSpace ℝ S] where
  A : ℤ → U ≃L[ℝ] U
  B : ℤ → S →L[ℝ] S
  h : ℤ → U × S → U × S
  a : ℝ
  b : ℝ
  δ : ℝ≥0
  inv_bound : ∀ n, ‖((A n).symm : U →L[ℝ] U)‖ ≤ Real.exp (-a)
  B_bound : ∀ n, ‖B n‖ ≤ Real.exp b
  h_lip : ∀ n, LipschitzWith δ (h n)
  h_zero : ∀ n, h n 0 = 0

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] (sys : DominatedSystem U S)

/-- The map from time `n` to time `n + 1`. -/
def F (n : ℤ) (p : U × S) : U × S :=
  (sys.A n p.1 + (sys.h n p).1, sys.B n p.2 + (sys.h n p).2)

theorem F_zero (n : ℤ) : sys.F n 0 = 0 := by
  simp [F, sys.h_zero]

/-- `z` is a backward orbit ending at time `n`: `z k` lives at time `n - k`. -/
def IsBackwardOrbit (n : ℤ) (z : ℕ → U × S) : Prop :=
  ∀ k : ℕ, sys.F (n - k - 1) (z (k + 1)) = z k

/-- Backward growth bound `‖z k‖ ≤ C e^{-γ k}`. -/
def GrowthBounded (γ : ℝ) (z : ℕ → U × S) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, ‖z k‖ ≤ C * Real.exp (-(γ * k))

/-- The (global) unstable set at time `n` for the rate `γ`. -/
def unstableSet (γ : ℝ) (n : ℤ) : Set (U × S) :=
  {p | ∃ z : ℕ → U × S, z 0 = p ∧ sys.IsBackwardOrbit n z ∧ GrowthBounded γ z}

/-! ### Elementary estimates -/

theorem norm_A_ge (n : ℤ) (x : U) : Real.exp sys.a * ‖x‖ ≤ ‖sys.A n x‖ := by
  have h1 : ‖x‖ ≤ Real.exp (-sys.a) * ‖sys.A n x‖ := by
    calc ‖x‖ = ‖((sys.A n).symm : U →L[ℝ] U) (sys.A n x)‖ := by simp
      _ ≤ ‖((sys.A n).symm : U →L[ℝ] U)‖ * ‖sys.A n x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (sys.inv_bound n) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos sys.a).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2

theorem norm_B_le (n : ℤ) (x : S) : ‖sys.B n x‖ ≤ Real.exp sys.b * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (sys.B_bound n) (norm_nonneg _))

theorem norm_h_sub (n : ℤ) (p q : U × S) : ‖sys.h n p - sys.h n q‖ ≤ sys.δ * ‖p - q‖ := by
  simpa only [dist_eq_norm] using (sys.h_lip n).dist_le_mul p q

/-- Unstable component of a difference of images. -/
theorem fst_F_sub (n : ℤ) (p q : U × S) :
    Real.exp sys.a * ‖p.1 - q.1‖ - sys.δ * ‖p - q‖ ≤ ‖(sys.F n p).1 - (sys.F n q).1‖ := by
  have e : (sys.F n p).1 - (sys.F n q).1 =
      sys.A n (p.1 - q.1) + ((sys.h n p).1 - (sys.h n q).1) := by
    simp only [F, map_sub]; abel
  rw [e]
  have h1 := sys.norm_A_ge n (p.1 - q.1)
  have h2 : ‖(sys.h n p).1 - (sys.h n q).1‖ ≤ sys.δ * ‖p - q‖ :=
    (norm_fst_le (sys.h n p - sys.h n q)).trans (sys.norm_h_sub n p q)
  have h3 := norm_sub_norm_le (sys.A n (p.1 - q.1)) (-((sys.h n p).1 - (sys.h n q).1))
  rw [sub_neg_eq_add, norm_neg] at h3
  linarith

/-- Stable component of a difference of images. -/
theorem snd_F_sub (n : ℤ) (p q : U × S) :
    ‖(sys.F n p).2 - (sys.F n q).2‖ ≤ Real.exp sys.b * ‖p.2 - q.2‖ + sys.δ * ‖p - q‖ := by
  have e : (sys.F n p).2 - (sys.F n q).2 =
      sys.B n (p.2 - q.2) + ((sys.h n p).2 - (sys.h n q).2) := by
    simp only [F, map_sub]; abel
  rw [e]
  have h2 : ‖(sys.h n p).2 - (sys.h n q).2‖ ≤ sys.δ * ‖p - q‖ :=
    (norm_snd_le (sys.h n p - sys.h n q)).trans (sys.norm_h_sub n p q)
  exact (norm_add_le _ _).trans (add_le_add (sys.norm_B_le n _) h2)


/-! ### Admissible rates and the exponential rescaling -/

/-- An admissible rate `γ` (strictly between the stable and unstable rates, with
room for the perturbation). -/
structure Rate where
  γ : ℝ
  stable : Real.exp sys.b + sys.δ < Real.exp γ
  unstable : Real.exp (γ - sys.a) + sys.δ * Real.exp (-γ) < 1

variable {sys}

/-- Rescaled expanding block `e^{-γ} A m`. -/
def scaledA (γ : ℝ) (m : ℤ) : U ≃L[ℝ] U :=
  ContinuousLinearEquiv.equivOfInverse (Real.exp (-γ) • (sys.A m : U →L[ℝ] U))
    (Real.exp γ • ((sys.A m).symm : U →L[ℝ] U))
    (fun x => by simp [smul_smul, ← Real.exp_add])
    (fun x => by simp [smul_smul, ← Real.exp_add])

/-- Rescaled nonlinearity at backward step `k` from time `n`. -/
def scaledH (γ : ℝ) (n : ℤ) (k : ℕ) (w : U × S) : U × S :=
  Real.exp (γ * k) • sys.h (n - k - 1) (Real.exp (-(γ * (k + 1))) • w)

theorem scaledH_lipschitz (γ : ℝ) (n : ℤ) (k : ℕ) :
    LipschitzWith (Real.toNNReal (Real.exp (-γ) * sys.δ)) (scaledH (sys := sys) γ n k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le sys.δ.coe_nonneg)]
  simp only [scaledH, dist_smul₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have := (sys.h_lip (n - k - 1)).dist_le_mul (Real.exp (-(γ * (k + 1))) • x)
    (Real.exp (-(γ * (k + 1))) • y)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have e : Real.exp (-γ) = Real.exp (γ * k) * Real.exp (-(γ * (k + 1))) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (γ * k) * dist (sys.h (n - k - 1) (Real.exp (-(γ * (k + 1))) • x))
        (sys.h (n - k - 1) (Real.exp (-(γ * (k + 1))) • y))
      ≤ Real.exp (γ * k) * (sys.δ * (Real.exp (-(γ * (k + 1))) * dist x y)) :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = Real.exp (-γ) * sys.δ * dist x y := by rw [e]; ring

/-- The contraction constant of the rescaled hyperbolic system. -/
def kRate (γ : ℝ) : ℝ≥0 := Real.toNNReal (max (Real.exp (γ - sys.a)) (Real.exp (sys.b - γ)))

theorem kRate_small (r : sys.Rate) :
    kRate (sys := sys) r.γ + Real.toNNReal (Real.exp (-r.γ) * sys.δ) < 1 := by
  have h1 : 0 ≤ max (Real.exp (r.γ - sys.a)) (Real.exp (sys.b - r.γ)) :=
    (Real.exp_pos _).le.trans (le_max_left _ _)
  have h2 : 0 ≤ Real.exp (-r.γ) * sys.δ := mul_nonneg (Real.exp_pos _).le sys.δ.coe_nonneg
  rw [kRate, ← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ h1,
    Real.coe_toNNReal _ h2, NNReal.coe_one]
  have hu := r.unstable
  have hs : Real.exp (sys.b - r.γ) + Real.exp (-r.γ) * sys.δ < 1 := by
    have := mul_lt_mul_of_pos_right r.stable (Real.exp_pos (-r.γ))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, ← Real.exp_add] at this
    rw [sub_eq_add_neg, mul_comm]; exact this
  have : max (Real.exp (r.γ - sys.a)) (Real.exp (sys.b - r.γ)) < 1 - Real.exp (-r.γ) * sys.δ :=
    max_lt (by linarith) (by linarith)
  linarith

/-- The rescaled (uniformly hyperbolic) backward system seen from time `n`. -/
def rescaled (r : sys.Rate) (n : ℤ) : HyperbolicBackwardGraph.Data U S where
  expanding k := scaledA (sys := sys) r.γ (n - k - 1)
  contracting k := Real.exp (-r.γ) • sys.B (n - k - 1)
  nonlinear := scaledH (sys := sys) r.γ n
  k := kRate (sys := sys) r.γ
  δ := Real.toNNReal (Real.exp (-r.γ) * sys.δ)
  small := kRate_small r
  inverse_bound k := by
    show LipschitzWith _ (⇑(Real.exp r.γ • ((sys.A (n - k - 1)).symm : U →L[ℝ] U)))
    refine (ContinuousLinearMap.lipschitzWith _).weaken ?_
    rw [kRate, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ ((Real.exp_pos _).le.trans (le_max_left _ _))]
    refine le_trans ?_ (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show r.γ - sys.a = r.γ + -sys.a by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (sys.inv_bound _) (Real.exp_pos _).le
  stable_bound k := by
    refine (ContinuousLinearMap.lipschitzWith _).weaken ?_
    rw [kRate, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ ((Real.exp_pos _).le.trans (le_max_left _ _))]
    refine le_trans ?_ (le_max_right _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show sys.b - r.γ = -r.γ + sys.b by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (sys.B_bound _) (Real.exp_pos _).le
  nonlinear_bound := scaledH_lipschitz r.γ n
  zero_bound := 0
  nonlinear_zero k := by simp [scaledH, sys.h_zero]

theorem rescaled_forward (r : sys.Rate) (n : ℤ) (k : ℕ) (v : U × S) :
    (rescaled r n).forward k v =
      Real.exp (r.γ * k) • sys.F (n - k - 1) (Real.exp (-(r.γ * (k + 1))) • v) := by
  have e : Real.exp (-r.γ) = Real.exp (r.γ * k) * Real.exp (-(r.γ * (k + 1))) := by
    rw [← Real.exp_add]; ring_nf
  apply Prod.ext <;>
    simp [HyperbolicBackwardGraph.Data.forward, rescaled, scaledA, scaledH, F, smul_add,
      smul_smul, e]


theorem rescaled_step_iff (r : sys.Rate) (n : ℤ) (k : ℕ) (z : ℕ → U × S) :
    (rescaled r n).forward k (Real.exp (r.γ * ((k + 1 : ℕ) : ℝ)) • z (k + 1)) =
        Real.exp (r.γ * k) • z k ↔ sys.F (n - k - 1) (z (k + 1)) = z k := by
  rw [rescaled_forward, smul_smul, ← Real.exp_add]
  push_cast
  rw [show -(r.γ * (k + 1)) + r.γ * (k + 1) = 0 by ring, Real.exp_zero, one_smul]
  exact (smul_right_injective _ (Real.exp_pos _).ne').eq_iff


/-! ### Orbit-level lemmas (no completeness needed) -/

theorem Rate.gap (r : sys.Rate) : Real.exp r.γ + sys.δ ≤ Real.exp sys.a := by
  have hu := r.unstable
  have hx : 0 < Real.exp r.γ := Real.exp_pos _
  have hy : 0 < Real.exp sys.a := Real.exp_pos _
  rw [Real.exp_sub, Real.exp_neg] at hu
  set x := Real.exp r.γ
  set y := Real.exp sys.a
  have h1 : x / y * (x * y) = x * x := by field_simp
  have h2 : (sys.δ : ℝ) * x⁻¹ * (x * y) = sys.δ * y := by field_simp
  have h3 := mul_lt_mul_of_pos_right hu (mul_pos hx hy)
  rw [add_mul, h1, h2, one_mul] at h3
  by_contra hcon
  push Not at hcon
  nlinarith [sq_nonneg (y - x), mul_lt_mul_of_pos_right hcon hy]

theorem Rate.gap' (r : sys.Rate) : Real.exp sys.b + sys.δ < Real.exp sys.a - sys.δ := by
  linarith [r.gap, r.stable]

theorem Rate.pos (r : sys.Rate) : 0 < Real.exp sys.a - sys.δ := by
  linarith [r.gap, Real.exp_pos r.γ]

theorem zero_mem_unstableSet (γ : ℝ) (n : ℤ) : (0 : U × S) ∈ sys.unstableSet γ n :=
  ⟨fun _ => 0, rfl, fun k => sys.F_zero _, 0, fun k => by simp⟩

theorem IsBackwardOrbit.shift {n : ℤ} {z : ℕ → U × S} (hz : sys.IsBackwardOrbit n z)
    (j : ℕ) : sys.IsBackwardOrbit (n - j) (fun k => z (k + j)) := by
  intro k
  have := hz (k + j)
  rw [show k + j + 1 = k + 1 + j by ring] at this
  convert this using 2
  push_cast; ring

omit [NormedSpace ℝ U] [NormedSpace ℝ S] in
theorem GrowthBounded.shift {γ : ℝ} {z : ℕ → U × S} (hz : GrowthBounded γ z) (j : ℕ) :
    GrowthBounded γ (fun k => z (k + j)) := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C * Real.exp (-(γ * j)), fun k => ?_⟩
  calc ‖z (k + j)‖ ≤ C * Real.exp (-(γ * ((k + j : ℕ) : ℝ))) := hC _
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- Every point of a backward orbit with the growth bound lies in the unstable set of
its own time. -/
theorem orbit_mem_unstableSet {γ : ℝ} {n : ℤ} {z : ℕ → U × S}
    (hz : sys.IsBackwardOrbit n z) (hg : GrowthBounded γ z) (j : ℕ) :
    z j ∈ sys.unstableSet γ (n - j) :=
  ⟨fun k => z (k + j), by simp, hz.shift j, hg.shift j⟩

/-- Prepend a point to a sequence. -/
def consSeq {α : Type*} (x : α) (z : ℕ → α) : ℕ → α
  | 0 => x
  | k + 1 => z k

/-- **Forward invariance.** -/
theorem F_mem_unstableSet {γ : ℝ} {n : ℤ} {p : U × S} (hp : p ∈ sys.unstableSet γ n) :
    sys.F n p ∈ sys.unstableSet γ (n + 1) := by
  obtain ⟨z, rfl, hz, C, hC⟩ := hp
  refine ⟨consSeq (sys.F n (z 0)) z, rfl, fun k => ?_,
    max ‖sys.F n (z 0)‖ (C * Real.exp γ), fun k => ?_⟩
  · cases k with
    | zero => simp [consSeq]
    | succ k =>
      simp only [consSeq]
      convert hz k using 2
      push_cast; ring
  · cases k with
    | zero => simp [consSeq]
    | succ k =>
      simp only [consSeq]
      calc ‖z k‖ ≤ C * Real.exp (-(γ * k)) := hC k
        _ = C * Real.exp γ * Real.exp (-(γ * ((k + 1 : ℕ) : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Backward invariance.** Every point of `W (n+1)` has an `F n`-preimage in `W n`. -/
theorem exists_preimage {γ : ℝ} {n : ℤ} {P : U × S} (hP : P ∈ sys.unstableSet γ (n + 1)) :
    ∃ p ∈ sys.unstableSet γ n, sys.F n p = P := by
  obtain ⟨z, rfl, hz, hg⟩ := hP
  refine ⟨z 1, ?_, by simpa using hz 0⟩
  have := sys.orbit_mem_unstableSet hz hg 1
  rwa [show (n + 1 : ℤ) - ((1 : ℕ) : ℤ) = n by push_cast; ring] at this

theorem image_F_unstableSet (γ : ℝ) (n : ℤ) :
    sys.F n '' sys.unstableSet γ n = sys.unstableSet γ (n + 1) := by
  ext P
  constructor
  · rintro ⟨p, hp, rfl⟩; exact sys.F_mem_unstableSet hp
  · intro hP
    obtain ⟨p, hp, h⟩ := sys.exists_preimage hP
    exact ⟨p, hp, h⟩

/-- **Cone property / 1-Lipschitz.** Two points of the same unstable set satisfy
`‖Δs‖ ≤ ‖Δu‖`. -/
theorem cone_of_mem (r : sys.Rate) {n : ℤ} {p q : U × S} (hp : p ∈ sys.unstableSet r.γ n)
    (hq : q ∈ sys.unstableSet r.γ n) : ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖ := by
  obtain ⟨z, rfl, hz, C, hC⟩ := hp
  obtain ⟨z', rfl, hz', C', hC'⟩ := hq
  by_contra hlt
  push Not at hlt
  set L : ℝ := Real.exp sys.b + sys.δ with hLdef
  have hgap := r.gap'
  have hL : 0 < L := by positivity
  have key : ∀ k : ℕ, ‖(z k).1 - (z' k).1‖ < ‖(z k).2 - (z' k).2‖ ∧
      ‖(z 0).2 - (z' 0).2‖ ≤ L ^ k * ‖(z k).2 - (z' k).2‖ := by
    intro k
    induction k with
    | zero => exact ⟨hlt, by simp⟩
    | succ k ih =>
      obtain ⟨hc, hd⟩ := ih
      have hu := sys.fst_F_sub (n - k - 1) (z (k + 1)) (z' (k + 1))
      have hs := sys.snd_F_sub (n - k - 1) (z (k + 1)) (z' (k + 1))
      rw [hz k, hz' k] at hu hs
      have hnorm : ‖z (k + 1) - z' (k + 1)‖ =
          max ‖(z (k + 1)).1 - (z' (k + 1)).1‖ ‖(z (k + 1)).2 - (z' (k + 1)).2‖ := by
        rw [Prod.norm_def]; rfl
      have hc' : ‖(z (k + 1)).1 - (z' (k + 1)).1‖ < ‖(z (k + 1)).2 - (z' (k + 1)).2‖ := by
        by_contra hge
        push Not at hge
        rw [max_eq_left hge] at hnorm
        rw [hnorm] at hu hs
        have h1 := mul_le_mul_of_nonneg_left hge (Real.exp_pos sys.b).le
        have h2 := mul_nonneg (sub_nonneg.2 hgap.le)
          (norm_nonneg ((z (k + 1)).1 - (z' (k + 1)).1))
        nlinarith
      refine ⟨hc', ?_⟩
      rw [max_eq_right hc'.le] at hnorm
      rw [hnorm] at hs
      calc _ ≤ L ^ k * ‖(z k).2 - (z' k).2‖ := hd
        _ ≤ L ^ k * (L * ‖(z (k + 1)).2 - (z' (k + 1)).2‖) :=
          mul_le_mul_of_nonneg_left (by rw [hLdef]; linarith) (pow_nonneg hL.le _)
        _ = L ^ (k + 1) * ‖(z (k + 1)).2 - (z' (k + 1)).2‖ := by ring
  set ρ : ℝ := L * Real.exp (-r.γ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have := mul_lt_mul_of_pos_right r.stable (Real.exp_pos (-r.γ))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have bound : ∀ k : ℕ, ‖(z 0).2 - (z' 0).2‖ ≤ (C + C') * ρ ^ k := by
    intro k
    have hY : ‖(z k).2 - (z' k).2‖ ≤ (C + C') * Real.exp (-r.γ) ^ k := by
      rw [← Real.exp_nat_mul, show (k : ℝ) * -r.γ = -(r.γ * k) by ring]
      calc ‖(z k).2 - (z' k).2‖ ≤ ‖z k - z' k‖ := norm_snd_le (z k - z' k)
        _ ≤ ‖z k‖ + ‖z' k‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hC k, hC' k]
    calc _ ≤ L ^ k * ‖(z k).2 - (z' k).2‖ := (key k).2
      _ ≤ L ^ k * ((C + C') * Real.exp (-r.γ) ^ k) :=
        mul_le_mul_of_nonneg_left hY (pow_nonneg hL.le _)
      _ = _ := by rw [hρ, mul_pow]; ring
  have lim : Tendsto (fun k : ℕ => (C + C') * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C + C')
  have := ge_of_tendsto' lim bound
  linarith [norm_nonneg ((z 0).1 - (z' 0).1)]

theorem norm_sub_eq_fst (r : sys.Rate) {n : ℤ} {p q : U × S} (hp : p ∈ sys.unstableSet r.γ n)
    (hq : q ∈ sys.unstableSet r.γ n) : ‖p - q‖ = ‖p.1 - q.1‖ := by
  rw [Prod.norm_def]
  exact max_eq_left (sys.cone_of_mem r hp hq)

/-- One backward step on the unstable sets expands distances by at least `e^a - δ`. -/
theorem step_expansion (r : sys.Rate) {n : ℤ} {p q : U × S} (hp : p ∈ sys.unstableSet r.γ n)
    (hq : q ∈ sys.unstableSet r.γ n) :
    (Real.exp sys.a - sys.δ) * ‖p - q‖ ≤ ‖sys.F n p - sys.F n q‖ := by
  have h := sys.fst_F_sub n p q
  have e := sys.norm_sub_eq_fst r hp hq
  have h2 : ‖(sys.F n p).1 - (sys.F n q).1‖ ≤ ‖sys.F n p - sys.F n q‖ :=
    norm_fst_le (sys.F n p - sys.F n q)
  rw [← e] at h
  linarith

theorem injOn_F_unstableSet (r : sys.Rate) (n : ℤ) :
    Set.InjOn (sys.F n) (sys.unstableSet r.γ n) := by
  intro p hp q hq hpq
  have h := sys.step_expansion r hp hq
  rw [hpq, sub_self, norm_zero] at h
  have : ‖p - q‖ = 0 := le_antisymm
    ((mul_nonpos_iff_pos_imp_nonpos.mp h).1 r.pos) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **Backward contraction.** Two backward orbits with the growth bound approach each
other exponentially: `(e^a - δ)^k ‖z k - z' k‖ ≤ ‖z 0 - z' 0‖`. -/
theorem backward_contraction (r : sys.Rate) {n : ℤ} {z z' : ℕ → U × S}
    (hz : sys.IsBackwardOrbit n z) (hg : GrowthBounded r.γ z)
    (hz' : sys.IsBackwardOrbit n z') (hg' : GrowthBounded r.γ z') (k : ℕ) :
    (Real.exp sys.a - sys.δ) ^ k * ‖z k - z' k‖ ≤ ‖z 0 - z' 0‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sys.step_expansion r (sys.orbit_mem_unstableSet hz hg (k + 1))
      (sys.orbit_mem_unstableSet hz' hg' (k + 1))
    have e : (n - ((k + 1 : ℕ) : ℤ)) = n - k - 1 := by push_cast; ring
    rw [e, hz k, hz' k] at h
    calc (Real.exp sys.a - sys.δ) ^ (k + 1) * ‖z (k + 1) - z' (k + 1)‖
        = (Real.exp sys.a - sys.δ) ^ k * ((Real.exp sys.a - sys.δ) * ‖z (k + 1) - z' (k + 1)‖) := by
          ring
      _ ≤ (Real.exp sys.a - sys.δ) ^ k * ‖z k - z' k‖ :=
          mul_le_mul_of_nonneg_left h (pow_nonneg r.pos.le _)
      _ ≤ _ := ih

/-- Backward contraction at rate `e^{-γ}`. -/
theorem backward_contraction' (r : sys.Rate) {n : ℤ} {z z' : ℕ → U × S}
    (hz : sys.IsBackwardOrbit n z) (hg : GrowthBounded r.γ z)
    (hz' : sys.IsBackwardOrbit n z') (hg' : GrowthBounded r.γ z') (k : ℕ) :
    ‖z k - z' k‖ ≤ Real.exp (-(r.γ * k)) * ‖z 0 - z' 0‖ := by
  have h := sys.backward_contraction r hz hg hz' hg' k
  have hpow : Real.exp (r.γ * k) ≤ (Real.exp sys.a - sys.δ) ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [r.gap]) k
  have h2 : Real.exp (r.γ * k) * ‖z k - z' k‖ ≤ ‖z 0 - z' 0‖ :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h2

variable [CompleteSpace U] [CompleteSpace S]

/-- The unstable graph at time `n`, constructed by Lyapunov–Perron after rescaling. -/
def graphMap (r : sys.Rate) (n : ℤ) : U → S := (rescaled r n).graph

/-- **Existence and uniqueness (characterisation).** A point lies on the graph of
`graphMap r n` iff it admits a backward orbit with `‖z k‖ ≤ C e^{-γ k}`. -/
theorem mem_unstableSet_iff (r : sys.Rate) (n : ℤ) (p : U × S) :
    p ∈ sys.unstableSet r.γ n ↔ p.2 = graphMap r n p.1 := by
  rw [graphMap, HyperbolicBackwardGraph.Data.graph_iff_bounded_backward]
  constructor
  · rintro ⟨z, hz0, horb, C, hC⟩
    let w : ℕ → U × S := fun k => Real.exp (r.γ * k) • z k
    have hw : ∀ k, ‖w k‖ ≤ C := fun k => by
      simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (r.γ * k) * ‖z k‖ ≤ Real.exp (r.γ * k) * (C * Real.exp (-(r.γ * k))) :=
            mul_le_mul_of_nonneg_left (hC k) (Real.exp_pos _).le
        _ = C := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete w C hw, ?_, fun k => ?_⟩
    · simp [w, hz0]
    · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      exact (rescaled_step_iff r n k z).2 (horb k)
  · rintro ⟨w, hw0, hstep⟩
    refine ⟨fun k => Real.exp (-(r.γ * k)) • w k, by simp [hw0], fun k => ?_, ‖w‖, fun k => ?_⟩
    · have hz : ∀ j : ℕ, w j = Real.exp (r.γ * j) • (Real.exp (-(r.γ * j)) • w j) := fun j => by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      have := hstep k
      rw [hz k, hz (k + 1)] at this
      exact (rescaled_step_iff r n k (fun j => Real.exp (-(r.γ * j)) • w j)).1 this
    · show ‖Real.exp (-(r.γ * k)) • w k‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm k) (Real.exp_pos _).le


theorem mem_unstableSet_graph (r : sys.Rate) (n : ℤ) (u : U) :
    (u, graphMap r n u) ∈ sys.unstableSet r.γ n :=
  (sys.mem_unstableSet_iff r n (u, graphMap r n u)).2 rfl

/-- The unstable set is exactly the graph of `graphMap r n`. -/
theorem unstableSet_eq_graph (r : sys.Rate) (n : ℤ) :
    sys.unstableSet r.γ n = Set.range (fun u : U => (u, graphMap r n u)) := by
  ext p
  rw [sys.mem_unstableSet_iff]
  constructor
  · intro h; exact ⟨p.1, Prod.ext rfl h.symm⟩
  · rintro ⟨u, rfl⟩; rfl

/-- The unstable graphs are `1`-Lipschitz. -/
theorem graphMap_lipschitz (r : sys.Rate) (n : ℤ) : LipschitzWith 1 (graphMap r n) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact sys.cone_of_mem r (sys.mem_unstableSet_graph r n u) (sys.mem_unstableSet_graph r n v)

theorem graphMap_zero (r : sys.Rate) (n : ℤ) : graphMap r n (0 : U) = (0 : S) :=
  ((sys.mem_unstableSet_iff r n 0).1 (sys.zero_mem_unstableSet r.γ n)).symm

theorem norm_graphMap_le (r : sys.Rate) (n : ℤ) (u : U) : ‖graphMap r n u‖ ≤ ‖u‖ := by
  simpa [graphMap_zero] using (graphMap_lipschitz r n).dist_le_mul u 0

/-- **Main theorem (dominated unstable manifold theorem, global Lipschitz version).**
For an admissible rate `γ`, there are `1`-Lipschitz maps `ψ n : U → S` with `ψ n 0 = 0`
such that
1. the graph of `ψ n` is exactly the set of points admitting a backward orbit with
   `‖z k‖ ≤ C e^{-γ k}` (existence + uniqueness),
2. `F n (graph ψ n) = graph ψ (n+1)`, and `F n` is injective on `graph ψ n`,
3. any two such backward orbits satisfy `(e^a - δ)^k ‖z k - z' k‖ ≤ ‖z 0 - z' 0‖`,
   with `e^a - δ ≥ e^γ`. -/
theorem exists_unstable_graphs (r : sys.Rate) :
    ∃ ψ : ℤ → U → S,
      (∀ n, LipschitzWith 1 (ψ n)) ∧ (∀ n, ψ n 0 = 0) ∧
      (∀ n p, p ∈ sys.unstableSet r.γ n ↔ p.2 = ψ n p.1) ∧
      (∀ n, sys.F n '' {p | p.2 = ψ n p.1} = {p | p.2 = ψ (n + 1) p.1}) ∧
      (∀ n, Set.InjOn (sys.F n) {p | p.2 = ψ n p.1}) ∧
      Real.exp r.γ ≤ Real.exp sys.a - sys.δ ∧
      (∀ n (z z' : ℕ → U × S), sys.IsBackwardOrbit n z → GrowthBounded r.γ z →
        sys.IsBackwardOrbit n z' → GrowthBounded r.γ z' →
        ∀ k : ℕ, (Real.exp sys.a - sys.δ) ^ k * ‖z k - z' k‖ ≤ ‖z 0 - z' 0‖) := by
  have hset : ∀ n, {p : U × S | p.2 = graphMap r n p.1} = sys.unstableSet r.γ n := fun n => by
    ext p; exact (sys.mem_unstableSet_iff r n p).symm
  refine ⟨graphMap r, graphMap_lipschitz r, graphMap_zero r, sys.mem_unstableSet_iff r,
    fun n => ?_, fun n => ?_, by linarith [r.gap], fun n z z' hz hg hz' hg' k =>
      sys.backward_contraction r hz hg hz' hg' k⟩
  · rw [hset, hset]; exact sys.image_F_unstableSet r.γ n
  · rw [hset]; exact sys.injOn_F_unstableSet r n

end DominatedSystem

/-- Admissible rates exist as soon as the splitting is dominated (`b < a`) and `δ` is
small: one may take `γ = (a + b)/2` and any `δ ≤ δ₀(a, b)`. -/
theorem exists_rate (a b : ℝ) (hab : b < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
      Real.exp b + δ < Real.exp ((a + b) / 2) ∧
      Real.exp ((a + b) / 2 - a) + δ * Real.exp (-((a + b) / 2)) < 1 := by
  set γ := (a + b) / 2
  have h1 : Real.exp b < Real.exp γ := Real.exp_lt_exp.2 (by simp only [γ]; linarith)
  have h2 : Real.exp (γ - a) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by simp only [γ]; linarith)
  refine ⟨min ((Real.exp γ - Real.exp b) / 2) ((1 - Real.exp (γ - a)) * Real.exp γ / 2),
    lt_min (by linarith) (by have := Real.exp_pos γ; nlinarith), fun δ hδ hδ₀ => ⟨?_, ?_⟩⟩
  · linarith [min_le_left ((Real.exp γ - Real.exp b) / 2) ((1 - Real.exp (γ - a)) * Real.exp γ / 2)]
  · have hδ' : δ ≤ (1 - Real.exp (γ - a)) * Real.exp γ / 2 := hδ₀.trans (min_le_right _ _)
    have e : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := mul_le_mul_of_nonneg_right hδ' (Real.exp_pos (-γ)).le
    have e2 : (1 - Real.exp (γ - a)) * Real.exp γ / 2 * Real.exp (-γ) =
        (1 - Real.exp (γ - a)) / 2 := by
      calc (1 - Real.exp (γ - a)) * Real.exp γ / 2 * Real.exp (-γ)
          = (1 - Real.exp (γ - a)) * (Real.exp γ * Real.exp (-γ)) / 2 := by ring
        _ = _ := by rw [e, mul_one]
    rw [e2] at this
    linarith

end RenormalisationCLT.PesinCore
