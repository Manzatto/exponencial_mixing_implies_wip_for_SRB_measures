import RenormalisationCLT.Pesin.Maldonado.ScaleConditions
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles
import Mathlib

/-!
# Maldonado's framework: Lyapunov charts, boxes, graphs (definitions only)

Definitions used to state, in Lean, the results of

  C. Maldonado, *Exponential mixing implies Bernoulli for SRB measures*, arXiv:2504.04044v2,

that the paper uses (Theorem 4.6 = Maldonado's Lemma 5.2, and its proof).  Everything here is a
definition; the statements are in the other files of this directory, see `BLUEPRINT.md`.

## Conventions

* `Coord du ds = ℝ^u × ℝ^{cs}` (`EuclideanSpace` factors) with the **max** norm of the product,
  which is Maldonado's convention `d_{X×Y} = max{d_X, d_Y}` (Section 1.4 of the source).
* `ApproxMul a x y` is Maldonado's `x ∼_a y` ("`x/y ∈ (a⁻¹, a)`"), in the non-strict form
  `x ≤ a y ∧ y ≤ a x` on `ℝ≥0∞` (so that null sets are allowed).
* `SmallO a b` is Maldonado's `a_n ≪ b_n` (`a_n / b_n → 0`).
* `LocalLyapunovCharts` records the metric bounds, slow variation and smooth global
  extensions in a Lyapunov chart. `LyapunovCharts` also records the change-of-coordinates
  estimate for nearby points in a common Pesin set.
* **Jacobians of holonomies and of `f̃` along horizontal graphs** are measured in the
  *unstable coordinate* (Lebesgue measure of `ℝ^u` pulled back by the projection
  `(a, η a) ↦ a`), see `HolonomyJacClose` and `projJac`.  For graphs of slope `≤ A` this differs
  from the induced Euclidean volume by a density in `[1, (1 + A²)^{u/2}]`, so every statement
  "`Jac ∼_{1+ε} 1`" of the source holds in this convention with `ε` replaced by `O(ε)` once the
  slopes are `≤ A(ε)`; all uses in the source are of this form.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-! ## Notation of Section 1.4 of the source -/

/-- `ℝ^k` with its Euclidean norm. -/
abbrev Eu (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Chart coordinates `ℝ^d = ℝ^u × ℝ^{cs}`, with the max norm of the product. -/
abbrev Coord (du ds : ℕ) := Eu du × Eu ds

/-- Maldonado's `x ∼_a y`, non-strict form: `x ≤ a y` and `y ≤ a x`. -/
def ApproxMul (a : ℝ) (x y : ℝ≥0∞) : Prop :=
  x ≤ ENNReal.ofReal a * y ∧ y ≤ ENNReal.ofReal a * x

/-- The product of coordinate cubes with Euclidean radius bounds `ξ` and `r`. -/
def boxSet {du ds : ℕ} (c : Coord du ds) (ξ r : ℝ) : Set (Coord du ds) :=
  chartCube c.1 ξ ×ˢ chartCube c.2 r

/-- The boundary layer `∂_l A = {p ; d(p, ∂A) < l}`. -/
def boundaryLayer {E : Type*} [PseudoMetricSpace E] (A : Set E) (l : ℝ) : Set E :=
  {p | infDist p (frontier A) < l}

/-! ## Graphs, mostly horizontal/vertical submanifolds (Definition `horizontal`) -/

section Graphs

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `φ` is `C^{1+γ}` with `sup ‖Dφ‖ ≤ A` and `Höl_γ(Dφ) ≤ A` (Maldonado's `‖Dφ‖_{C^γ} ≤ A`). -/
def IsC1Hol (γ A : ℝ) (φ : V → W) : Prop :=
  ContDiff ℝ 1 φ ∧ (∀ a, ‖fderiv ℝ φ a‖ ≤ A) ∧
    ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ A * ‖a - b‖ ^ γ

end Graphs

variable {du ds : ℕ}

/-- The graph of `η : ℝ^u → ℝ^{cs}` over the unstable cube `𝒩^u_ξ(c^u)`. -/
def hGraph (c : Coord du ds) (ξ : ℝ) (η : Eu du → Eu ds) : Set (Coord du ds) :=
  {p | p.1 ∈ chartCube c.1 ξ ∧ p.2 = η p.1}

/-- The graph of `φ : ℝ^{cs} → ℝ^u` over the centre-stable cube `𝒩^{cs}_r(c^{cs})`. -/
def vGraph (c : Coord du ds) (r : ℝ) (φ : Eu ds → Eu du) : Set (Coord du ds) :=
  {p | p.2 ∈ chartCube c.2 r ∧ p.1 = φ p.2}

/-- **Definition `horizontal`.**  `W` (in chart coordinates) is `(γ,A)`-mostly horizontal in the
box `𝒩_{(ξ,r)}(c)`: the graph of a `C^{1+γ}` map `η : 𝒩^u_ξ(c^u) → 𝒩^{cs}_r(c^{cs})`, with
`‖Dη‖_{C^γ} ≤ A`. -/
def IsMostlyHorizontal (γ A : ℝ) (c : Coord du ds) (ξ r : ℝ) (W : Set (Coord du ds)) : Prop :=
  ∃ η : Eu du → Eu ds, IsC1Hol γ A η ∧ (∀ a ∈ chartCube c.1 ξ, η a ∈ chartCube c.2 r) ∧
    W = hGraph c ξ η

/-- **Definition `horizontal`.**  `W` is `(γ,A)`-mostly vertical in the box `𝒩_{(ξ,r)}(c)`. -/
def IsMostlyVertical (γ A : ℝ) (c : Coord du ds) (ξ r : ℝ) (W : Set (Coord du ds)) : Prop :=
  ∃ φ : Eu ds → Eu du, IsC1Hol γ A φ ∧ (∀ b ∈ chartCube c.2 r, φ b ∈ chartCube c.1 ξ) ∧
    W = vGraph c r φ

/-- The graph `{(L b, b)}` of a linear map `L : ℝ^{cs} → ℝ^u`. -/
def graphCS (L : Eu ds →L[ℝ] Eu du) : Set (Coord du ds) := {p | p.1 = L p.2}

/-- The parametrisation `a ↦ (a, L a)` of the graph of `L : ℝ^u → ℝ^{cs}`. -/
def graphCLM (L : Eu du →L[ℝ] Eu ds) : Eu du →L[ℝ] Coord du ds :=
  (ContinuousLinearMap.id ℝ (Eu du)).prod L

/-- The Jacobian of the linear map `A` along the `u`-plane `graph L`, read in the unstable
coordinate: `|det (π^u ∘ A ∘ (id, L))|`. -/
def projJac (A : Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds) : ℝ :=
  |LinearMap.det ((ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) ∘L A ∘L graphCLM L :
    Eu du →L[ℝ] Eu du) : Eu du →ₗ[ℝ] Eu du)|

/-- **Holonomy Jacobian close to `1`.**  `𝓛` is a family of leaves (subsets of `Coord`);
`η₁, η₂` define two horizontal graphs over the unstable cube `𝒩^u_ξ(c^u)`.  The holonomy along
`𝓛` from `graph η₁` to `graph η₂`, read in the unstable coordinate, has Jacobian in
`[(1+ε)⁻¹, 1+ε]`: for every measurable set `D` of base points whose leaves reach `graph η₂`,
the set `D'` of their holonomy images satisfies `Leb D' ∼_{1+ε} Leb D`.  (Integrated form of
`Jac_x(π_{W₁,W₂}) ∼_{1+ε} 1`; it is equivalent to it for leaves meeting each graph once.) -/
def HolonomyJacClose (𝓛 : Set (Set (Coord du ds))) (ε : ℝ) (c : Coord du ds) (ξ : ℝ)
    (η₁ η₂ : Eu du → Eu ds) : Prop :=
  ∀ D : Set (Eu du), MeasurableSet D → D ⊆ chartCube c.1 ξ →
    (∀ a ∈ D, ∃ L ∈ 𝓛, (a, η₁ a) ∈ L ∧ ∃ a' ∈ chartCube c.1 ξ, (a', η₂ a') ∈ L) →
    ApproxMul (1 + ε) (volume D)
      (volume {a' | a' ∈ chartCube c.1 ξ ∧ ∃ a ∈ D, ∃ L ∈ 𝓛, (a, η₁ a) ∈ L ∧ (a', η₂ a') ∈ L})

/-- **Property (F2)** of a family of leaves `𝓛` in the box `𝒩_{(ξ,r)}(c)`: for any two
`(γ,1)`-mostly horizontal graphs with `‖Dη‖ ≤ A`, the holonomy has Jacobian `∼_{1+ε} 1`. -/
def HolonomyJacBound (𝓛 : Set (Set (Coord du ds))) (γ A ε : ℝ) (c : Coord du ds) (ξ r : ℝ) :
    Prop :=
  ∀ η₁ η₂ : Eu du → Eu ds, IsC1Hol γ 1 η₁ → IsC1Hol γ 1 η₂ →
    (∀ a, ‖fderiv ℝ η₁ a‖ ≤ A) → (∀ a, ‖fderiv ℝ η₂ a‖ ≤ A) →
    (∀ a ∈ chartCube c.1 ξ, η₁ a ∈ chartCube c.2 r ∧ η₂ a ∈ chartCube c.2 r) →
    HolonomyJacClose 𝓛 ε c ξ η₁ η₂

/-- A foliation of `Coord` by graphs over `ℝ^{cs}` (the `𝓕` of Definition "Fake cs-foliation"):
the leaf through `y` is `{p ; p.1 = Φ y p.2}`. -/
structure CSGraphFoliation (du ds : ℕ) where
  Φ : Coord du ds → Eu ds → Eu du
  mem_self : ∀ y, y.1 = Φ y y.2
  eq_of_mem : ∀ y p, p.1 = Φ y p.2 → Φ p = Φ y
  contDiff : ∀ y, ContDiff ℝ 1 (Φ y)

/-- The leaf `𝓕(y)`. -/
def CSGraphFoliation.leaf (F : CSGraphFoliation du ds) (y : Coord du ds) : Set (Coord du ds) :=
  {p | p.1 = F.Φ y p.2}

/-! ## Lyapunov charts (Definition `regular`, Theorem 2.2 of [ExpMix], Lemma `LyapCharts`) -/

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- **Lyapunov charts** at precision `δ` for `(T, μ)` with smallest positive exponent `lam`, unstable
dimension `du` and centre-stable dimension `ds`.  Fields, with Maldonado's names:

* `reg` = `LyapReg(δ)`, full measure and invariant; `rad` = `𝔯_δ` (measurable, `≤ 1`), with the
  slow variation `(SlowExp)`: `e^{-δ} 𝔯(x) ≤ 𝔯(fx) ≤ e^{δ} 𝔯(x)`;
* `chart x` = `h_x = exp_x ∘ L_{x,δ}`: `h_x(0) = x` (1), `Lip(h_x), Lip(h_x⁻¹) ≤ 𝔯(x)⁻¹` on
  `𝒩_{𝔯(x)}(0)` (2), `𝒩_{𝔯(x)}(0)` inside the domains (3);
* `fext x` = `f̃_x` extended to `ℝ^d` (linear outside `𝒩_{2𝔯(x)}(0)`), equal to
  `h_{fx}⁻¹ ∘ f ∘ h_x` on `𝒩_{𝔯(x)}(0)` (and its inverse to `h_x⁻¹ ∘ f⁻¹ ∘ h_{fx}`);
* `lin x = D₀f̃_x`: block diagonal for `ℝ^u ⊕ ℝ^{cs}` (from (L1) and the invariance of
  `E^u, E^{cs}`), expanding `ℝ^u` by `e^{λ-δ}`, expanding `ℝ^{cs}` by at most `e^{δ}` (4), and
  `‖D₀f̃_x‖, ‖D₀f̃_x⁻¹‖ ≤ K` ([ExpMix, (A.1)]);
* (5): `Höl_{α₂}(Df̃_x) ≤ δ`, `Lip(f̃_x - D₀f̃_x) ≤ δ`, `Lip(f̃_x⁻¹ - D₀f̃_x⁻¹) ≤ δ`;
-/
structure LocalLyapunovCharts (T : M ≃ₜ M) (μ : Measure M) (lam δ : ℝ) (du ds : ℕ) where
  α₂ : ℝ
  α₂_pos : 0 < α₂
  α₂_le_one : α₂ ≤ 1
  K : ℝ
  one_le_K : 1 ≤ K
  reg : Set M
  measurableSet_reg : MeasurableSet reg
  measure_reg_compl : μ regᶜ = 0
  apply_mem_reg_iff : ∀ x, T x ∈ reg ↔ x ∈ reg
  rad : M → ℝ
  measurable_rad : Measurable rad
  rad_pos : ∀ x ∈ reg, 0 < rad x
  rad_le_one : ∀ x, rad x ≤ 1
  rad_apply_le : ∀ x ∈ reg, rad (T x) ≤ Real.exp δ * rad x
  le_rad_apply : ∀ x ∈ reg, Real.exp (-δ) * rad x ≤ rad (T x)
  chart : M → OpenPartialHomeomorph (Coord du ds) M
  chart_zero : ∀ x ∈ reg, chart x 0 = x
  ball_subset_source : ∀ x ∈ reg, ball (0 : Coord du ds) (rad x) ⊆ (chart x).source
  dist_chart_le : ∀ x ∈ reg, ∀ p ∈ ball (0 : Coord du ds) (rad x),
    ∀ q ∈ ball (0 : Coord du ds) (rad x), dist (chart x p) (chart x q) ≤ (rad x)⁻¹ * dist p q
  dist_le_chart : ∀ x ∈ reg, ∀ p ∈ ball (0 : Coord du ds) (rad x),
    ∀ q ∈ ball (0 : Coord du ds) (rad x), dist p q ≤ (rad x)⁻¹ * dist (chart x p) (chart x q)
  fext : M → Coord du ds ≃ₜ Coord du ds
  contDiff_fext : ∀ x, ContDiff ℝ 1 (fext x)
  contDiff_fext_symm : ∀ x, ContDiff ℝ 1 (fext x).symm
  fext_zero : ∀ x, fext x 0 = 0
  chart_fext : ∀ x ∈ reg, ∀ p ∈ ball (0 : Coord du ds) (rad x),
    fext x p ∈ (chart (T x)).source ∧ chart (T x) (fext x p) = T (chart x p)
  chart_fext_symm : ∀ x ∈ reg, ∀ p ∈ ball (0 : Coord du ds) (rad x),
    (fext x).symm p ∈ (chart x).source ∧ chart x ((fext x).symm p) = T.symm (chart (T x) p)
  lin : M → Coord du ds →L[ℝ] Coord du ds
  fderiv_fext_zero : ∀ x, fderiv ℝ (fext x) 0 = lin x
  lin_inl_snd : ∀ x (a : Eu du), (lin x (a, 0)).2 = 0
  lin_inr_fst : ∀ x (b : Eu ds), (lin x (0, b)).1 = 0
  norm_lin_le : ∀ x ∈ reg, ‖lin x‖ ≤ K
  norm_fderiv_symm_le : ∀ x ∈ reg, ‖fderiv ℝ (fext x).symm 0‖ ≤ K
  lin_expand : ∀ x ∈ reg, ∀ a : Eu du, Real.exp (lam - δ) * ‖a‖ ≤ ‖(lin x (a, 0)).1‖
  lin_contract : ∀ x ∈ reg, ∀ b : Eu ds, ‖(lin x (0, b)).2‖ ≤ Real.exp δ * ‖b‖
  lipschitz_pert : ∀ x ∈ reg, LipschitzWith (Real.toNNReal δ) (fun p => fext x p - lin x p)
  lipschitz_pert_symm : ∀ x ∈ reg,
    LipschitzWith (Real.toNNReal δ) (fun p => (fext x).symm p - fderiv ℝ (fext x).symm 0 p)
  holder_fderiv : ∀ x ∈ reg, ∀ p q : Coord du ds,
    ‖fderiv ℝ (fext x) p - fderiv ℝ (fext x) q‖ ≤ δ * ‖p - q‖ ^ α₂
/-- Lyapunov charts together with the quantitative derivative comparison for
transitions between charts on the same Pesin set. -/
structure LyapunovCharts (T : M ≃ₜ M) (μ : Measure M) (lam δ : ℝ) (du ds : ℕ)
    extends LocalLyapunovCharts T μ lam δ du ds where
  changeCoord : ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∃ Cτ : ℝ, ∀ p ∈ reg, ∀ q ∈ reg,
    τ ≤ rad p → τ ≤ rad q → dist p q < τ → ∀ z ∈ ball (0 : Coord du ds) τ,
      ‖fderiv ℝ ((chart q).symm ∘ chart p) z - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤
        Cτ * (dist p q ^ α₂ + ‖z‖)

namespace LyapunovCharts

variable {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)

/-- The Pesin set `𝒫_τ = {x ; τ ≤ 𝔯_δ(x)}` (equation `pesinset`). -/
def pesinSet (τ : ℝ) : Set M := {x | x ∈ C.reg ∧ τ ≤ C.rad x}

theorem measurableSet_pesinSet (τ : ℝ) : MeasurableSet (C.pesinSet τ) :=
  C.measurableSet_reg.inter (measurableSet_le measurable_const C.measurable_rad)

theorem pesinSet_antitone : Antitone C.pesinSet :=
  fun _ _ h _ hx => ⟨hx.1, h.trans hx.2⟩

theorem symm_iterate_mem_reg {x : M} (hx : x ∈ C.reg) (n : ℕ) :
    (⇑T.symm)^[n] x ∈ C.reg := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (C.apply_mem_reg_iff _).mp (by simpa only [T.apply_symm_apply] using ih)

/-- Backward chart radii can shrink by at most the prescribed exponential factor. -/
theorem rad_symm_iterate_lower {x : M} (hx : x ∈ C.reg) (n : ℕ) :
    Real.exp (-δ * n) * C.rad x ≤ C.rad ((⇑T.symm)^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let xₙ := (⇑T.symm)^[n] x
    have hreg : T.symm xₙ ∈ C.reg := by
      simpa only [xₙ, Function.iterate_succ_apply'] using C.symm_iterate_mem_reg hx (n + 1)
    have hstep : Real.exp (-δ) * C.rad xₙ ≤ C.rad (T.symm xₙ) := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      simpa only [T.apply_symm_apply, mul_comm] using C.rad_apply_le _ hreg
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    calc
      Real.exp (-δ * ((n : ℝ) + 1)) * C.rad x =
          Real.exp (-δ) * (Real.exp (-δ * n) * C.rad x) := by
        rw [show -δ * ((n : ℝ) + 1) = -δ + -δ * n by ring, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-δ) * C.rad xₙ :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ ≤ C.rad (T.symm xₙ) := hstep

/-- Exponential contraction of a backward orbit in Lyapunov coordinates gives contraction
on the manifold, with a loss of `δ` from the variation of the chart radii. -/
theorem backward_dist_le_of_chart_orbit {x y : M} (hx : x ∈ C.reg)
    (z : ℕ → Coord du ds) {K γ : ℝ}
    (hball : ∀ n : ℕ, z n ∈ ball (0 : Coord du ds) (C.rad ((⇑T.symm)^[n] x)))
    (horbit : ∀ n : ℕ, C.chart ((⇑T.symm)^[n] x) (z n) = (⇑T.symm)^[n] y)
    (hdecay : ∀ n : ℕ, ‖z n‖ ≤ K * Real.exp (-γ * n)) (n : ℕ) :
    dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤
      (C.rad x)⁻¹ * K * Real.exp (-(γ - δ) * n) := by
  let xₙ := (⇑T.symm)^[n] x
  have hreg : xₙ ∈ C.reg := C.symm_iterate_mem_reg hx n
  have hxₙ : 0 < C.rad xₙ := C.rad_pos _ hreg
  have hradius : (C.rad xₙ)⁻¹ ≤ (Real.exp (-δ * n) * C.rad x)⁻¹ :=
    inv_le_inv₀ hxₙ (mul_pos (Real.exp_pos _) (C.rad_pos _ hx)) |>.mpr
      (C.rad_symm_iterate_lower hx n)
  calc
    _ = dist (C.chart xₙ 0) (C.chart xₙ (z n)) :=
      congrArg₂ dist (C.chart_zero _ hreg).symm (horbit n).symm
    _ ≤ (C.rad xₙ)⁻¹ * dist (0 : Coord du ds) (z n) :=
      C.dist_chart_le _ hreg _ (mem_ball_self hxₙ) _ (hball n)
    _ ≤ (Real.exp (-δ * n) * C.rad x)⁻¹ * ‖z n‖ := by
      rw [dist_zero_left]
      exact mul_le_mul_of_nonneg_right hradius (norm_nonneg _)
    _ ≤ (Real.exp (-δ * n) * C.rad x)⁻¹ * (K * Real.exp (-γ * n)) :=
      mul_le_mul_of_nonneg_left (hdecay n)
        (inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le (C.rad_pos _ hx).le))
    _ = (C.rad x)⁻¹ * K * Real.exp (-(γ - δ) * n) := by
      rw [mul_inv, ← Real.exp_neg, show -(γ - δ) * (n : ℝ) = -(-δ * n) + -γ * n by ring,
        Real.exp_add]
      ring

/-- `f̃^{(n)}_x = f̃_{f^{n-1}x} ∘ ⋯ ∘ f̃_x`. -/
def fwd (x : M) : ℕ → Coord du ds → Coord du ds
  | 0 => id
  | n + 1 => C.fext ((⇑T)^[n] x) ∘ fwd x n

/-- `f̃^{(-n)}_x = (f̃_{f^{-n}x})⁻¹ ∘ ⋯ ∘ (f̃_{f^{-1}x})⁻¹`. -/
def bwd (x : M) : ℕ → Coord du ds → Coord du ds
  | 0 => id
  | n + 1 => (C.fext ((⇑T.symm)^[n + 1] x)).symm ∘ bwd x n

/-- A backward orbit with the stated decay stays inside the domains where the extended maps
agree with the actual dynamics. The extra factor `exp (-δ)` reserves the radius of the next
chart when using the inverse chart formula. -/
theorem backward_dist_le_of_bwd_decay {x : M} (hx : x ∈ C.reg) (p : Coord du ds)
    {K γ : ℝ} (hδ : 0 ≤ δ) (hγ : δ ≤ γ)
    (hK : K < Real.exp (-δ) * C.rad x)
    (hdecay : ∀ n : ℕ, ‖C.bwd x n p‖ ≤ K * Real.exp (-γ * n)) (n : ℕ) :
    dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] (C.chart x p)) ≤
      (C.rad x)⁻¹ * K * Real.exp (-(γ - δ) * n) := by
  have hK0 : 0 ≤ K := by simpa [bwd] using (norm_nonneg p).trans (hdecay 0)
  have hdecayδ (k : ℕ) : ‖C.bwd x k p‖ ≤ K * Real.exp (-δ * k) :=
    (hdecay k).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg k))) hK0)
  have hnext (k : ℕ) :
      C.bwd x k p ∈ ball (0 : Coord du ds) (C.rad ((⇑T.symm)^[k + 1] x)) := by
    rw [mem_ball, dist_zero_right]
    refine (hdecayδ k).trans_lt ?_
    refine (mul_lt_mul_of_pos_right hK (Real.exp_pos _)).trans_le ?_
    convert C.rad_symm_iterate_lower hx (k + 1) using 1
    rw [Nat.cast_succ, show -δ * ((k : ℝ) + 1) = -δ + -δ * k by ring, Real.exp_add]
    ring
  have hhere (k : ℕ) : C.bwd x k p ∈ ball (0 : Coord du ds) (C.rad ((⇑T.symm)^[k] x)) := by
    rw [mem_ball, dist_zero_right]
    have hKr : K < C.rad x := hK.trans_le (by
      apply mul_le_of_le_one_left (C.rad_pos _ hx).le
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hδ))
    have hsmall : K * Real.exp (-δ * (k : ℝ)) < Real.exp (-δ * k) * C.rad x := by
      rw [mul_comm (Real.exp (-δ * (k : ℝ)))]
      exact mul_lt_mul_of_pos_right hKr (Real.exp_pos _)
    exact ((hdecayδ k).trans_lt hsmall).trans_le (C.rad_symm_iterate_lower hx k)
  have horbit (k : ℕ) :
      C.chart ((⇑T.symm)^[k] x) (C.bwd x k p) = (⇑T.symm)^[k] (C.chart x p) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hreg := C.symm_iterate_mem_reg hx (k + 1)
      have hmap := (C.chart_fext_symm _ hreg _ (hnext k)).2
      have hprev : T ((⇑T.symm)^[k + 1] x) = (⇑T.symm)^[k] x := by
        rw [Function.iterate_succ_apply', T.apply_symm_apply]
      rw [hprev, ih] at hmap
      simpa only [Function.iterate_succ_apply', bwd, Function.comp_apply] using hmap
  exact C.backward_dist_le_of_chart_orbit hx (fun k => C.bwd x k p) hhere horbit hdecay n

/-- Chart points whose backward orbit decays at a specified exponential rate. -/
def chartUnstableAtRate (x : M) (γ : ℝ) : Set (Coord du ds) :=
  {p | ∃ K : ℝ, ∀ n : ℕ, ‖C.bwd x n p‖ ≤ K * Real.exp (-(γ * n))}

/-- The strong unstable set in the chart. The threshold `lam / 2` is in the gap between
the chart's centre-stable bound and the expansion of the unstable block for small `δ`. -/
def chartUnstable (x : M) : Set (Coord du ds) := C.chartUnstableAtRate x (lam / 2)

/-- `W^u_R(x) = h_x(graph(η^u_x|_{𝒩^u_R(0)}))`; Maldonado's (local) unstable manifold is
`W^u(x) = W^u_{𝔯(x)}(x)`. -/
def localUnstable (x : M) (R : ℝ) : Set M :=
  C.chart x '' {p | p ∈ C.chartUnstable x ∧ ‖p.1‖ < R}

/-- **Definition "Fake cs-foliation".**  The leaf through `y` of the pull-back of the foliation
`𝓕` by `f̃^{(n)}_x`: `W̃^{cs,n}_{𝓕,x}(y) = (f̃^{(n)}_x)⁻¹ 𝓕(f̃^{(n)}_x y)`. -/
def fakeLeaf (x : M) (n : ℕ) (F : CSGraphFoliation du ds) (y : Coord du ds) :
    Set (Coord du ds) :=
  C.fwd x n ⁻¹' F.leaf (C.fwd x n y)

end LyapunovCharts

end RenormalisationCLT.Pesin.Maldonado
