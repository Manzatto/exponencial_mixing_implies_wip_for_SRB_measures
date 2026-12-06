import RenormalisationCLT.Pesin.Unstable.SmoothCutoff
import RenormalisationCLT.Pesin.Regularity.UnstableC1
import RenormalisationCLT.Pesin.Core.LocalUnstable

/-!
# The smoothly cut-off dominated system and `C¹` / `C^{1+β}` local unstable discs

`DominatedSystem.ofC1` (in `Core/LocalUnstable.lean`) globalises the perturbations `g n` with
the radial retraction, which destroys differentiability on the sphere of radius `ρ`.  Here
`DominatedSystem.ofC1Smooth` uses instead the smooth cutoff `smoothCutoff ρ (g n)`
(`Unstable/SmoothCutoff.lean`), so that the regularity theorems of
`Regularity/UnstableC1.lean` apply.

Hypotheses on `g n : U × S → U × S` (`U`, `S` finite dimensional, max norm on `U × S`):
`g n` is `C¹` at every point of the closed `2ρ`-ball, `g n 0 = 0`, and `‖D g n‖ ≤ δ` there.
For Hölder statements additionally `‖D g n p - D g n q‖ ≤ H ‖p - q‖^β` on the `2ρ`-ball,
`0 ≤ β ≤ 1`.

With `c₁ = bumpC1 (U × S)`, `c₂ = bumpC2 (U × S)` (constants of the fixed standard bump):
* `ofC1Smooth_h_eq`, `ofC1Smooth_F`: the system agrees with `g n` on the closed `ρ`-ball;
* `ofC1Smooth_δ`: its Lipschitz constant is `(1 + 2c₁) δ`;
* `contDiff_ofC1Smooth_h`, `norm_fderiv_ofC1Smooth_h_le`, `holder_fderiv_ofC1Smooth_h`:
  `h n` is `C¹`, `‖D h n‖ ≤ (1 + 2c₁) δ`, and `D h n` is `β`-Hölder with constant
  `H + 8 (c₁ + c₂) δ / ρ^β`, globally and uniformly in `n`;
* `contDiff_graphMap_ofC1Smooth`, `holder_fderiv_graphMap_ofC1Smooth`,
  `exists_holder_fderiv_graphMap_ofC1Smooth`: regularity of the unstable graphs;
* `localDisc_ofC1Smooth_C1`, `localDisc_ofC1Smooth_C1holder`,
  `localDisc_ofC1Smooth_C1beta`: the local discs are `C¹` / `C^{1+β}` graphs;
* `local_unstable_ofC1Smooth`, `mem_localDisc_of_orbit_ofC1Smooth`,
  `local_backward_contraction_ofC1Smooth`: the local unstable manifold theorem, stated
  directly for maps `f n` agreeing with `(u, s) ↦ (A n u, B n s) + g n (u, s)` on the `ρ`-ball.
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal
open Metric

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ U] [FiniteDimensional ℝ S]

/-- Dominated system obtained from perturbations `g n` that are `C¹` and controlled only on
the closed `2ρ`-ball (`‖D g n‖ ≤ δ` there), via the smooth cutoff
`h n = smoothCutoff ρ (g n)`.  Its Lipschitz constant is `(1 + 2 c₁) δ`. -/
def ofC1Smooth (A : ℤ → U ≃L[ℝ] U) (B : ℤ → S →L[ℝ] S) (a b : ℝ)
    (inv_bound : ∀ n, ‖((A n).symm : U →L[ℝ] U)‖ ≤ Real.exp (-a))
    (B_bound : ∀ n, ‖B n‖ ≤ Real.exp b)
    (g : ℤ → U × S → U × S) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ≥0)
    (hC1 : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ContDiffAt ℝ 1 (g n) x)
    (hbound : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ‖fderiv ℝ (g n) x‖ ≤ δ)
    (hg0 : ∀ n, g n 0 = 0) : DominatedSystem U S where
  A := A
  B := B
  h n := smoothCutoff ρ (g n)
  a := a
  b := b
  δ := (1 + 2 * bumpC1nn (U × S)) * δ
  inv_bound := inv_bound
  B_bound := B_bound
  h_lip n := lipschitzWith_smoothCutoff hρ (hC1 n) (hg0 n) (hbound n)
  h_zero n := smoothCutoff_zero (hg0 n)

section

variable (A : ℤ → U ≃L[ℝ] U) (B : ℤ → S →L[ℝ] S) (a b : ℝ)
  (inv_bound : ∀ n, ‖((A n).symm : U →L[ℝ] U)‖ ≤ Real.exp (-a))
  (B_bound : ∀ n, ‖B n‖ ≤ Real.exp b)
  (g : ℤ → U × S → U × S) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ≥0)
  (hC1 : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ContDiffAt ℝ 1 (g n) x)
  (hbound : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ‖fderiv ℝ (g n) x‖ ≤ δ)
  (hg0 : ∀ n, g n 0 = 0)

set_option hygiene false in
local notation "sysS" => ofC1Smooth A B a b inv_bound B_bound g hρ δ hC1 hbound hg0

theorem ofC1Smooth_h (n : ℤ) : (sysS).h n = smoothCutoff ρ (g n) := rfl

theorem ofC1Smooth_δ : ((sysS).δ : ℝ) = (1 + 2 * bumpC1 (U × S)) * δ := by
  simp [ofC1Smooth]

theorem ofC1Smooth_lam : (sysS).lam = Real.exp a - (1 + 2 * bumpC1 (U × S)) * δ := by
  rw [lam, ofC1Smooth_δ]; rfl

theorem ofC1Smooth_theta : (sysS).theta = (Real.exp b + 2 * ((1 + 2 * bumpC1 (U × S)) * δ)) /
    (Real.exp a - (1 + 2 * bumpC1 (U × S)) * δ) := by
  rw [theta, ofC1Smooth_lam, ofC1Smooth_δ]; rfl

theorem ofC1Smooth_h_eq (n : ℤ) (p : U × S) (hp : ‖p‖ ≤ ρ) : (sysS).h n p = g n p :=
  smoothCutoff_eq hρ hp

/-- On the closed `ρ`-ball the system is `(u, s) ↦ (A n u, B n s) + g n (u, s)`. -/
theorem ofC1Smooth_F (n : ℤ) (p : U × S) (hp : ‖p‖ ≤ ρ) :
    (sysS).F n p = (A n p.1, B n p.2) + g n p := by
  show (A n p.1 + ((sysS).h n p).1, B n p.2 + ((sysS).h n p).2) = _
  rw [ofC1Smooth_h_eq A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 n p hp]; rfl

/-- Every `h n` is `C¹` on the whole space. -/
theorem contDiff_ofC1Smooth_h (n : ℤ) : ContDiff ℝ 1 ((sysS).h n) :=
  contDiff_smoothCutoff hρ (hC1 n)

theorem differentiable_ofC1Smooth_h (n : ℤ) : Differentiable ℝ ((sysS).h n) :=
  differentiable_smoothCutoff hρ (hC1 n)

/-- Global derivative bound `‖D h n‖ ≤ (1 + 2 c₁) δ`. -/
theorem norm_fderiv_ofC1Smooth_h_le (n : ℤ) (p : U × S) :
    ‖fderiv ℝ ((sysS).h n) p‖ ≤ (1 + 2 * bumpC1 (U × S)) * δ :=
  norm_fderiv_smoothCutoff_le hρ (hC1 n) (hg0 n) (hbound n) p

/-- Global, `n`-uniform `β`-Hölder bound for `D h n`, constant `H + 8 (c₁ + c₂) δ / ρ^β`. -/
theorem holder_fderiv_ofC1Smooth_h {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ∀ y ∈ closedBall (0 : U × S) (2 * ρ),
      ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤ H * ‖x - y‖ ^ β) (n : ℤ) (p q : U × S) :
    ‖fderiv ℝ ((sysS).h n) p - fderiv ℝ ((sysS).h n) q‖ ≤
      (H + 8 * (bumpC1 (U × S) + bumpC2 (U × S)) * δ / ρ ^ β) * ‖p - q‖ ^ β :=
  holder_fderiv_smoothCutoff hρ (hC1 n) (hg0 n) (hbound n) hH0 hβ0 hβ1 (hH n) p q

/-! ### Regularity of the unstable graphs -/

/-- The spectral condition `θ < 1` in terms of the data. -/
theorem ofC1Smooth_theta_lt_one (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a) :
    (sysS).theta < 1 :=
  theta_lt_one r (by rw [ofC1Smooth_δ]; exact hθ)

/-- **`C¹` unstable graphs** for the smoothly cut-off system. -/
theorem contDiff_graphMap_ofC1Smooth (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a) (n : ℤ) :
    ContDiff ℝ 1 (graphMap r n) :=
  contDiff_graphMap r (contDiff_ofC1Smooth_h A B a b inv_bound B_bound g hρ δ hC1 hbound hg0)
    (ofC1Smooth_theta_lt_one A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ) n

/-- **`C^{1+β}` unstable graphs under bunching** (`θ < λ^β`), with the explicit constant
`2H' / (λ (λ^β - θ))`, `H' = H + 8 (c₁ + c₂) δ / ρ^β`. -/
theorem holder_fderiv_graphMap_ofC1Smooth (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a)
    {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ∀ y ∈ closedBall (0 : U × S) (2 * ρ),
      ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤ H * ‖x - y‖ ^ β)
    (hbunch : (sysS).theta < (sysS).lam ^ β) (n : ℤ) (u u' : U) :
    ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) u'‖ ≤
      2 * (H + 8 * (bumpC1 (U × S) + bumpC2 (U × S)) * δ / ρ ^ β) /
        ((sysS).lam * ((sysS).lam ^ β - (sysS).theta)) * ‖u - u'‖ ^ β := by
  have hK : 0 ≤ H + 8 * (bumpC1 (U × S) + bumpC2 (U × S)) * δ / ρ ^ β := by
    have := bumpC1_nonneg (U × S); have := bumpC2_nonneg (U × S); positivity
  exact holder_fderiv_graphMap r
    (differentiable_ofC1Smooth_h A B a b inv_bound B_bound g hρ δ hC1 hbound hg0)
    (ofC1Smooth_theta_lt_one A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ) hK hβ0
    (holder_fderiv_ofC1Smooth_h A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 hH0 hβ0 hβ1 hH)
    hbunch n u u'

/-- **`C^{1+β'}` unstable graphs without bunching** (only `θ < 1`). -/
theorem exists_holder_fderiv_graphMap_ofC1Smooth (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a)
    {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hH : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ∀ y ∈ closedBall (0 : U × S) (2 * ρ),
      ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤ H * ‖x - y‖ ^ β) :
    ∃ β' K : ℝ, 0 < β' ∧ β' ≤ β ∧ 0 ≤ K ∧ ∀ n u u',
      ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) u'‖ ≤ K * ‖u - u'‖ ^ β' := by
  have hK : 0 ≤ H + 8 * (bumpC1 (U × S) + bumpC2 (U × S)) * δ / ρ ^ β := by
    have := bumpC1_nonneg (U × S); have := bumpC2_nonneg (U × S); positivity
  exact exists_holder_fderiv_graphMap r
    (differentiable_ofC1Smooth_h A B a b inv_bound B_bound g hρ δ hC1 hbound hg0)
    (ofC1Smooth_theta_lt_one A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ) hK hβ0
    (holder_fderiv_ofC1Smooth_h A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 hH0 hβ0.le
      hβ1 hH)

/-! ### `C¹` and `C^{1+β}` local unstable discs -/

/-- **`C¹` local unstable discs.** The local disc at time `n` is the graph over the closed
`ρ`-ball of `U` of a `C¹` map `φ : U → S` with `φ 0 = 0` and `‖Dφ‖ ≤ 1`. -/
theorem localDisc_ofC1Smooth_C1 (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a) (n : ℤ) :
    ∃ φ : U → S, ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ (∀ u, ‖fderiv ℝ φ u‖ ≤ 1) ∧
      localDisc r ρ n = (fun u : U => (u, φ u)) '' closedBall (0 : U) ρ :=
  ⟨graphMap r n,
    contDiff_graphMap_ofC1Smooth A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ n,
    graphMap_zero r n, norm_fderiv_graphMap_le r n, localDisc_eq_image r ρ n⟩

/-- **`C^{1+β}` local unstable discs under bunching**, with explicit uniform Hölder
constant. -/
theorem localDisc_ofC1Smooth_C1holder (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a)
    {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ∀ y ∈ closedBall (0 : U × S) (2 * ρ),
      ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤ H * ‖x - y‖ ^ β)
    (hbunch : (sysS).theta < (sysS).lam ^ β) (n : ℤ) :
    ∃ φ : U → S, ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ (∀ u, ‖fderiv ℝ φ u‖ ≤ 1) ∧
      (∀ u u', ‖fderiv ℝ φ u - fderiv ℝ φ u'‖ ≤
        2 * (H + 8 * (bumpC1 (U × S) + bumpC2 (U × S)) * δ / ρ ^ β) /
          ((sysS).lam * ((sysS).lam ^ β - (sysS).theta)) * ‖u - u'‖ ^ β) ∧
      localDisc r ρ n = (fun u : U => (u, φ u)) '' closedBall (0 : U) ρ :=
  ⟨graphMap r n,
    contDiff_graphMap_ofC1Smooth A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ n,
    graphMap_zero r n, norm_fderiv_graphMap_le r n,
    holder_fderiv_graphMap_ofC1Smooth A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ hH0
      hβ0 hβ1 hH hbunch n,
    localDisc_eq_image r ρ n⟩

/-- **`C^{1+β'}` local unstable discs without bunching**: some `β' ∈ (0, β]` and a constant
`K`, both uniform in `n`. -/
theorem localDisc_ofC1Smooth_C1beta (r : (sysS).Rate)
    (hθ : Real.exp b + 3 * ((1 + 2 * bumpC1 (U × S)) * δ) < Real.exp a)
    {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hH : ∀ n, ∀ x ∈ closedBall (0 : U × S) (2 * ρ), ∀ y ∈ closedBall (0 : U × S) (2 * ρ),
      ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤ H * ‖x - y‖ ^ β) :
    ∃ β' K : ℝ, 0 < β' ∧ β' ≤ β ∧ 0 ≤ K ∧ ∀ n : ℤ,
      ∃ φ : U → S, ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ (∀ u, ‖fderiv ℝ φ u‖ ≤ 1) ∧
        (∀ u u', ‖fderiv ℝ φ u - fderiv ℝ φ u'‖ ≤ K * ‖u - u'‖ ^ β') ∧
        localDisc r ρ n = (fun u : U => (u, φ u)) '' closedBall (0 : U) ρ := by
  obtain ⟨β', K, h1, h2, h3, h4⟩ := exists_holder_fderiv_graphMap_ofC1Smooth A B a b inv_bound
    B_bound g hρ δ hC1 hbound hg0 r hθ hH0 hβ0 hβ1 hH
  exact ⟨β', K, h1, h2, h3, fun n => ⟨graphMap r n,
    contDiff_graphMap_ofC1Smooth A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 r hθ n,
    graphMap_zero r n, norm_fderiv_graphMap_le r n, h4 n, localDisc_eq_image r ρ n⟩⟩

/-! ### The local unstable manifold theorem for the actual maps -/

variable {A B a b inv_bound B_bound g hρ δ hC1 hbound hg0} in
private theorem hf_ofC1Smooth (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = (A n p.1, B n p.2) + g n p) :
    ∀ n p, ‖p‖ ≤ ρ → f n p = (sysS).F n p := fun n p hp =>
  (hf n p hp).trans (ofC1Smooth_F A B a b inv_bound B_bound g hρ δ hC1 hbound hg0 n p hp).symm

/-- **Local unstable manifold theorem** (existence of backward orbits in the `C¹` discs) for
maps `f n` with `f n = (A n ·, B n ·) + g n` on the closed `ρ`-ball. -/
theorem local_unstable_ofC1Smooth (r : (sysS).Rate) (hγ : 0 ≤ r.γ) (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = (A n p.1, B n p.2) + g n p) (n : ℤ) {p : U × S}
    (hp : p ∈ localDisc r ρ n) :
    ∃ z : ℕ → U × S, z 0 = p ∧ (∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) ∧
      (∀ k : ℕ, z k ∈ localDisc r ρ (n - k)) ∧
      ∀ k : ℕ, ‖z k‖ ≤ Real.exp (-(r.γ * k)) * ‖p‖ :=
  local_unstable r hγ f (hf_ofC1Smooth f hf) n hp

/-- **Characterisation of the local disc** for the actual maps. -/
theorem mem_localDisc_of_orbit_ofC1Smooth (r : (sysS).Rate) (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = (A n p.1, B n p.2) + g n p) {n : ℤ} {z : ℕ → U × S}
    (horb : ∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) (hball : ∀ k, ‖z k‖ ≤ ρ)
    (hgr : GrowthBounded r.γ z) : z 0 ∈ localDisc r ρ n :=
  mem_localDisc_of_orbit r f (hf_ofC1Smooth f hf) horb hball hgr

/-- **Local backward contraction** for the actual maps. -/
theorem local_backward_contraction_ofC1Smooth (r : (sysS).Rate) (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = (A n p.1, B n p.2) + g n p) {n : ℤ} {z z' : ℕ → U × S}
    (horb : ∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) (hball : ∀ k, ‖z k‖ ≤ ρ)
    (hgr : GrowthBounded r.γ z)
    (horb' : ∀ k : ℕ, f (n - k - 1) (z' (k + 1)) = z' k) (hball' : ∀ k, ‖z' k‖ ≤ ρ)
    (hgr' : GrowthBounded r.γ z') (k : ℕ) :
    ‖z k - z' k‖ ≤ Real.exp (-(r.γ * k)) * ‖z 0 - z' 0‖ :=
  local_backward_contraction r f (hf_ofC1Smooth f hf) horb hball hgr horb' hball' hgr' k

end

end DominatedSystem
end RenormalisationCLT.PesinCore
