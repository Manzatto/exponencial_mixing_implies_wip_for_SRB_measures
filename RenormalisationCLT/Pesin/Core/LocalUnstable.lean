import RenormalisationCLT.Pesin.Core.DominatedUnstable
import RenormalisationCLT.Pesin.Core.Cutoff

/-!
# Local unstable discs (Pesin's local unstable manifold theorem in Lyapunov charts)

Let `f n` be the actual local maps in charts, which agree on the closed ball of radius
`ρ` with the maps `F n` of a `DominatedSystem` (obtained by the cutoff/extension of
`Cutoff.lean`, see `DominatedSystem.ofC1`).  For an admissible rate `γ ≥ 0`:

* `local_unstable`: every point of the local disc
  `localDisc r ρ n = {(u, ψ n u) : ‖u‖ ≤ ρ}` has a backward `f`-orbit staying in the local
  discs and contracting like `e^{-γ k}`;
* `mem_localDisc_of_orbit`: conversely any point with a backward `f`-orbit in the
  `ρ`-ball with `‖z k‖ ≤ C e^{-γ k}` lies in the local disc (characterisation/uniqueness);
* `local_backward_contraction`: two such backward orbits approach at rate `e^{-γ}`.
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal
open Metric

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Dominated system obtained from `C¹` perturbations `g n` that are only controlled on the
closed `ρ`-ball (`‖D g n‖ ≤ δ` there), via the radial-retraction cutoff. Its Lipschitz
constant is `2 δ`. -/
def ofC1 (A : ℤ → U ≃L[ℝ] U) (B : ℤ → S →L[ℝ] S) (a b : ℝ)
    (inv_bound : ∀ n, ‖((A n).symm : U →L[ℝ] U)‖ ≤ Real.exp (-a))
    (B_bound : ∀ n, ‖B n‖ ≤ Real.exp b)
    (g : ℤ → U × S → U × S) {ρ : ℝ} (hρ : 0 ≤ ρ) (δ : ℝ≥0)
    (hdiff : ∀ n, ∀ x ∈ closedBall (0 : U × S) ρ, DifferentiableAt ℝ (g n) x)
    (hbound : ∀ n, ∀ x ∈ closedBall (0 : U × S) ρ, ‖fderiv ℝ (g n) x‖₊ ≤ δ)
    (hg0 : ∀ n, g n 0 = 0) : DominatedSystem U S where
  A := A
  B := B
  h n := g n ∘ radialRetraction ρ
  a := a
  b := b
  δ := 2 * δ
  inv_bound := inv_bound
  B_bound := B_bound
  h_lip n := (lipschitz_extension_of_fderiv hρ (hdiff n) (hbound n)).1
  h_zero n := by simp [radialRetraction_zero hρ, hg0]

theorem ofC1_F (A : ℤ → U ≃L[ℝ] U) (B : ℤ → S →L[ℝ] S) (a b : ℝ)
    (inv_bound : ∀ n, ‖((A n).symm : U →L[ℝ] U)‖ ≤ Real.exp (-a))
    (B_bound : ∀ n, ‖B n‖ ≤ Real.exp b)
    (g : ℤ → U × S → U × S) {ρ : ℝ} (hρ : 0 ≤ ρ) (δ : ℝ≥0)
    (hdiff : ∀ n, ∀ x ∈ closedBall (0 : U × S) ρ, DifferentiableAt ℝ (g n) x)
    (hbound : ∀ n, ∀ x ∈ closedBall (0 : U × S) ρ, ‖fderiv ℝ (g n) x‖₊ ≤ δ)
    (hg0 : ∀ n, g n 0 = 0) (n : ℤ) (p : U × S) (hp : ‖p‖ ≤ ρ) :
    (ofC1 A B a b inv_bound B_bound g hρ δ hdiff hbound hg0).F n p =
      (A n p.1, B n p.2) + g n p := by
  simp [F, ofC1, radialRetraction_of_le hp]
  rfl

variable [CompleteSpace U] [CompleteSpace S] {sys : DominatedSystem U S}

/-- The local unstable disc of radius `ρ` at time `n`. -/
def localDisc (r : sys.Rate) (ρ : ℝ) (n : ℤ) : Set (U × S) :=
  {p | ‖p.1‖ ≤ ρ ∧ p.2 = graphMap r n p.1}

theorem localDisc_eq_image (r : sys.Rate) (ρ : ℝ) (n : ℤ) :
    localDisc r ρ n = (fun u : U => (u, graphMap r n u)) '' closedBall (0 : U) ρ := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, by simpa using h1, Prod.ext rfl h2.symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by simpa using hu, rfl⟩

theorem norm_eq_of_mem_localDisc {r : sys.Rate} {ρ : ℝ} {n : ℤ} {p : U × S}
    (hp : p ∈ localDisc r ρ n) : ‖p‖ = ‖p.1‖ := by
  rw [Prod.norm_def, hp.2]
  exact max_eq_left (sys.norm_graphMap_le r n p.1)

theorem mem_unstableSet_of_mem_localDisc {r : sys.Rate} {ρ : ℝ} {n : ℤ} {p : U × S}
    (hp : p ∈ localDisc r ρ n) : p ∈ sys.unstableSet r.γ n :=
  (sys.mem_unstableSet_iff r n p).2 hp.2

/-- **Local unstable manifold theorem (existence of backward orbits in the discs).** -/
theorem local_unstable (r : sys.Rate) (hγ : 0 ≤ r.γ) {ρ : ℝ} (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = sys.F n p) (n : ℤ) {p : U × S}
    (hp : p ∈ localDisc r ρ n) :
    ∃ z : ℕ → U × S, z 0 = p ∧ (∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) ∧
      (∀ k : ℕ, z k ∈ localDisc r ρ (n - k)) ∧
      ∀ k : ℕ, ‖z k‖ ≤ Real.exp (-(r.γ * k)) * ‖p‖ := by
  obtain ⟨z, rfl, hz, hg⟩ := mem_unstableSet_of_mem_localDisc hp
  have h0 : sys.IsBackwardOrbit n (fun _ => (0 : U × S)) := fun k => sys.F_zero _
  have g0 : GrowthBounded r.γ (fun _ => (0 : U × S)) := ⟨0, fun k => by simp⟩
  have hdec : ∀ k : ℕ, ‖z k‖ ≤ Real.exp (-(r.γ * k)) * ‖z 0‖ := fun k => by
    simpa using sys.backward_contraction' r hz hg h0 g0 k
  have hball : ∀ k : ℕ, ‖z k‖ ≤ ρ := fun k => by
    have e1 : Real.exp (-(r.γ * k)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
    calc ‖z k‖ ≤ Real.exp (-(r.γ * k)) * ‖z 0‖ := hdec k
      _ ≤ 1 * ‖z 0‖ := mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
      _ = ‖(z 0).1‖ := by rw [one_mul, norm_eq_of_mem_localDisc hp]
      _ ≤ ρ := hp.1
  refine ⟨z, rfl, fun k => by rw [hf _ _ (hball (k + 1))]; exact hz k, fun k => ?_, hdec⟩
  refine ⟨(norm_fst_le (z k)).trans (hball k), ?_⟩
  exact (sys.mem_unstableSet_iff r _ _).1 (sys.orbit_mem_unstableSet hz hg k)

/-- **Characterisation of the local disc.** A point admitting a backward `f`-orbit that
stays in the `ρ`-ball and satisfies `‖z k‖ ≤ C e^{-γ k}` lies in the local disc. -/
theorem mem_localDisc_of_orbit (r : sys.Rate) {ρ : ℝ} (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = sys.F n p) {n : ℤ} {z : ℕ → U × S}
    (horb : ∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) (hball : ∀ k, ‖z k‖ ≤ ρ)
    (hg : GrowthBounded r.γ z) : z 0 ∈ localDisc r ρ n := by
  have hz : sys.IsBackwardOrbit n z := fun k => by rw [← hf _ _ (hball (k + 1))]; exact horb k
  refine ⟨(norm_fst_le (z 0)).trans (hball 0), ?_⟩
  exact (sys.mem_unstableSet_iff r n _).1 ⟨z, rfl, hz, hg⟩

omit [CompleteSpace U] [CompleteSpace S] in
/-- **Local backward contraction.** -/
theorem local_backward_contraction (r : sys.Rate) {ρ : ℝ} (f : ℤ → U × S → U × S)
    (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = sys.F n p) {n : ℤ} {z z' : ℕ → U × S}
    (horb : ∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) (hball : ∀ k, ‖z k‖ ≤ ρ)
    (hg : GrowthBounded r.γ z)
    (horb' : ∀ k : ℕ, f (n - k - 1) (z' (k + 1)) = z' k) (hball' : ∀ k, ‖z' k‖ ≤ ρ)
    (hg' : GrowthBounded r.γ z') (k : ℕ) :
    ‖z k - z' k‖ ≤ Real.exp (-(r.γ * k)) * ‖z 0 - z' 0‖ := by
  have hz : sys.IsBackwardOrbit n z := fun k => by rw [← hf _ _ (hball (k + 1))]; exact horb k
  have hz' : sys.IsBackwardOrbit n z' := fun k => by
    rw [← hf _ _ (hball' (k + 1))]; exact horb' k
  exact sys.backward_contraction' r hz hg hz' hg' k

end DominatedSystem
end RenormalisationCLT.PesinCore
