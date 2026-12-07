import RenormalisationCLT.Basic
import RenormalisationCLT.CitedProofs.Lemma23
import RenormalisationCLT.CitedProofs.Billingsley35
import RenormalisationCLT.CitedProofs.Coboundary
import RenormalisationCLT.CitedProofs.Tightness
import RenormalisationCLT.CitedProofs.MaximalWeighted

/-!
# Results cited in the paper, stated as axioms

The results which the paper quotes from the literature, and which can be stated in Mathlib's
language, with the numbering of the paper.  In Phase 1 of the formalisation they were `axiom`s;
they are now all proved (in `RenormalisationCLT/CitedProofs/`), in some cases in the special case
used in the paper, as recorded in the docstrings.

Pesin theory, SRB measures and Maldonado's construction (Theorems 5.1, 5.4 and 5.6, Propositions 5.7 and 5.8)
and the result of Dolgopyat–Kanigowski–Rodriguez Hertz (Theorem 7.5) involve objects which do not
exist in Mathlib (Lyapunov exponents, unstable manifolds, conditional measures on them).  They
cannot be stated as axioms without first defining these objects, and an axiom about undefined
objects could make the theory inconsistent.  They enter instead through the hypothesis
structures `SRBInput`/`SRBMeasure` of `RenormalisationCLT.Basic`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

/-- The values of a path on the dyadic grid `{i 2^{-r} ; 0 ≤ i ≤ 2^r}`. -/
def dyadicGrid (r : ℕ) (w : PathSpace) : Fin (2 ^ r + 1) → ℝ :=
  fun i => ev w ((i : ℝ) / 2 ^ r)

/-- **Lemma 2.3** (Billingsley, *Convergence of Probability Measures*, Example 1.3).
Two probabilities on the path space with the same finite-dimensional distributions at dyadic times
are equal.  (Every finite set of dyadic times lies in one dyadic grid, so this is the statement of
the paper.) -/
theorem Lemma_2_3 (P Q : Measure PathSpace) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ r : ℕ, P.map (dyadicGrid r) = Q.map (dyadicGrid r)) : P = Q :=
  CitedProofs.Lemma_2_3_proof P Q h

/-- **Theorem 2.7** (Dolgopyat–Dong–Kanigowski–Nándori, Proposition 9.1).  If the Birkhoff sums
of a centred `A ∈ L²` under an invertible measure preserving map are bounded in `L²`, then `A` is
an `L²` coboundary. -/
theorem Theorem_2_7.{u} {Y : Type u} [MeasurableSpace Y] (m : Measure Y) [IsProbabilityMeasure m]
    (F : Y ≃ᵐ Y) (hF : MeasurePreserving F m m) (A : Y → ℝ) (hA : MemLp A 2 m)
    (hA0 : ∫ y, A y ∂m = 0)
    (hbdd : ∃ C : ℝ, ∀ N : ℕ, ∫ y, (∑ n ∈ Finset.range N, A (F^[n] y)) ^ 2 ∂m ≤ C) :
    ∃ B : Y → ℝ, MemLp B 2 m ∧ A =ᵐ[m] fun y => B (F y) - B y :=
  CitedProofs.Theorem_2_7_proof m F hF A hA hA0 hbdd

/-- **Theorem 3.1** (Billingsley, *Convergence of Probability Measures*, Theorem 10.2, with
exponents `α = β = 1`), in the special case of constant weights `u_l = v` used for (3.3).  The
summands are indexed by `0 ≤ l < n` and `S_k = ∑_{l < k} ξ_l`. -/
theorem Theorem_3_1.{u} : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
      (ξ : ℕ → Ω → ℝ) (v : ℝ), (∀ l, Measurable (ξ l)) → 0 ≤ v →
      (∀ t : ℝ, 0 < t → ∀ i j : ℕ, i ≤ j → j ≤ n →
        P {ω | t ≤ |∑ l ∈ Finset.Ico i j, ξ l ω|} ≤
          ENNReal.ofReal ((∑ l ∈ Finset.Ico i j, (fun _ : ℕ => v) l) ^ 2 / t ^ 4)) →
      ∀ t : ℝ, 0 < t →
        P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun k => |∑ l ∈ Finset.range k, ξ l ω|)} ≤
          ENNReal.ofReal (K₀ * (∑ l ∈ Finset.range n, (fun _ : ℕ => v) l) ^ 2 / t ^ 4) :=
  by
    obtain ⟨K, hK, hWeighted⟩ := CitedProofs.Theorem_3_1.{u}
    refine ⟨K, hK, ?_⟩
    intro Ω _ P _ n ξ v _ hv
    exact hWeighted P n ξ (fun _ => v) (fun _ => hv)

/-- **Theorem 4.4** (Billingsley, *Convergence of Probability Measures* (1968), Theorem 12.3),
stated for the laws `P n` of the random elements `X_n` of `𝒞⁰([0,1], ℝ)`, in the special case used
in Corollary 4.5: `X_n(0) = 0`, `κ = 4`, `θ = 2` and `F(t) = C t`. -/
theorem Theorem_4_4 (P : ℕ → Measure PathSpace) [∀ n, IsProbabilityMeasure (P n)] (C : ℝ)
    (h0 : ∀ n, ∀ᵐ w ∂(P n), w 0 = 0)
    (hinc : ∀ n, ∀ t₁ t₂ : I, ∀ t : ℝ, 0 < t →
      P n {w | t ≤ |w t₂ - w t₁|} ≤
        ENNReal.ofReal (t ^ (-(4 : ℝ)) * |C * (t₂ : ℝ) - C * (t₁ : ℝ)| ^ (2 : ℝ))) :
    IsTightMeasureSet (range P) :=
  CitedProofs.Theorem_4_4_special P C h0 hinc

/-- (Billingsley, *Convergence of Probability Measures* (1999), Theorem 3.4), used in the proof
of Lemma 4.11: moments are lower semicontinuous under weak convergence. -/
theorem Billingsley_Theorem_3_4 {ν : ℕ → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 ν')) (p : ℝ) (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂(ν' : Measure ℝ) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂(ν n : Measure ℝ)) atTop :=
  CitedProofs.Billingsley_Theorem_3_4_proof h p hp

/-- (Billingsley, *Convergence of Probability Measures* (1999), Theorem 3.5), used in the proof
of Lemma 4.11, in the special case of uniformly bounded fourth moments, which gives the uniform
integrability of `x` and `x²`. -/
theorem Billingsley_Theorem_3_5 {ν : ℕ → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 ν')) (C : ℝ)
    (hint : ∀ n, Integrable (fun x : ℝ => x ^ 4) (ν n : Measure ℝ))
    (hC : ∀ n, ∫ x, x ^ 4 ∂(ν n : Measure ℝ) ≤ C) :
    Tendsto (fun n => ∫ x, x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(ν' : Measure ℝ))) ∧
    Tendsto (fun n => ∫ x, x ^ 2 ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, x ^ 2 ∂(ν' : Measure ℝ))) :=
  CitedProofs.Billingsley_Theorem_3_5_proof h C hint hC


end RenormalisationCLT
