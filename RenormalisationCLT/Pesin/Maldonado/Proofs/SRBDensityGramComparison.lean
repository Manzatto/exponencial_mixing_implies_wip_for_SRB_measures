import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityChartMetric

/-! Quantitative comparison of the norms on tangent spaces read in one chart. -/

open Set Manifold Bundle
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {P F G : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private theorem norm_sq_eq_gram_sum (L : P →L[ℝ] F) (w : P) :
    let b := stdOrthonormalBasis ℝ P
    ‖L w‖ ^ 2 = ∑ i, ∑ j, b.repr w i * b.repr w j * inner ℝ (L (b i)) (L (b j)) := by
  let b := stdOrthonormalBasis ℝ P
  change ‖L w‖ ^ 2 = ∑ i, ∑ j, b.repr w i * b.repr w j * inner ℝ (L (b i)) (L (b j))
  have hSum : L w = ∑ i, b.repr w i • L (b i) := by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  rw [← real_inner_self_eq_norm_sq, hSum]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [real_inner_comm (L (b j)) (L (b i))]

/-- A bound on the entries of the difference of two Gram matrices yields
a quadratic-form bound. The maps may take values in different fibers. -/
theorem abs_norm_sq_sub_le_of_gram_entries
    (L : P →L[ℝ] F) (N : P →L[ℝ] G) {Δ : ℝ}
    (hGram : let b := stdOrthonormalBasis ℝ P
      ∀ i j, |inner ℝ (L (b i)) (L (b j)) - inner ℝ (N (b i)) (N (b j))| ≤ Δ)
    (w : P) :
    |‖L w‖ ^ 2 - ‖N w‖ ^ 2| ≤ Δ * (Module.finrank ℝ P : ℝ) ^ 2 * ‖w‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ P
  let d := Module.finrank ℝ P
  let z (i : Fin d) := b.repr w i
  let H (i j : Fin d) := inner ℝ (L (b i)) (L (b j)) - inner ℝ (N (b i)) (N (b j))
  have hz (i : Fin d) : |z i| ≤ ‖w‖ := by
    simpa only [z, Real.norm_eq_abs, b.repr.norm_map] using
      (PiLp.norm_apply_le (b.repr w) i)
  rw [norm_sq_eq_gram_sum L w, norm_sq_eq_gram_sum N w]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  change |∑ i, ∑ j, z i * z j * H i j| ≤ Δ * (d : ℝ) ^ 2 * ‖w‖ ^ 2
  calc
    _ ≤ ∑ i, |∑ j, z i * z j * H i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j : Fin d, Δ * ‖w‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (‖w‖ * ‖w‖) * Δ :=
          mul_le_mul (mul_le_mul (hz i) (hz j) (abs_nonneg _) (norm_nonneg _))
            (hGram i j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- On a collared compact part of a chart, the pulled-back squared length
varies Lipschitz continuously with a factor proportional to the squared
norm of the same coordinate vector. -/
theorem exists_gram_norm_sq_dist_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : P → M} {U K : Set P} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, P) I 2 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L ≥ (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ∀ w : P,
      |‖plaqueTangentMap I f x w‖ ^ 2 - ‖plaqueTangentMap I f y w‖ ^ 2| ≤
        L * dist x y * ‖w‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_lipschitzOn_gram_plaqueTangentMap hU hf hK hKU
  let d := Module.finrank ℝ P
  refine ⟨(C : ℝ) * (d : ℝ) ^ 2, by positivity, ?_⟩
  intro x hx y hy w
  have hGram (i j : Fin d) := (hC i j).dist_le_mul x hx y hy
  simp only [Real.dist_eq] at hGram
  exact (abs_norm_sq_sub_le_of_gram_entries (plaqueTangentMap I f x) (plaqueTangentMap I f y)
    hGram w).trans_eq (by ring)

/-- A lower metric bound converts variation of squared lengths into
relative variation of lengths. The square of the conorm appears in the
denominator. -/
theorem norm_le_mul_norm_of_norm_sq_sub_le
    (L : P →L[ℝ] F) (N : P →L[ℝ] G) {m Δ : ℝ} (hm : 0 < m) (hΔ : 0 ≤ Δ)
    {w : P} (hN : m * ‖w‖ ≤ ‖N w‖)
    (hSq : |‖L w‖ ^ 2 - ‖N w‖ ^ 2| ≤ Δ * ‖w‖ ^ 2) :
    ‖L w‖ ≤ (1 + Δ / m ^ 2) * ‖N w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hN' : 0 < ‖N w‖ := (mul_pos hm hw').trans_le hN
  by_cases h : ‖L w‖ ≤ ‖N w‖
  · exact h.trans (le_mul_of_one_le_left hN'.le
      (le_add_of_nonneg_right (div_nonneg hΔ (sq_nonneg m))))
  have hDiff : 0 ≤ ‖L w‖ - ‖N w‖ := sub_nonneg.mpr (le_of_not_ge h)
  have h₁ : (‖L w‖ - ‖N w‖) * (m * ‖w‖) ≤ Δ * ‖w‖ ^ 2 := by
    calc
      _ ≤ (‖L w‖ - ‖N w‖) * (‖L w‖ + ‖N w‖) :=
        mul_le_mul_of_nonneg_left (hN.trans (le_add_of_nonneg_left (norm_nonneg _))) hDiff
      _ = ‖L w‖ ^ 2 - ‖N w‖ ^ 2 := by ring
      _ ≤ _ := (le_abs_self _).trans hSq
  have h₂ : (‖L w‖ - ‖N w‖) * m ≤ Δ * ‖w‖ := by
    apply le_of_mul_le_mul_right _ hw'
    nlinarith only [h₁]
  have h₃ : ‖L w‖ - ‖N w‖ ≤ Δ / m ^ 2 * ‖N w‖ := by
    calc
      _ ≤ Δ * ‖w‖ / m := (le_div_iff₀ hm).mpr h₂
      _ = Δ / m ^ 2 * (m * ‖w‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  linarith only [h₃]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
