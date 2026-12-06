import RenormalisationCLT.Pesin.Charts.GramSchmidtOrthogonality

/-! Orthogonalization preserves the two orthogonal summands of the Lyapunov form. -/

open Set
open scoped InnerProductSpace

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- Gram–Schmidt preserves the summand associated with each vector if the
summands are mutually orthogonal for the given quadratic form. -/
theorem map_gramSchmidtWith_of_orthogonal (P G : V →L[ℝ] V)
    (f : Fin k → V) (b : Fin k → Bool) (hP : ∀ i, P (f i) = if b i then f i else 0)
    (hOrtho : ∀ u v, P u = u → P v = 0 → gramScalar G u v = 0)
    (hSymm : ∀ u v, gramScalar G u v = gramScalar G v u) (i : Fin k) :
    P (gramSchmidtWith G f i) = if b i then gramSchmidtWith G f i else 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let g := gramSchmidtWith G f
    let a (j : Set.Iio i) := gramScalar G (g j) (f i) / gramScalar G (g j) (g j)
    have hEq : g i = f i - ∑ j : Set.Iio i, a j • g j := gramSchmidtWith.eq_1 _ _ _
    have hTerm (j : Set.Iio i) : P (a j • g j) = if b i then a j • g j else 0 := by
      have hrec : P (g j) = if b j then g j else 0 := ih j j.property
      rw [map_smul]
      cases hi : b i <;> cases hj : b j
      · simp only [hj, Bool.false_eq_true, ite_false] at hrec
        simp [hrec]
      · have h₁ : P (f i) = 0 := by simpa [hi] using hP i
        have h₂ : P (g j) = g j := by simpa [hj] using hrec
        have h₀ : a j = 0 := by
          dsimp only [a]
          rw [hOrtho _ _ h₂ h₁, zero_div]
        simp [h₀]
      · have h₁ : P (f i) = f i := by simpa [hi] using hP i
        have h₂ : P (g j) = 0 := by simpa [hj] using hrec
        have h₀ : a j = 0 := by
          dsimp only [a]
          rw [hSymm _ (f i), hOrtho _ _ h₁ h₂, zero_div]
        simp [h₀]
      · simp only [hj, ite_true] at hrec
        simp [hrec]
    change P (g i) = _
    rw [hEq, map_sub, map_sum, hP i]
    simp_rw [hTerm]
    cases hi : b i
    · simp
    · simpa only [hi, ite_true] using hEq.symm

/-- Normalization preserves the projection identities of each orthogonalized vector. -/
theorem map_gramSchmidtNormedWith_of_orthogonal (P G : V →L[ℝ] V)
    (f : Fin k → V) (b : Fin k → Bool) (hP : ∀ i, P (f i) = if b i then f i else 0)
    (hOrtho : ∀ u v, P u = u → P v = 0 → gramScalar G u v = 0)
    (hSymm : ∀ u v, gramScalar G u v = gramScalar G v u) (i : Fin k) :
    P (gramSchmidtNormedWith G f i) = if b i then gramSchmidtNormedWith G f i else 0 := by
  rw [gramSchmidtNormedWith, map_smul, map_gramSchmidtWith_of_orthogonal P G f b hP hOrtho hSymm]
  cases hi : b i <;> simp

/-- The squared norm of a linear combination of orthonormal vectors is the
sum of the squares of its coordinates. -/
theorem gramScalar_sum_orthonormal {J : Type*} [Fintype J] [DecidableEq J]
    (G : V →L[ℝ] V) (v : J → V)
    (h : ∀ i j, gramScalar G (v i) (v j) = if i = j then 1 else 0) (z : J → ℝ) :
    gramScalar G (∑ j, z j • v j) (∑ j, z j • v j) = ∑ j, z j ^ 2 := by
  have hInner (i j : J) : ⟪v i, G (v j)⟫_ℝ = if i = j then 1 else 0 := h i j
  unfold gramScalar
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    hInner, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_two]

end RenormalisationCLT.PesinCharts
