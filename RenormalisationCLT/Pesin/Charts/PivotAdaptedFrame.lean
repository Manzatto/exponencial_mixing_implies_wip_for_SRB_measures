import RenormalisationCLT.Pesin.Charts.SmoothPivotFrame
import RenormalisationCLT.Pesin.Charts.GramSchmidtSplitting
import RenormalisationCLT.Pesin.Charts.LyapunovGram

/-! A Lyapunov-orthonormal frame from a fixed nonsingular split pivot. -/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

set_option synthInstance.maxHeartbeats 100000

namespace RenormalisationCLT.PesinCharts

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d du ds : ℕ}

/-- Reindex a split pivot by the unstable and centre-stable coordinates. -/
def pivotIndex (b : Fin d → Bool)
    (hU : Fintype.card {i : Fin d // b i = true} = du)
    (hS : Fintype.card {i : Fin d // ¬ b i = true} = ds) : Fin du ⊕ Fin ds ≃ Fin d :=
  let eU : Fin du ≃ {i : Fin d // b i = true} :=
    Fintype.equivOfCardEq (Fintype.card_fin _ |>.trans hU.symm)
  let eS : Fin ds ≃ {i : Fin d // ¬ b i = true} :=
    Fintype.equivOfCardEq (Fintype.card_fin _ |>.trans hS.symm)
  (Equiv.sumCongr eU eS).trans (Equiv.sumCompl (fun i : Fin d => b i = true))

theorem pivotIndex_inl (b : Fin d → Bool)
    (hU : Fintype.card {i : Fin d // b i = true} = du)
    (hS : Fintype.card {i : Fin d // ¬ b i = true} = ds) (i : Fin du) :
    b (pivotIndex b hU hS (Sum.inl i)) = true :=
  (Fintype.equivOfCardEq (Fintype.card_fin _ |>.trans hU.symm) i :
    {i : Fin d // b i = true}).property

theorem pivotIndex_inr (b : Fin d → Bool)
    (hU : Fintype.card {i : Fin d // b i = true} = du)
    (hS : Fintype.card {i : Fin d // ¬ b i = true} = ds) (i : Fin ds) :
    ¬ b (pivotIndex b hU hS (Sum.inr i)) = true :=
  (Fintype.equivOfCardEq (Fintype.card_fin _ |>.trans hS.symm) i :
    {i : Fin d // ¬ b i = true}).property

private def pivotCoeff (z : Eu du × Eu ds) (j : Fin du ⊕ Fin ds) : ℝ :=
  j.elim (z.1 ·) (z.2 ·)

/-- The linear combination of the normalized pivot vectors in adapted coordinate order. -/
def pivotCombination (b : Fin d → Bool) (e : Fin du ⊕ Fin ds ≃ Fin d)
    (z : Mat d × Mat d) : (Eu du × Eu ds) →L[ℝ] Eu d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j, pivotCoeff v j • pivotFrameVector b (e j) z
      map_add' := by
        intro u v
        have h (j : Fin du ⊕ Fin ds) : pivotCoeff (u + v) j = pivotCoeff u j + pivotCoeff v j := by
          cases j <;> rfl
        simp only [h, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        have h (j : Fin du ⊕ Fin ds) : pivotCoeff (r • u) j = r * pivotCoeff u j := by
          cases j <;> rfl
        simp only [h, mul_smul, Finset.smul_sum, RingHom.id_apply] }

private theorem pivotCombination_apply (b : Fin d → Bool) (e : Fin du ⊕ Fin ds ≃ Fin d)
    (z : Mat d × Mat d) (v : Eu du × Eu ds) :
    pivotCombination b e z v = ∑ j, pivotCoeff v j • pivotFrameVector b (e j) z := rfl

/-- Uniform differences between the normalized pivot vectors bound the
operator norm difference between their linear combinations. -/
theorem norm_pivotCombination_sub_le (b : Fin d → Bool) (e : Fin du ⊕ Fin ds ≃ Fin d)
    (z w : Mat d × Mat d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖pivotFrameVector b i z - pivotFrameVector b i w‖ ≤ B) :
    ‖pivotCombination b e z - pivotCombination b e w‖ ≤ (d : ℝ) * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hCoeff (j : Fin du ⊕ Fin ds) : |pivotCoeff v j| ≤ ‖v‖ := by
    cases j with
    | inl i =>
      exact (PiLp.norm_apply_le v.1 i).trans (le_max_left _ _)
    | inr i =>
      exact (PiLp.norm_apply_le v.2 i).trans (le_max_right _ _)
  rw [sub_apply, pivotCombination_apply, pivotCombination_apply,
    ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub, ← Real.norm_eq_abs] at hCoeff ⊢
  calc
    _ ≤ ∑ j : Fin du ⊕ Fin ds, ‖pivotCoeff v j •
      (pivotFrameVector b (e j) z - pivotFrameVector b (e j) w)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin du ⊕ Fin ds, ‖v‖ * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (hCoeff j) (h (e j)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin, nsmul_eq_mul]
      ring

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X}
  {A : X → Mat d} {lam ε : ℝ} (D : LyapunovLinearData T μ A lam ε du ds)

/-- At a regular point the normalized pivot frame realizes the Lyapunov norm
and the unstable and centre-stable projections. -/
theorem exists_pivot_adaptedFrame (hA : ∀ x, (A x).det ≠ 0) (hε : 0 < ε) (hd : du + ds = d)
    (x : D.reg) (b : Fin d → Bool) (hb : (splitColumns (D.projection x) b).det ≠ 0) :
    let hCard := splitPivotVector_card D x hd hb
    let e := pivotIndex b hCard.1 hCard.2
    let z := (D.projection x, lyapGram A D.projection T lam ε x)
    ∃ Q : (Eu du × Eu ds) ≃L[ℝ] Eu d,
      (Q : (Eu du × Eu ds) →L[ℝ] Eu d) = pivotCombination b e z ∧
      (∀ u, act (D.projection x) (Q (u, 0)) = Q (u, 0)) ∧
      (∀ s, act (D.projection x) (Q (0, s)) = 0) ∧
      ∀ v, lyapNorm A D.projection T (lam - ε) ε x (Q v) = Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  classical
  intro hCard e z
  let L := pivotCombination b e z
  have hIn : MapsTo T D.reg D.reg := fun y hy => (D.apply_mem_reg_iff y).mpr hy
  have hOut : MapsTo T.symm D.reg D.reg := fun y hy => (D.apply_mem_reg_iff _).mp
    (by simpa only [MeasurableEquiv.apply_symm_apply] using hy)
  have hSum := summable_lyapGramTerm hIn hOut hA D.projection_idem D.projection_comm
    D.finerLyapEstimates hε x.property (zero_le_one.trans (D.one_le_K x))
  let G := matrixCLM z.2
  have hForm (v : Eu d) : gramScalar G v v = lyapNorm A D.projection T (lam - ε) ε x v ^ 2 := by
    change ⟪v, matrixCLM (lyapGram A D.projection T lam ε x) v⟫_ℝ = _
    rw [matrixCLM_apply]
    exact inner_lyapGram_eq_lyapNorm_sq hSum v
  have hSymm (u v : Eu d) : gramScalar G u v = gramScalar G v u := by
    have hAdj : G.adjoint = G := by
      change (matrixCLM (lyapGram A D.projection T lam ε x)).adjoint = _
      rw [matrixCLM_apply]
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) (lyapGram A D.projection T lam ε x)) = _
      rw [← map_star, star_lyapGram]
      rfl
    calc
      gramScalar G u v = ⟪u, G.adjoint v⟫_ℝ := by rw [hAdj]; rfl
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]; rfl
  have hPos (v : Eu d) (hv : v ≠ 0) : 0 < gramScalar G v v := by
    rw [hForm]
    have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h := (D.lyapEstimates x x.property).2.1 v
    have hn : 0 < lyapNorm A D.projection T (lam - ε) ε x v :=
      pos_of_mul_pos_right (hNorm.trans_le h) (Real.sqrt_nonneg _)
    exact pow_pos hn _
  let v := splitPivotVector z.1 b
  have hGS := gramSchmidtNormedWith_spec G v hSymm hPos (splitPivotVector_independent hb)
  let q (j : Fin du ⊕ Fin ds) := pivotFrameVector b (e j) z
  have hOrtho (i j : Fin du ⊕ Fin ds) : gramScalar G (q i) (q j) = if i = j then 1 else 0 := by
    have h := hGS.2.1 (e i) (e j)
    simpa only [Equiv.apply_eq_iff_eq, q, pivotFrameVector, v, G] using h
  have hNorm (v' : Eu du × Eu ds) :
      lyapNorm A D.projection T (lam - ε) ε x (L v') = Real.sqrt (‖v'.1‖ ^ 2 + ‖v'.2‖ ^ 2) := by
    have hEq := gramScalar_sum_orthonormal G q hOrtho (pivotCoeff v')
    change gramScalar G (L v') (L v') = _ at hEq
    rw [hForm, Fintype.sum_sum_type] at hEq
    change _ = (∑ j, (v'.1 j) ^ 2) + ∑ j, (v'.2 j) ^ 2 at hEq
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq] at hEq
    rw [← hEq]
    exact (Real.sqrt_sq (show 0 ≤ lyapNorm A D.projection T (lam - ε) ε x (L v') from
      Real.sqrt_nonneg _)).symm
  have hInjective : Function.Injective L := by
    intro u v huv
    have hz : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h := hNorm (u - v)
    rw [hz] at h
    have h0 : lyapNorm A D.projection T (lam - ε) ε x 0 = 0 := by simp [lyapNorm, lyapSq, wsum]
    rw [h0, eq_comm, Real.sqrt_eq_zero (by positivity)] at h
    have hu : ‖(u - v).1‖ = 0 := by nlinarith [sq_nonneg ‖(u - v).2‖]
    have hv : ‖(u - v).2‖ = 0 := by nlinarith [sq_nonneg ‖(u - v).1‖]
    exact sub_eq_zero.mp (Prod.ext (norm_eq_zero.mp hu) (norm_eq_zero.mp hv))
  let Q := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hInjective)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((D.frame x).toLinearEquiv.finrank_eq)).mp hInjective))
  have hProj (j : Fin d) : act (D.projection x) (pivotFrameVector b j z) =
      if b j then pivotFrameVector b j z else 0 := by
    exact map_gramSchmidtNormedWith_of_orthogonal (Matrix.toEuclideanCLM (𝕜 := ℝ) (D.projection x))
      G v b (act_projection_splitPivotVector (D.projection_idem x x.property))
      (fun u v hu hv => by
        change ⟪u, matrixCLM (lyapGram A D.projection T lam ε x) v⟫_ℝ = 0
        rw [matrixCLM_apply]
        exact inner_lyapGram_eq_zero_of_mem_summands hSum hu hv) hSymm j
  refine ⟨Q, ContinuousLinearEquiv.coe_ofBijective _ _ _, ?_, ?_, hNorm⟩
  · intro u
    change act (D.projection x) (L (u, 0)) = L (u, 0)
    rw [pivotCombination_apply, Fintype.sum_sum_type]
    simp only [pivotCoeff, Sum.elim_inl, Sum.elim_inr, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) _ _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, show Matrix.toEuclideanCLM (𝕜 := ℝ) (D.projection x) (pivotFrameVector b (e (Sum.inl i)) z)
      = pivotFrameVector b (e (Sum.inl i)) z from (hProj _).trans (ite_eq_left (pivotIndex_inl b hCard.1 hCard.2 i))]
  · intro s
    change act (D.projection x) (L (0, s)) = 0
    rw [pivotCombination_apply, Fintype.sum_sum_type]
    simp only [pivotCoeff, Sum.elim_inl, Sum.elim_inr, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) _ _ = _
    rw [map_sum]
    simp_rw [map_smul]
    have hz (i : Fin ds) : Matrix.toEuclideanCLM (𝕜 := ℝ) (D.projection x) (pivotFrameVector b (e (Sum.inr i)) z) = 0 :=
      (hProj _).trans (ite_eq_right (pivotIndex_inr b hCard.1 hCard.2 i))
    simp only [hz, smul_zero, Finset.sum_const_zero]

end RenormalisationCLT.PesinCharts
