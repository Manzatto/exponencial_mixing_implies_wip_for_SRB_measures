import RenormalisationCLT.Pesin.Charts.FramePivots
import RenormalisationCLT.Pesin.Charts.LyapunovNorm

/-! Quantitative continuity of the determinant scores used to choose adapted bases. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

private theorem abs_prod_sub_prod_le {J : Type*} (s : Finset J) (a b : J → ℝ)
    {K e : ℝ} (hK : 1 ≤ K) (he : 0 ≤ e)
    (ha : ∀ j ∈ s, |a j| ≤ K) (hb : ∀ j ∈ s, |b j| ≤ K)
    (h : ∀ j ∈ s, |a j - b j| ≤ e) :
    |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| ≤ s.card * K ^ s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    let A := ∏ i ∈ s, a i
    let B := ∏ i ∈ s, b i
    have hB : |B| ≤ K ^ s.card := by
      dsimp [B]
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i ∈ s, K := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i hi => hb i (mem_insert_of_mem hi))
        _ = _ := by simp
    have hD : |A - B| ≤ s.card * K ^ s.card * e :=
      ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
        (fun i hi => h i (mem_insert_of_mem hi))
    calc
      |a j * A - b j * B| = |a j * (A - B) + (a j - b j) * B| := by congr 1; ring
      _ ≤ |a j| * |A - B| + |a j - b j| * |B| := by
        simpa only [abs_mul] using abs_add_le (a j * (A - B)) ((a j - b j) * B)
      _ ≤ K * (s.card * K ^ s.card * e) + e * K ^ s.card :=
        add_le_add (mul_le_mul (ha j (mem_insert_self _ _)) hD (abs_nonneg _) (zero_le_one.trans hK))
          (mul_le_mul (h j (mem_insert_self _ _)) hB (abs_nonneg _) he)
      _ ≤ _ := by
        rw [Nat.cast_succ, pow_succ]
        have hbase : 1 * (e * K ^ s.card) ≤ K * (e * K ^ s.card) :=
          mul_le_mul_of_nonneg_right hK (mul_nonneg he (pow_nonneg (zero_le_one.trans hK) _))
        calc
          _ = K * (s.card * K ^ s.card * e) + 1 * (e * K ^ s.card) := by ring
          _ ≤ K * (s.card * K ^ s.card * e) + K * (e * K ^ s.card) := add_le_add le_rfl hbase
          _ = _ := by ring

variable {d : ℕ}

private theorem abs_matrix_entry_le_opNorm (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have hentry : (act A v) i = A i j := by
    have h := Matrix.toEuclideanCLM_toLp A (Pi.single j (1 : ℝ))
    change act A v = _ at h
    rw [h]
    simp
  rw [← hentry, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (act A v) i).trans ((norm_act_le A v).trans_eq (by rw [hv, mul_one]))

/-- The determinant of a fixed choice of split columns has a polynomial
Lipschitz bound on operator-norm balls. -/
theorem abs_det_splitColumns_sub_le (P Q : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → Bool)
    {L : ℝ} (hL : 0 ≤ L) (hP : ‖P‖ ≤ L) (hQ : ‖Q‖ ≤ L) :
    |(splitColumns P b).det - (splitColumns Q b).det| ≤
      (d.factorial * d * (1 + L) ^ d) * ‖P - Q‖ := by
  let A := splitColumns P b
  let B := splitColumns Q b
  have hEntry (U : Matrix (Fin d) (Fin d) ℝ) (hU : ‖U‖ ≤ L) (i j : Fin d) :
      |splitColumns U b i j| ≤ 1 + L := by
    by_cases hb : b j = true
    · exact (show |splitColumns U b i j| ≤ L by
        simpa [hb] using (abs_matrix_entry_le_opNorm U i j).trans hU).trans
          (le_add_of_nonneg_left zero_le_one)
    · rw [splitColumns_apply, ite_eq_right hb]
      have hOne : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
        exact ContinuousLinearMap.norm_id_le
      exact (abs_matrix_entry_le_opNorm (1 - U) i j).trans
        ((norm_sub_le _ _).trans (add_le_add hOne hU))
  have hEntryDiff (i j : Fin d) : |A i j - B i j| ≤ ‖P - Q‖ := by
    have h := abs_matrix_entry_le_opNorm (P - Q) i j
    by_cases hb : b j = true
    · simpa [A, B, splitColumns_apply, hb] using h
    · have heq : A i j - B i j = -(P - Q) i j := by
        dsimp only [A, B]
        rw [splitColumns_apply, splitColumns_apply, ite_eq_right hb, ite_eq_right hb,
          Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply]
        ring
      rw [heq, abs_neg]
      exact h
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p : Equiv.Perm (Fin d), (d : ℝ) * (1 + L) ^ d * ‖P - Q‖ := by
      apply Finset.sum_le_sum
      intro p _
      rw [← mul_sub, abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        abs_prod_sub_prod_le Finset.univ (fun i => A (p i) i) (fun i => B (p i) i)
          (le_add_of_nonneg_right hL) (norm_nonneg (P - Q))
          (fun i _ => hEntry P hP _ _) (fun i _ => hEntry Q hQ _ _) (fun i _ => hEntryDiff _ _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring

end RenormalisationCLT.PesinCharts
