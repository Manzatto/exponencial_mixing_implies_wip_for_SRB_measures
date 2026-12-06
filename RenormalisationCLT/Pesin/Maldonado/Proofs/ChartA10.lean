import RenormalisationCLT.Pesin.Maldonado.ChartIteration
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartB_A10Det

/-!
# Distortion of the projected unstable Jacobian

The projected determinant factors into the determinants of the horizontal blocks along
the derivative cocycle. Its logarithmic distortion is bounded by the derivative
variation and the variation of the graph slopes.
-/

open MeasureTheory Set
open scoped ContDiff NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore PesinCore.DominatedSystem ChartBA10

variable {du ds : ℕ}

private theorem norm_blockM_sub {S : DominatedSystem (Eu du) (Eu ds)}
    (n : ℤ) (D D' : Coord du ds →L[ℝ] Coord du ds) (L L' : Eu du →L[ℝ] Eu ds)
    (hD' : ‖D'‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) :
    ‖S.blockM n D L - S.blockM n D' L'‖ ≤ ‖D - D'‖ + S.δ * ‖L - L'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let p : Coord du ds := (u, L u)
  let p' : Coord du ds := (u, L' u)
  have hp : ‖p‖ = ‖u‖ := norm_graph_vec hL u
  have hpp : ‖p - p'‖ = ‖(L - L') u‖ := by
    change max ‖u - u‖ ‖L u - L' u‖ = ‖(L - L') u‖
    simp [sub_apply]
  have he : D p - D' p' = (D - D') p + D' (p - p') := by simp only [sub_apply, map_sub]; abel
  have hproj : (S.blockM n D L - S.blockM n D' L') u = (D p - D' p').1 := by
    simp [sub_apply, blockM_apply, p, p']
  rw [hproj, he]
  calc
    _ ≤ ‖(D - D') p + D' (p - p')‖ := norm_fst_le _
    _ ≤ ‖(D - D') p‖ + ‖D' (p - p')‖ := norm_add_le _ _
    _ ≤ ‖D - D'‖ * ‖u‖ + (S.δ : ℝ) * (‖L - L'‖ * ‖u‖) := by
      apply add_le_add
      · simpa only [hp] using (D - D').le_opNorm p
      · refine (D'.le_opNorm (p - p')).trans (mul_le_mul hD' ?_ (norm_nonneg _) S.δ.coe_nonneg)
        rw [hpp]
        exact (L - L').le_opNorm u
    _ = _ := by ring

private theorem log_cdet_blockM_sub {S : DominatedSystem (Eu du) (Eu ds)}
    (r : S.Rate) (n : ℤ) (D D' : Coord du ds →L[ℝ] Coord du ds) (L L' : Eu du →L[ℝ] Eu ds)
    (hD : ‖D‖ ≤ S.δ) (hD' : ‖D'‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (hL' : ‖L'‖ ≤ 1) :
    |Real.log (|cdet (S.blockM n D L)|) - Real.log (|cdet (S.blockM n D' L')|)| ≤
      du / S.lam * (‖D - D'‖ + S.δ * ‖L - L'‖) :=
  (abs_log_cdet_sub_le _ _ r.pos (blockM_lower hD hL) (blockM_lower hD' hL')).trans
    (mul_le_mul_of_nonneg_left (norm_blockM_sub n D D' L L' hD' hL)
      (div_nonneg (Nat.cast_nonneg _) r.pos.le))

private def forwardSlope (S : DominatedSystem (Eu du) (Eu ds))
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds) :
    ℕ → Eu du →L[ℝ] Eu ds
  | 0 => L
  | n + 1 => S.graphTransform n (D n) (forwardSlope S D L n)

private theorem forwardSlope_norm_le (S : DominatedSystem (Eu du) (Eu ds)) (r : S.Rate)
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds)
    (hD : ∀ n, ‖D n‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (n : ℕ) :
    ‖forwardSlope S D L n‖ ≤ 1 := by
  induction n with
  | zero => exact hL
  | succ n ih => exact norm_graphTransform_le r (hD n) ih

private theorem forwardSlope_sub_le
    (S : DominatedSystem (Eu du) (Eu ds)) (r : S.Rate)
    (D D' : ℕ → Coord du ds →L[ℝ] Coord du ds) (L L' : Eu du →L[ℝ] Eu ds)
    (hD : ∀ n, ‖D n‖ ≤ S.δ) (hD' : ∀ n, ‖D' n‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (hL' : ‖L'‖ ≤ 1)
    (n : ℕ) :
    ‖forwardSlope S D L n - forwardSlope S D' L' n‖ ≤
      S.theta ^ n * ‖L - L'‖ + (2 / S.lam) *
        ∑ j ∈ Finset.range n, S.theta ^ (n - 1 - j) * ‖D j - D' j‖ := by
  induction n with
  | zero => simp [forwardSlope]
  | succ n ih =>
    have h := norm_graphTransform_sub (n := (n : ℤ)) r (hD n) (hD' n)
      (forwardSlope_norm_le S r D L hD hL n) (forwardSlope_norm_le S r D' L' hD' hL' n)
    refine h.trans ?_
    have hθ := theta_nonneg r
    have hsum :
        (∑ j ∈ Finset.range (n + 1), S.theta ^ (n + 1 - 1 - j) * ‖D j - D' j‖) =
          S.theta * (∑ j ∈ Finset.range n, S.theta ^ (n - 1 - j) * ‖D j - D' j‖) + ‖D n - D' n‖ := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']
      ring
    calc
      _ ≤ 2 / S.lam * ‖D n - D' n‖ + S.theta *
          (S.theta ^ n * ‖L - L'‖ + (2 / S.lam) *
            ∑ j ∈ Finset.range n, S.theta ^ (n - 1 - j) * ‖D j - D' j‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih hθ) _
      _ = _ := by rw [hsum, pow_succ']; ring

private def cumulativeDerivative (S : DominatedSystem (Eu du) (Eu ds))
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) : ℕ → Coord du ds →L[ℝ] Coord du ds
  | 0 => ContinuousLinearMap.id ℝ _
  | n + 1 => (S.J n + D n).comp (cumulativeDerivative S D n)

private def projectedDerivative (S : DominatedSystem (Eu du) (Eu ds))
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds) (n : ℕ) :
    Eu du →L[ℝ] Eu du :=
  (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).comp
    ((cumulativeDerivative S D n).comp (graphCLM L))

private theorem cumulativeDerivative_graph
    (S : DominatedSystem (Eu du) (Eu ds)) (r : S.Rate)
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds)
    (hD : ∀ n, ‖D n‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (n : ℕ) (a : Eu du) :
    cumulativeDerivative S D n (a, L a) =
      (projectedDerivative S D L n a, forwardSlope S D L n (projectedDerivative S D L n a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let b := projectedDerivative S D L n a
    let Lₙ := forwardSlope S D L n
    have h := graphTransform_graph (n := (n : ℤ)) r (hD n)
      (forwardSlope_norm_le S r D L hD hL n) b
    apply Prod.ext
    · rfl
    · change ((S.J n + D n) (cumulativeDerivative S D n (a, L a))).2 =
        S.graphTransform n (D n) Lₙ ((S.J n + D n) (cumulativeDerivative S D n (a, L a))).1
      rw [ih]
      exact h

private theorem projectedDerivative_succ
    (S : DominatedSystem (Eu du) (Eu ds)) (r : S.Rate)
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds)
    (hD : ∀ n, ‖D n‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (n : ℕ) :
    projectedDerivative S D L (n + 1) =
      (S.blockM n (D n) (forwardSlope S D L n)).comp (projectedDerivative S D L n) := by
  apply ContinuousLinearMap.ext
  intro a
  change ((S.J n + D n) (cumulativeDerivative S D n (a, L a))).1 = _
  rw [cumulativeDerivative_graph S r D L hD hL n a]
  rfl

private theorem log_projectedDerivative_eq_sum
    (S : DominatedSystem (Eu du) (Eu ds)) (r : S.Rate)
    (D : ℕ → Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds)
    (hD : ∀ n, ‖D n‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (n : ℕ) :
    cdet (projectedDerivative S D L n) ≠ 0 ∧
      Real.log (|cdet (projectedDerivative S D L n)|) =
        ∑ j ∈ Finset.range n, Real.log (|cdet (S.blockM j (D j) (forwardSlope S D L j))|) := by
  induction n with
  | zero =>
    change cdet (ContinuousLinearMap.id ℝ (Eu du)) ≠ 0 ∧
      Real.log (|cdet (ContinuousLinearMap.id ℝ (Eu du))|) = _
    simp [cdet_id]
  | succ n ih =>
    have hnext := cdet_ne_zero_of_lower_bound
      (S.blockM n (D n) (forwardSlope S D L n)) r.pos
      (blockM_lower (hD n) (forwardSlope_norm_le S r D L hD hL n))
    rw [projectedDerivative_succ S r D L hD hL n, cdet_comp, abs_mul,
      Real.log_mul (abs_ne_zero.mpr hnext) (abs_ne_zero.mpr ih.1), ih.2, Finset.sum_range_succ]
    exact ⟨mul_ne_zero hnext ih.1, add_comm _ _⟩

private theorem log_projectedDerivative_sub_le
    (S : DominatedSystem (Eu du) (Eu ds)) (r : S.Rate)
    (D D' : ℕ → Coord du ds →L[ℝ] Coord du ds) (L L' : Eu du →L[ℝ] Eu ds)
    (hD : ∀ n, ‖D n‖ ≤ S.δ) (hD' : ∀ n, ‖D' n‖ ≤ S.δ) (hL : ‖L‖ ≤ 1) (hL' : ‖L'‖ ≤ 1)
    (n : ℕ) :
    |Real.log (|cdet (projectedDerivative S D L n)|) -
      Real.log (|cdet (projectedDerivative S D' L' n)|)| ≤
        du / S.lam * ∑ j ∈ Finset.range n,
          (‖D j - D' j‖ + S.δ * ‖forwardSlope S D L j - forwardSlope S D' L' j‖) := by
  rw [(log_projectedDerivative_eq_sum S r D L hD hL n).2,
    (log_projectedDerivative_eq_sum S r D' L' hD' hL' n).2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact log_cdet_blockM_sub r j (D j) (D' j) _ _ (hD j) (hD' j)
    (forwardSlope_norm_le S r D L hD hL j) (forwardSlope_norm_le S r D' L' hD' hL' j)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}

private theorem fderiv_fwd_eq_cumulative
    (C : LyapunovCharts T μ lam δ du ds) (x : M)
    (S : DominatedSystem (Eu du) (Eu ds))
    (hF : ∀ n : ℕ, S.F (n : ℤ) = (C.fext ((⇑T)^[n] x) : Coord du ds → Coord du ds))
    (hDiff : ∀ n : ℕ, Differentiable ℝ (S.h (n : ℤ))) (z : Coord du ds) (n : ℕ) :
    fderiv ℝ (C.fwd x n) z = cumulativeDerivative S
      (fun j => fderiv ℝ (S.h (j : ℤ)) (C.fwd x j z)) n := by
  have H (m : ℕ) : HasFDerivAt (C.fwd x m) (cumulativeDerivative S
      (fun j => fderiv ℝ (S.h (j : ℤ)) (C.fwd x j z)) m) z := by
    induction m with
    | zero => exact hasFDerivAt_id z
    | succ m ih =>
      have h := S.hasFDerivAt_F (hDiff m (C.fwd x m z))
      rw [hF m] at h
      exact h.comp z ih
  exact (H n).fderiv

/-- Logarithmic distortion of the projected unstable Jacobian on two orbit segments.
The dimension appears explicitly, and the slope error uses the earlier derivative evaluations. -/
theorem useful_jac_proof (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg, ∀ (z z' : Coord du ds) (n : ℕ)
      (L L' : Eu du →L[ℝ] Eu ds), ‖L‖ ≤ 1 → ‖L'‖ ≤ 1 →
        let A := Real.exp (lam - δ) - δ
        let θ := (Real.exp δ + 2 * δ) / A
        let d := fun j : ℕ => ‖C.fwd x j z - C.fwd x j z'‖ ^ C.α₂
        θ < 1 ∧ |Real.log (projJac (fderiv ℝ (C.fwd x n) z) L) -
            Real.log (projJac (fderiv ℝ (C.fwd x n) z') L')| ≤
          du / A * ∑ j ∈ Finset.range n,
            (δ * d j + δ * (θ ^ j * ‖L - L'‖ +
              (2 * δ / A) * ∑ i ∈ Finset.range j, θ ^ (j - 1 - i) * d i)) := by
  obtain ⟨δ₀, hδ₀, hconst⟩ := graph_transform_cs_constants hlam
  obtain ⟨δ₂, hδ₂, hrate⟩ := PesinCore.exists_rate (3 * lam / 4) (lam / 4) (by linarith)
  refine ⟨min δ₀ (min δ₂ (lam / 4)), by positivity, ?_⟩
  intro δ hδ T μ du ds C x hx z z' n L L' hL hL'
  have hdeltaLam : δ ≤ lam / 4 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S, ha, hb, hδS, hF, hPert⟩ := exists_dominatedSystem_along_orbit C hx
  have hδ' : (S.δ : ℝ) = δ := by rw [hδS, Real.coe_toNNReal _ hδ.1.le]
  let A := Real.exp (lam - δ) - δ
  let θ := (Real.exp δ + 2 * δ) / A
  have hA : S.lam = A := by rw [DominatedSystem.lam, ha, hδ']
  have hθ : S.theta = θ := by rw [DominatedSystem.theta, hb, hδ', hA]
  have hδ2 : δ ≤ δ₂ := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hr₁, hr₂⟩ := hrate δ hδ.1.le hδ2
  let γ := (3 * lam / 4 + lam / 4) / 2
  let r : S.Rate :=
    { γ := γ
      stable := by
        rw [hb, hδ']
        exact (add_le_add_left (Real.exp_le_exp.mpr hdeltaLam) _).trans_lt hr₁
      unstable := by
        rw [ha, hδ']
        refine (add_le_add_left (Real.exp_le_exp.mpr ?_) _).trans_lt hr₂
        dsimp [γ]
        linarith }
  have hθSmall : θ < 1 := by
    rw [← hθ]
    apply theta_lt_one r
    rw [ha, hb, hδ']
    have hs := (hconst δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩).2.1
    linarith [hδ.1]
  refine ⟨hθSmall, ?_⟩
  have hstep (j : ℕ) : S.F (j : ℤ) = (C.fext ((⇑T)^[j] x) : Coord du ds → Coord du ds) := by
    simpa [intOrbit, Equiv.Perm.coe_pow] using hF (j : ℤ)
  have hDer (j : ℕ) :
      Differentiable ℝ (S.h (j : ℤ)) ∧
      ∀ p q : Coord du ds,
        ‖fderiv ℝ (S.h (j : ℤ)) p - fderiv ℝ (S.h (j : ℤ)) q‖ ≤ δ * ‖p - q‖ ^ C.α₂ := by
    let y := intOrbit T x (j : ℤ)
    have hY : y = (⇑T)^[j] x := by simp [y]
    have hy : y ∈ C.reg := hY ▸ C.iterate_mem_reg hx j
    have hn : S.h (j : ℤ) = fun p => C.fext y p - C.lin y p := funext (hPert (j : ℤ))
    rw [hn]
    have hd : Differentiable ℝ (C.fext y) := (C.contDiff_fext y).differentiable one_ne_zero
    have hfd (p : Coord du ds) :
        fderiv ℝ (fun t => C.fext y t - C.lin y t) p = fderiv ℝ (C.fext y) p - C.lin y :=
      ((hd p).hasFDerivAt.sub (C.lin y).hasFDerivAt).fderiv
    refine ⟨hd.sub (C.lin y).differentiable, fun p q => ?_⟩
    rw [hfd, hfd]
    convert C.holder_fderiv y hy p q using 2
    abel
  let D (j : ℕ) := fderiv ℝ (S.h (j : ℤ)) (C.fwd x j z)
  let D' (j : ℕ) := fderiv ℝ (S.h (j : ℤ)) (C.fwd x j z')
  let d (j : ℕ) := ‖C.fwd x j z - C.fwd x j z'‖ ^ C.α₂
  have hD (j : ℕ) : ‖D j‖ ≤ S.δ := norm_fderiv_h_le (j : ℤ) _
  have hD' (j : ℕ) : ‖D' j‖ ≤ S.δ := norm_fderiv_h_le (j : ℤ) _
  have hdiff (j : ℕ) : ‖D j - D' j‖ ≤ δ * d j := (hDer j).2 _ _
  have hsum := log_projectedDerivative_sub_le S r D D' L L' hD hD' hL hL' n
  have hf := fderiv_fwd_eq_cumulative C x S hstep (fun j => (hDer j).1)
  change |Real.log (projJac (fderiv ℝ (C.fwd x n) z) L) -
      Real.log (projJac (fderiv ℝ (C.fwd x n) z') L')| ≤ _
  rw [hf z n, hf z' n]
  change |Real.log (|cdet (projectedDerivative S D L n)|) -
      Real.log (|cdet (projectedDerivative S D' L' n)|)| ≤ _
  refine hsum.trans ?_
  rw [hA]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (hA ▸ r.pos.le))
  apply Finset.sum_le_sum
  intro j _
  rw [hδ']
  apply add_le_add (hdiff j)
  apply mul_le_mul_of_nonneg_left _ hδ.1.le
  refine (forwardSlope_sub_le S r D D' L L' hD hD' hL hL' j).trans ?_
  rw [hA, hθ]
  apply add_le_add_right
  have hθ0 : 0 ≤ θ := hθ ▸ theta_nonneg r
  have hcoef : 0 ≤ 2 / A := div_nonneg (by norm_num) (hA ▸ r.pos.le)
  calc
    _ ≤ (2 / A) * ∑ i ∈ Finset.range j, θ ^ (j - 1 - i) * (δ * d i) := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdiff i) (pow_nonneg hθ0 _))
    _ = _ := by
      simp_rw [mul_left_comm (_ ^ _) δ, ← Finset.mul_sum]
      ring

end RenormalisationCLT.Pesin.Maldonado
