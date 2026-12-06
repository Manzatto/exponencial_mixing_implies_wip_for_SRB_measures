import RenormalisationCLT.Pesin.Maldonado.Basic

/-!
# Composition of chart maps along a finite orbit
-/

open MeasureTheory Set

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.LyapunovCharts

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

theorem fwd_add (x : M) (m n : ℕ) :
    C.fwd x (m + n) = C.fwd ((⇑T)^[m] x) n ∘ C.fwd x m := by
  induction n with
  | zero => simp [fwd]
  | succ n ih =>
    funext z
    change C.fext ((⇑T)^[m + n] x) (C.fwd x (m + n) z) =
      C.fext ((⇑T)^[n] ((⇑T)^[m] x)) (C.fwd ((⇑T)^[m] x) n (C.fwd x m z))
    have hw : (⇑T)^[m + n] x = (⇑T)^[n] ((⇑T)^[m] x) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hw, ih]
    rfl

theorem fwd_succ_first (x : M) (n : ℕ) :
    C.fwd x (n + 1) = C.fwd (T x) n ∘ C.fext x := by
  simpa only [Nat.add_comm 1 n, Function.iterate_one, fwd, Function.iterate_zero,
    id_eq, Function.comp_id] using C.fwd_add x 1 n

theorem bwd_fwd (x : M) (n : ℕ) (z : Coord du ds) :
    C.bwd ((⇑T)^[n] x) n (C.fwd x n z) = z := by
  induction n generalizing x z with
  | zero => rfl
  | succ n ih =>
    have hT : (⇑T.symm)^[n + 1] ((⇑T)^[n + 1] x) = x :=
      (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate (n + 1) x
    change (C.fext ((⇑T.symm)^[n + 1] ((⇑T)^[n + 1] x))).symm
      (C.bwd ((⇑T)^[n + 1] x) n (C.fwd x (n + 1) z)) = z
    rw [hT, C.fwd_succ_first, Function.comp_apply, Function.iterate_succ_apply, ih,
      Homeomorph.symm_apply_apply]

theorem fwd_injective (x : M) (n : ℕ) : Function.Injective (C.fwd x n) :=
  (show Function.LeftInverse (C.bwd ((⇑T)^[n] x) n) (C.fwd x n) from C.bwd_fwd x n).injective

theorem fwd_bwd (x : M) (n : ℕ) (z : Coord du ds) :
    C.fwd ((⇑T.symm)^[n] x) n (C.bwd x n z) = z := by
  have hsurj (y : M) (m : ℕ) : Function.Surjective (C.fwd y m) := by
    induction m with
    | zero => exact Function.surjective_id
    | succ m ih => exact (C.fext _).surjective.comp ih
  obtain ⟨w, hw⟩ := hsurj ((⇑T.symm)^[n] x) n z
  have hT : (⇑T)^[n] ((⇑T.symm)^[n] x) = x :=
    (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n x
  have hb := C.bwd_fwd ((⇑T.symm)^[n] x) n w
  rw [hT, hw] at hb
  rw [hb, hw]

theorem fwd_mem_fakeLeaf {x : M} {n k : ℕ} {F : CSGraphFoliation du ds} {p z : Coord du ds}
    (hk : k ≤ n) (hp : p ∈ C.fakeLeaf x n F z) :
    C.fwd x k p ∈ C.fakeLeaf ((⇑T)^[k] x) (n - k) F (C.fwd x k z) := by
  have hcomp : C.fwd x n = C.fwd ((⇑T)^[k] x) (n - k) ∘ C.fwd x k := by
    rw [← C.fwd_add x k (n - k), Nat.add_sub_of_le hk]
  simpa only [fakeLeaf, mem_preimage, hcomp, Function.comp_apply] using hp

theorem bwd_add_fwd (x : M) (n k : ℕ) (z : Coord du ds) :
    C.bwd ((⇑T)^[n] x) (n + k) (C.fwd x n z) = C.bwd x k z := by
  induction k with
  | zero => simpa only [Nat.add_zero, bwd, id_eq] using C.bwd_fwd x n z
  | succ k ih =>
    have hT : (⇑T.symm)^[n + k + 1] ((⇑T)^[n] x) = (⇑T.symm)^[k + 1] x := by
      rw [show n + k + 1 = (k + 1) + n by omega, Function.iterate_add_apply]
      rw [(show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n x]
    change (C.fext ((⇑T.symm)^[n + k + 1] ((⇑T)^[n] x))).symm
      (C.bwd ((⇑T)^[n] x) (n + k) (C.fwd x n z)) =
      (C.fext ((⇑T.symm)^[k + 1] x)).symm (C.bwd x k z)
    rw [hT, ih]

theorem fwd_mem_chartUnstableAtRate {x : M} {p : Coord du ds} {γ : ℝ}
    (hp : p ∈ C.chartUnstableAtRate x γ) (n : ℕ) :
    C.fwd x n p ∈ C.chartUnstableAtRate ((⇑T)^[n] x) γ := by
  obtain ⟨K, hK⟩ := hp
  let e (k : ℕ) := Real.exp (-(γ * k))
  let w (k : ℕ) := C.bwd ((⇑T)^[n] x) k (C.fwd x n p)
  let S := ∑ j ∈ Finset.range n, ‖w j‖ / e j
  have hK0 : 0 ≤ K := by
    have hk := hK 0
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at hk
    exact (norm_nonneg _).trans hk
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => div_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨K * Real.exp (γ * n) + S, fun k => ?_⟩
  change ‖w k‖ ≤ (K * Real.exp (γ * n) + S) * e k
  by_cases hk : k < n
  · have hs := Finset.single_le_sum (f := fun j => ‖w j‖ / e j)
      (fun j _ => div_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Finset.mem_range.2 hk)
    exact (div_le_iff₀ (Real.exp_pos _)).mp (hs.trans (le_add_of_nonneg_left (by positivity)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
    have hw : w (n + j) = C.bwd x j p := C.bwd_add_fwd x n j p
    have he : Real.exp (γ * n) * e (n + j) = e j := by
      dsimp [e]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hw]
    calc
      _ ≤ K * e j := hK j
      _ = K * Real.exp (γ * n) * e (n + j) := by rw [mul_assoc, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (Real.exp_pos _).le

theorem iterate_mem_reg {x : M} (hx : x ∈ C.reg) (k : ℕ) :
    (⇑T)^[k] x ∈ C.reg := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (C.apply_mem_reg_iff _).mpr ih

theorem rad_iterate_lower {x : M} (hx : x ∈ C.reg) (k : ℕ) :
    Real.exp (-δ * k) * C.rad x ≤ C.rad ((⇑T)^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one, Real.exp_add]
    calc
      _ = Real.exp (-δ) * (Real.exp (-δ * k) * C.rad x) := by ring
      _ ≤ Real.exp (-δ) * C.rad ((⇑T)^[k] x) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ ≤ _ := C.le_rad_apply _ (C.iterate_mem_reg hx k)

theorem bwd_zero (x : M) (k : ℕ) : C.bwd x k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (C.fext ((⇑T.symm)^[k + 1] x)).symm (C.bwd x k 0) = 0
    rw [ih]
    have h := (C.fext ((⇑T.symm)^[k + 1] x)).symm_apply_apply (0 : Coord du ds)
    rw [C.fext_zero] at h
    exact h

theorem zero_mem_chartUnstable (x : M) : (0 : Coord du ds) ∈ C.chartUnstable x :=
  ⟨0, fun k => by rw [C.bwd_zero, norm_zero, zero_mul]⟩

theorem chart_fwd_eq_iterate_of_mem {x : M} (hx : x ∈ C.reg) (z : Coord du ds) (n : ℕ)
    (hn : ∀ k < n, C.fwd x k z ∈ Metric.ball 0 (C.rad ((⇑T)^[k] x))) :
    C.chart ((⇑T)^[n] x) (C.fwd x n z) = (⇑T)^[n] (C.chart x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun k hk => hn k (hk.trans (Nat.lt_succ_self _)))
    have hstep := (C.chart_fext _ (C.iterate_mem_reg hx n) _ (hn n (Nat.lt_succ_self _))).2
    rw [Function.iterate_succ_apply', LyapunovCharts.fwd, Function.comp_apply,
      Function.iterate_succ_apply', hstep, he]

end RenormalisationCLT.Pesin.Maldonado.LyapunovCharts
