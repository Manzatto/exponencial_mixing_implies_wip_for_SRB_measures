import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartABasic

/-!
# The inverse graph transform for centre-stable planes

For the preimage of the graph of `L` under a derivative, solve the first coordinate
minus `L` of the second coordinate equal to zero.
-/

open Set MeasureTheory
open ContinuousLinearMap

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open ChartA

private theorem injective_of_lower_bound {d : ℕ} (Q : Eu d →L[ℝ] Eu d)
    {m : ℝ} (hm : 0 < m) (h : ∀ a, m * ‖a‖ ≤ ‖Q a‖) : Function.Injective Q := by
  intro a b hab
  have hd := h (a - b)
  rw [map_sub, hab, sub_self, norm_zero] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hd hm))

/-- Scalar estimates for a small perturbation of the two linear blocks. -/
theorem graph_transform_cs_constants {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁,
      let m := Real.exp (lam - δ) - 2 * δ
      1 ≤ m ∧ Real.exp δ + 2 * δ ≤ m ∧
        Real.exp δ + δ ≤ m * Real.exp (-lam + Real.sqrt δ) := by
  refine ⟨min (1 / 64) (lam / 10), by positivity, ?_⟩
  intro δ hδ
  let m := Real.exp (lam - δ) - 2 * δ
  have hδ₀ : 0 ≤ δ := hδ.1.le
  have hδ₁ := hδ.2.trans_le (min_le_left (1 / 64 : ℝ) (lam / 10))
  have hδLam := hδ.2.trans_le (min_le_right (1 / 64 : ℝ) (lam / 10))
  have hbig : Real.exp (lam - 6 * δ) ≤ m := by
    have h1 : Real.exp (-6 * δ) ≤ 1 - 3 * δ := by
      rw [show -6 * δ = -(6 * δ) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      calc
        1 ≤ (1 - 3 * δ) * (1 + 6 * δ) := by
          nlinarith [mul_nonneg hδ₀ (show 0 ≤ 1 - 6 * δ by linarith)]
        _ ≤ (1 - 3 * δ) * Real.exp (6 * δ) := by
          exact mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (6 * δ))
            (by linarith)
    have h2 : 1 - δ ≤ Real.exp (-δ) := by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)
    have h3 : 1 ≤ Real.exp lam := Real.one_le_exp hlam.le
    calc
      Real.exp (lam - 6 * δ) = Real.exp lam * Real.exp (-6 * δ) := by rw [sub_eq_add_neg, neg_mul, Real.exp_add]
      _ ≤ Real.exp lam * (1 - 3 * δ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp lam * Real.exp (-δ) - 2 * δ := by
        have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos lam).le
        have hdelta := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * δ by positivity)
        nlinarith
      _ = m := by
        dsimp [m]
        rw [show lam - δ = lam + -δ by ring, Real.exp_add]
  have he (k : ℝ) (hk : 0 ≤ k) : Real.exp δ + k * δ ≤ Real.exp ((1 + k) * δ) := by
    rw [add_mul, one_mul, Real.exp_add]
    have h := Real.add_one_le_exp (k * δ)
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ₀
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos δ).le
    have hmul' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hδ₀)
    nlinarith
  have hm1 : 1 ≤ m := (Real.one_le_exp (by linarith)).trans hbig
  have hm2 : Real.exp δ + 2 * δ ≤ m :=
    (he 2 (by norm_num)).trans ((Real.exp_le_exp.mpr (by linarith)).trans hbig)
  have hsmall : 8 * δ ≤ Real.sqrt δ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hδ₀]
    nlinarith [mul_nonneg hδ₀ (show 0 ≤ 1 - 64 * δ by linarith)]
  have hm3 : Real.exp δ + δ ≤ m * Real.exp (-lam + Real.sqrt δ) := by
    calc
      _ ≤ Real.exp ((1 + 1) * δ) := by simpa only [one_mul] using he 1 zero_le_one
      _ ≤ Real.exp (lam - 6 * δ) * Real.exp (-lam + Real.sqrt δ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
  exact ⟨hm1, hm2, hm3⟩

variable {du ds : ℕ}

/-- The linear equation defining the preimage of a vertical graph. -/
private def graphEquation (D : Coord du ds →L[ℝ] Coord du ds) (L : Eu ds →L[ℝ] Eu du) :
    Coord du ds →L[ℝ] Eu du :=
  ((ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).comp D) -
    L.comp ((ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)).comp D)

@[simp] private theorem graphEquation_apply
    (D : Coord du ds →L[ℝ] Coord du ds) (L : Eu ds →L[ℝ] Eu du) (p : Coord du ds) :
    graphEquation D L p = (D p).1 - L (D p).2 := rfl

private theorem norm_le_add_difference {V : Type*} [NormedAddCommGroup V] (a b : V) :
    ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  calc
    ‖a‖ = ‖b - (b - a)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖b‖ + ‖b - a‖ := norm_sub_le _ _
    _ = _ := by rw [norm_sub_rev b a]

private theorem norm_graphEquation_sub
    (D E : Coord du ds →L[ℝ] Coord du ds) (L L' : Eu ds →L[ℝ] Eu du)
    (hL : ‖L‖ ≤ 1) (p : Coord du ds) :
    ‖graphEquation D L p - graphEquation E L' p‖ ≤
      2 * ‖D - E‖ * ‖p‖ + ‖L - L'‖ * ‖(E p).2‖ := by
  have hdecomp : graphEquation D L p - graphEquation E L' p =
      ((D - E) p).1 - L ((D - E) p).2 - (L - L') (E p).2 := by
    simp only [graphEquation_apply, sub_apply, Prod.fst_sub, Prod.snd_sub, map_sub]
    abel
  rw [hdecomp]
  calc
    _ ≤ ‖((D - E) p).1 - L ((D - E) p).2‖ + ‖(L - L') (E p).2‖ := norm_sub_le _ _
    _ ≤ (‖((D - E) p).1‖ + ‖L ((D - E) p).2‖) + ‖(L - L') (E p).2‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ _ := by
      have hf := norm_fst_le ((D - E) p)
      have hs := norm_snd_le ((D - E) p)
      have hd := (D - E).le_opNorm p
      have hl : ‖L ((D - E) p).2‖ ≤ ‖((D - E) p).2‖ :=
        (L.le_opNorm ((D - E) p).2).trans
          (mul_le_of_le_one_left (norm_nonneg _) hL)
      have hll := (L - L').le_opNorm ((E p).2)
      linarith

/-- Inverse graph transform of the derivative in Lyapunov charts, with the contraction
and Hölder bounds of Maldonado's chart lemma. -/
theorem graph_transform_cs_proof {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg,
      ∃ Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → (Eu ds →L[ℝ] Eu du),
        (∀ z L, ‖L‖ ≤ 1 →
          fderiv ℝ (C.fext x) z ⁻¹' graphCS L = graphCS (Γ z L) ∧
          ‖Γ z L‖ ≤ Real.exp (-lam + Real.sqrt δ) * ‖L‖ + 2 * δ * min 1 (‖z‖ ^ C.α₂)) ∧
        ∀ z₁ z₂ L₁ L₂, ‖L₁‖ ≤ 1 → ‖L₂‖ ≤ 1 →
          ‖Γ z₁ L₁ - Γ z₂ L₂‖ ≤
            Real.exp (-lam + Real.sqrt δ) * ‖L₁ - L₂‖ + 6 * δ * ‖z₁ - z₂‖ ^ C.α₂ := by
  classical
  obtain ⟨δ₁, hδ₁, hconst⟩ := graph_transform_cs_constants hlam
  refine ⟨δ₁, hδ₁, ?_⟩
  intro δ hδ T μ du ds C x hx
  let m := Real.exp (lam - δ) - 2 * δ
  let rate := Real.exp (-lam + Real.sqrt δ)
  have hm₁ : 1 ≤ m := (hconst δ hδ).1
  have hm₂ : Real.exp δ + 2 * δ ≤ m := (hconst δ hδ).2.1
  have hm₃ : Real.exp δ + δ ≤ m * rate := (hconst δ hδ).2.2
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hm : 0 < m := one_pos.trans_le hm₁
  let D (z : Coord du ds) := fderiv ℝ (C.fext x) z
  let L₀ := C.lin x
  let Q (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) :=
    (graphEquation (D z) L).comp (ContinuousLinearMap.inl ℝ (Eu du) (Eu ds))
  let N (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) :=
    (graphEquation (D z) L).comp (ContinuousLinearMap.inr ℝ (Eu du) (Eu ds))
  have hQ (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (hL : ‖L‖ ≤ 1) (a : Eu du) :
      m * ‖a‖ ≤ ‖Q z L a‖ := by
    have hpert := norm_graphEquation_sub (D z) L₀ L L hL (a, 0)
    simp only [sub_self, norm_zero, zero_mul, add_zero, ChartA.norm_inl] at hpert
    have hδpert : ‖D z - L₀‖ ≤ δ := fderiv_sub_lin_le_one C hδ.1.le hx z
    have hpert' := hpert.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδpert (by norm_num : 0 ≤ (2 : ℝ)))
        (norm_nonneg a))
    have hlin : Real.exp (lam - δ) * ‖a‖ ≤ ‖graphEquation L₀ L (a, 0)‖ := by
      rw [graphEquation_apply, show (L₀ (a, 0)).2 = 0 from C.lin_inl_snd x a, map_zero, sub_zero]
      exact C.lin_expand x hx a
    have htri := norm_le_add_difference (graphEquation L₀ L (a, 0))
      (graphEquation (D z) L (a, 0))
    rw [norm_sub_rev (graphEquation L₀ L (a, 0)) (graphEquation (D z) L (a, 0))] at htri
    change ‖graphEquation L₀ L (a, 0)‖ ≤ ‖Q z L a‖ +
      ‖graphEquation (D z) L (a, 0) - graphEquation L₀ L (a, 0)‖ at htri
    dsimp [m]
    nlinarith
  have hinverse (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (hL : ‖L‖ ≤ 1) :
      ∃ Qi : Eu du →L[ℝ] Eu du, (Q z L).comp Qi = ContinuousLinearMap.id ℝ _ := by
    have hinj := injective_of_lower_bound (Q z L) hm (hQ z L hL)
    have hsurj : Function.Surjective ((Q z L : Eu du →L[ℝ] Eu du) : Eu du →ₗ[ℝ] Eu du) :=
      LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective ((Q z L : Eu du →L[ℝ] Eu du) : Eu du →ₗ[ℝ] Eu du) ⟨hinj, hsurj⟩
    let Qi : Eu du →L[ℝ] Eu du := LinearMap.toContinuousLinearMap (e.symm : Eu du →ₗ[ℝ] Eu du)
    exact ⟨Qi, ContinuousLinearMap.ext e.apply_symm_apply⟩
  let Γ (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) : Eu ds →L[ℝ] Eu du :=
    if hL : ‖L‖ ≤ 1 then (Classical.choose (hinverse z L hL)).comp (-N z L) else 0
  have hsolve (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (hL : ‖L‖ ≤ 1) (b : Eu ds) :
      Q z L (Γ z L b) = -N z L b := by
    have hinv := congrArg (fun P : Eu du →L[ℝ] Eu du => P (-N z L b))
      (Classical.choose_spec (hinverse z L hL))
    simpa [Γ, hL] using hinv
  have hrow (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (a : Eu du) (b : Eu ds) :
      graphEquation (D z) L (a, b) = Q z L a + N z L b := by
    change graphEquation (D z) L (a, b) =
      graphEquation (D z) L (a, 0) + graphEquation (D z) L (0, b)
    rw [← map_add]
    simp
  have hslope (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (hL : ‖L‖ ≤ 1) (b : Eu ds) :
      m * ‖Γ z L b‖ ≤ (Real.exp δ * ‖L‖ + 2 * ‖D z - L₀‖) * ‖b‖ := by
    refine (hQ z L hL _).trans ?_
    rw [hsolve z L hL b, norm_neg]
    have hpert := norm_graphEquation_sub (D z) L₀ L L hL (0, b)
    simp only [sub_self, norm_zero, zero_mul, add_zero, ChartA.norm_inr] at hpert
    have hlin : ‖graphEquation L₀ L (0, b)‖ ≤ Real.exp δ * ‖L‖ * ‖b‖ := by
      rw [graphEquation_apply, show (L₀ (0, b)).1 = 0 from C.lin_inr_fst x b, zero_sub, norm_neg]
      calc
        _ ≤ ‖L‖ * ‖(L₀ (0, b)).2‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (Real.exp δ * ‖b‖) :=
          mul_le_mul_of_nonneg_left (C.lin_contract x hx b) (norm_nonneg L)
        _ = _ := by ring
    change ‖graphEquation (D z) L (0, b)‖ ≤ _
    linarith [norm_le_add_difference (graphEquation (D z) L (0, b))
      (graphEquation L₀ L (0, b))]
  have hunit (z : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (hL : ‖L‖ ≤ 1) : ‖Γ z L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro b
    rw [one_mul]
    apply le_of_mul_le_mul_left _ hm
    exact (hslope z L hL b).trans (mul_le_mul_of_nonneg_right
      ((add_le_add (by simpa using mul_le_mul_of_nonneg_left hL (Real.exp_pos δ).le)
        (by gcongr; exact fderiv_sub_lin_le_one C hδ.1.le hx z)).trans hm₂) (norm_nonneg b))
  refine ⟨Γ, ?_, ?_⟩
  · intro z L hL
    constructor
    · ext p
      rcases p with ⟨a, b⟩
      change (D z (a, b)).1 = L (D z (a, b)).2 ↔ a = Γ z L b
      rw [← sub_eq_zero, ← graphEquation_apply, hrow, ← eq_neg_iff_add_eq_zero,
        ← hsolve z L hL b]
      exact (injective_of_lower_bound (Q z L) hm (hQ z L hL)).eq_iff
    · change ‖Γ z L‖ ≤ rate * ‖L‖ + 2 * δ * min 1 (‖z‖ ^ C.α₂)
      apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [rate]; positivity)
      intro b
      apply le_of_mul_le_mul_left _ hm
      rw [← mul_assoc]
      refine (hslope z L hL b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))
      have h1 : Real.exp δ ≤ m * rate := (le_add_of_nonneg_right hδ.1.le).trans hm₃
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg L)
      have h3 := fderiv_sub_lin_le C hδ.1.le hx z
      have h4 : 0 ≤ δ * min 1 (‖z‖ ^ C.α₂) := by positivity
      have h5 := mul_le_mul_of_nonneg_right hm₁ h4
      nlinarith
  · intro z₁ z₂ L₁ L₂ hL₁ hL₂
    have hθ : 0 ≤ δ * ‖z₁ - z₂‖ ^ C.α₂ := by positivity
    change ‖Γ z₁ L₁ - Γ z₂ L₂‖ ≤ rate * ‖L₁ - L₂‖ + 6 * δ * ‖z₁ - z₂‖ ^ C.α₂
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [rate]; positivity)
    intro b
    simp only [sub_apply]
    apply le_of_mul_le_mul_left _ hm
    let p : Coord du ds := (Γ z₂ L₂ b, b)
    have hp : ‖p‖ = ‖b‖ := by
      rw [norm_coord]
      exact max_eq_right ((Γ z₂ L₂).le_opNorm b |>.trans (by
        simpa using mul_le_mul_of_nonneg_right (hunit z₂ L₂ hL₂) (norm_nonneg b)))
    have hcancel : Q z₁ L₁ (Γ z₁ L₁ b - Γ z₂ L₂ b) =
        graphEquation (D z₂) L₂ p - graphEquation (D z₁) L₁ p := by
      simp only [p, hrow, map_sub, hsolve z₁ L₁ hL₁ b, hsolve z₂ L₂ hL₂ b]
      abel
    have hvertical : ‖(D z₂ p).2‖ ≤ (Real.exp δ + δ) * ‖b‖ := by
      have hlin : ‖(L₀ p).2‖ ≤ Real.exp δ * ‖b‖ := by
        dsimp [L₀]
        rw [lin_snd C]
        exact C.lin_contract x hx b
      have hpert : ‖(D z₂ p).2 - (L₀ p).2‖ ≤ δ * ‖b‖ := by
        calc
          _ ≤ ‖(D z₂ - L₀) p‖ := norm_snd_le ((D z₂ - L₀) p)
          _ ≤ ‖D z₂ - L₀‖ * ‖p‖ := (D z₂ - L₀).le_opNorm p
          _ ≤ _ := by
            rw [hp]
            exact mul_le_mul_of_nonneg_right (fderiv_sub_lin_le_one C hδ.1.le hx z₂) (norm_nonneg b)
      linarith [norm_le_add_difference (D z₂ p).2 (L₀ p).2]
    have hderiv : ‖D z₁ - D z₂‖ ≤ δ * ‖z₁ - z₂‖ ^ C.α₂ :=
      C.holder_fderiv x hx z₁ z₂
    have hrowdiff := norm_graphEquation_sub (D z₁) (D z₂) L₁ L₂ hL₁ p
    rw [hp] at hrowdiff
    calc
      _ ≤ ‖Q z₁ L₁ (Γ z₁ L₁ b - Γ z₂ L₂ b)‖ := hQ z₁ L₁ hL₁ _
      _ ≤ 2 * ‖D z₁ - D z₂‖ * ‖b‖ + ‖L₁ - L₂‖ * ‖(D z₂ p).2‖ := by
        rw [hcancel, norm_sub_rev]
        exact hrowdiff
      _ ≤ m * (6 * δ * ‖z₁ - z₂‖ ^ C.α₂ * ‖b‖) +
          m * (rate * ‖L₁ - L₂‖ * ‖b‖) := by
        apply add_le_add
        · let S := δ * ‖z₁ - z₂‖ ^ C.α₂ * ‖b‖
          have hS : 0 ≤ S := mul_nonneg hθ (norm_nonneg _)
          calc
            _ = 2 * (‖D z₁ - D z₂‖ * ‖b‖) := by ring
            _ ≤ 2 * S := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)) (by norm_num)
            _ ≤ 2 * (m * S) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS hm₁) (by norm_num)
            _ ≤ 6 * (m * S) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hm.le hS)
            _ = _ := by dsimp [S]; ring
        · calc
            _ ≤ ‖L₁ - L₂‖ * ((Real.exp δ + δ) * ‖b‖) :=
              mul_le_mul_of_nonneg_left hvertical (norm_nonneg _)
            _ = (Real.exp δ + δ) * (‖L₁ - L₂‖ * ‖b‖) := by ring
            _ ≤ (m * rate) * (‖L₁ - L₂‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_right hm₃ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = _ := by ring
      _ = _ := by ring

end RenormalisationCLT.Pesin.Maldonado
