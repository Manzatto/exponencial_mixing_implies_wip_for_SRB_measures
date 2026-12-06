import RenormalisationCLT.Pesin.Maldonado.ChartLemmas

/-! Hölder control of the slopes of pulled-back centre-stable graphs. -/

open Set MeasureTheory
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

set_option synthInstance.maxHeartbeats 120000 in
/-- Differentiating a pulled-back vertical graph identifies its slope with the
inverse graph transform of the slope at its image. -/
theorem fderiv_eq_inverseGraphTransform
    {f : Coord du ds → Coord du ds} {φ η : Eu ds → Eu du}
    (hf : Differentiable ℝ f) (hφ : Differentiable ℝ φ) (hη : Differentiable ℝ η)
    (hgraph : ∀ b, (f (η b, b)).1 = φ (f (η b, b)).2)
    {Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → Eu ds →L[ℝ] Eu du} (b : Eu ds)
    (hΓ : fderiv ℝ f (η b, b) ⁻¹' graphCS (fderiv ℝ φ (f (η b, b)).2) =
      graphCS (Γ (η b, b) (fderiv ℝ φ (f (η b, b)).2))) :
    fderiv ℝ η b = Γ (η b, b) (fderiv ℝ φ (f (η b, b)).2) := by
  have hG : HasFDerivAt (fun u => (η u, u))
      ((fderiv ℝ η b).prod (ContinuousLinearMap.id ℝ (Eu ds))) b :=
    (hη b).hasFDerivAt.prodMk (hasFDerivAt_id b)
  let G (u : Eu ds) : Coord du ds := (η u, u)
  have hD : HasFDerivAt f (fderiv ℝ f (G b)) (G b) := (hf _).hasFDerivAt
  have hAt := hD.comp (f := G) b hG
  have hLeft := hAt.fst
  let g (u : Eu ds) := (f (G u)).2
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (g b)) (g b) := (hφ _).hasFDerivAt
  have hRight := hφ'.comp (f := g) b hAt.snd
  have hEq := congrArg (fun g : Eu ds → Eu du => fderiv ℝ g b) (funext hgraph)
  change fderiv ℝ (fun x => ((f ∘ G) x).1) b = fderiv ℝ (φ ∘ g) b at hEq
  rw [hLeft.fderiv, hRight.fderiv] at hEq
  apply ContinuousLinearMap.ext
  intro v
  have hvEq := congrArg (fun D : Eu ds →L[ℝ] Eu du => D v) hEq
  have hv : (fderiv ℝ η b v, v) ∈ fderiv ℝ f (η b, b) ⁻¹' graphCS (fderiv ℝ φ (f (η b, b)).2) :=
    hvEq
  rwa [hΓ] at hv

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

private theorem norm_fderiv_fakeLeaf_holder_step
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)
    {x : M} {K : ℝ≥0} (hLip : LipschitzWith K (C.fext x)) {a : ℝ} (ha : 0 < a)
    (haC : a ≤ C.α₂) {A : ℝ} (hA : 0 ≤ A)
    {φ η : Eu ds → Eu du} (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η)
    (hη₁ : ∀ b, ‖fderiv ℝ η b‖ ≤ 1)
    (hφ₁ : ∀ b, ‖fderiv ℝ φ b‖ ≤ 1)
    (hφH : ∀ b b', ‖fderiv ℝ φ b - fderiv ℝ φ b'‖ ≤ A * ‖b - b'‖ ^ a)
    (hgraph : ∀ b, (C.fext x (η b, b)).1 = φ (C.fext x (η b, b)).2)
    (Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → Eu ds →L[ℝ] Eu du)
    (hΓ₁ : ∀ z L, ‖L‖ ≤ 1 → fderiv ℝ (C.fext x) z ⁻¹' graphCS L = graphCS (Γ z L))
    (hΓ₂ : ∀ z z' L L', ‖L‖ ≤ 1 → ‖L'‖ ≤ 1 →
      ‖Γ z L - Γ z' L'‖ ≤ Real.exp (-lam + Real.sqrt δ) * ‖L - L'‖ + 6 * δ * ‖z - z'‖ ^ C.α₂)
    (hδ : 0 ≤ δ) {b b' : Eu ds} (hbb' : ‖b - b'‖ ≤ 1) :
    ‖fderiv ℝ η b - fderiv ℝ η b'‖ ≤
      (Real.exp (-lam + Real.sqrt δ) * (K : ℝ) ^ a * A + 6 * δ) * ‖b - b'‖ ^ a := by
  have hηLip : LipschitzWith 1 η :=
    lipschitzWith_of_nnNorm_fderiv_le (hη.differentiable one_ne_zero) (fun u =>
      NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact hη₁ u))
  let p (u : Eu ds) : Coord du ds := (η u, u)
  let s (u : Eu ds) : Eu ds := (C.fext x (p u)).2
  have hEq (u : Eu ds) :
      fderiv ℝ η u = Γ (p u) (fderiv ℝ φ (s u)) :=
    fderiv_eq_inverseGraphTransform ((C.contDiff_fext x).differentiable one_ne_zero)
      (hφ.differentiable one_ne_zero) (hη.differentiable one_ne_zero)
      hgraph u (hΓ₁ _ _ (hφ₁ _))
  have hp : ‖p b - p b'‖ = ‖b - b'‖ := by
    have h := hηLip.dist_le_mul b b'
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    change max ‖η b - η b'‖ ‖b - b'‖ = _
    exact max_eq_right h
  have hs : ‖s b - s b'‖ ≤ (K : ℝ) * ‖b - b'‖ := by
    have h := hLip.dist_le_mul (p b) (p b')
    rw [dist_eq_norm, dist_eq_norm, hp] at h
    exact (show _ ≤ ‖C.fext x (p b) - C.fext x (p b')‖ from le_max_right _ _).trans h
  have hδ₀ : 0 ≤ 6 * δ := by positivity
  by_cases heq : b = b'
  · subst b'
    simp [Real.zero_rpow ha.ne']
  have hpos : 0 < ‖b - b'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hpower : ‖b - b'‖ ^ C.α₂ ≤ ‖b - b'‖ ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hpos hbb' haC
  have hφD : ‖fderiv ℝ φ (s b) - fderiv ℝ φ (s b')‖ ≤
      A * ((K : ℝ) ^ a * ‖b - b'‖ ^ a) := by
    rw [← Real.mul_rpow K.coe_nonneg (norm_nonneg _)]
    exact (hφH _ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hs ha.le) hA)
  rw [hEq b, hEq b']
  calc
    _ ≤ Real.exp (-lam + Real.sqrt δ) * ‖fderiv ℝ φ (s b) - fderiv ℝ φ (s b')‖ +
        6 * δ * ‖p b - p b'‖ ^ C.α₂ := hΓ₂ _ _ _ _ (hφ₁ _) (hφ₁ _)
    _ ≤ Real.exp (-lam + Real.sqrt δ) * (A * ((K : ℝ) ^ a * ‖b - b'‖ ^ a)) +
        6 * δ * ‖b - b'‖ ^ a := by
      rw [hp]
      exact add_le_add (mul_le_mul_of_nonneg_left hφD (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hpower hδ₀)
    _ = _ := by ring

/-- The fake leaves have uniformly Hölder slopes once the graph-transform
contraction absorbs the Hölder cost of one forward step. The exponent can be
decreased to ensure the stated contraction inequality. -/
theorem fakeLeaf_graph_isC1Hol (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ (K : ℝ≥0),
      (∀ x ∈ C.reg, LipschitzWith K (C.fext x)) → ∀ a : ℝ, 0 < a → a ≤ C.α₂ →
      let q := Real.exp (-lam + Real.sqrt δ)
      ∀ κ ≥ (0 : ℝ), ∀ A : ℝ,
      (2 / (1 - q) + κ) * δ ≤ 1 →
      2 * (2 / (1 - q) + κ) ≤ A →
      q * (K : ℝ) ^ a * A + 6 ≤ A →
      ∀ (F : CSGraphFoliation du ds),
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ κ * δ) →
        (∀ y b b', ‖fderiv ℝ (F.Φ y) b - fderiv ℝ (F.Φ y) b'‖ ≤ (A * δ) * ‖b - b'‖ ^ a) →
        ∀ x ∈ C.reg, ∀ n y, ∃ η : Eu ds → Eu du,
          IsC1Hol a (A * δ) η ∧ C.fakeLeaf x n F y = {p | p.1 = η p.2} := by
  obtain ⟨δ₁, hδ₁, hΓ⟩ := graph_transform_cs (M := M) lam hlam
  obtain ⟨_, δ₂, _, hδ₂, hGraph⟩ := fakeLeaf_graph (M := M) lam hlam
  refine ⟨min (lam ^ 2) (min δ₁ δ₂), by positivity, ?_⟩
  intro δ hδ T μ du ds C K hK a ha haC q κ hκ A hSlopeOne hA hContract F hF₁ hF₂
  have hδLam := hδ.2.trans_le (min_le_left _ _)
  have hδΓ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδGraph := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := by
    change Real.exp (-lam + Real.sqrt δ) < 1
    rw [Real.exp_lt_one_iff]
    have h := (Real.sqrt_lt' hlam).2 hδLam
    linarith
  let B := 2 / (1 - q) + κ
  have hB₀ : 0 ≤ B := add_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hq₁.le)) hκ
  have hA₀ : 0 ≤ A := (mul_nonneg (by norm_num) hB₀).trans hA
  have hB_A : B ≤ A := (show B ≤ 2 * B by linarith).trans hA
  have hκδ : κ * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (div_nonneg (by norm_num) (sub_nonneg.mpr hq₁.le))) hδ.1.le).trans hSlopeOne
  have hSlope (x : M) (hx : x ∈ C.reg) (n : ℕ) (y : Coord du ds) :
      ∃ η : Eu ds → Eu du, ContDiff ℝ 1 η ∧ C.fakeLeaf x n F y = {p | p.1 = η p.2} ∧
        ∀ b, ‖fderiv ℝ η b‖ ≤ B * δ := by
    obtain ⟨η, hη, hm, hD⟩ :=
      hGraph δ ⟨hδ.1, hδGraph⟩ T μ du ds C x hx n F (κ * δ) hκδ hF₁ y
    refine ⟨η, hη, hm, fun b => (hD b).trans ?_⟩
    have hpow : Real.exp ((-lam + Real.sqrt δ) * n) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply mul_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg n)
      exact (Real.exp_le_one_iff.mp hq₁.le)
    change 2 * δ / (1 - q) + Real.exp ((-lam + Real.sqrt δ) * n) * (κ * δ) ≤ B * δ
    calc
      _ ≤ 2 * δ / (1 - q) + 1 * (κ * δ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow (mul_nonneg hκ hδ.1.le))
      _ = _ := by dsimp only [B]; ring
  intro x hx n
  induction n generalizing x with
  | zero =>
    intro y
    refine ⟨F.Φ y, ⟨F.contDiff y, fun b => (hF₁ y b).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (div_nonneg (by norm_num) (sub_nonneg.mpr hq₁.le))).trans hB_A) hδ.1.le),
        hF₂ y⟩, rfl⟩
  | succ n ih =>
    intro y
    have hTx := (C.apply_mem_reg_iff x).2 hx
    obtain ⟨φ, hφ, hφEq⟩ := ih (T x) hTx (C.fext x y)
    obtain ⟨η, hη, hηEq, hηD⟩ := hSlope x hx (n + 1) y
    obtain ⟨φ', hφ', hφ'Eq, hφD⟩ := hSlope (T x) hTx n (C.fext x y)
    have hφEq' : φ = φ' := by
      funext b
      have hmem : (φ b, b) ∈ C.fakeLeaf (T x) n F (C.fext x y) := by rw [hφEq]; rfl
      rw [hφ'Eq] at hmem
      exact hmem
    have hφ₁ b : ‖fderiv ℝ φ b‖ ≤ 1 := by
      rw [hφEq']
      exact (hφD b).trans hSlopeOne
    have hη₁ b : ‖fderiv ℝ η b‖ ≤ 1 := (hηD b).trans hSlopeOne
    have hMove : ∀ b, (C.fext x (η b, b)).1 = φ (C.fext x (η b, b)).2 := by
      intro b
      have hmem : (η b, b) ∈ C.fakeLeaf x (n + 1) F y := by rw [hηEq]; rfl
      rw [show C.fakeLeaf x (n + 1) F y = C.fext x ⁻¹' C.fakeLeaf (T x) n F (C.fext x y) by
        simp only [LyapunovCharts.fakeLeaf, LyapunovCharts.fwd_succ_first,
          Function.comp_apply, preimage_comp]] at hmem
      have hmem' : C.fext x (η b, b) ∈ C.fakeLeaf (T x) n F (C.fext x y) := hmem
      rwa [hφEq] at hmem'
    obtain ⟨Γ, hΓ₁, hΓ₂⟩ := hΓ δ ⟨hδ.1,hδΓ⟩ T μ du ds C x hx
    refine ⟨η, ⟨hη, fun b => (hηD b).trans
      (mul_le_mul_of_nonneg_right hB_A hδ.1.le), ?_⟩, hηEq⟩
    intro b b'
    by_cases hdist : ‖b - b'‖ ≤ 1
    · have h := norm_fderiv_fakeLeaf_holder_step C (hK x hx) ha haC
        (mul_nonneg hA₀ hδ.1.le) hφ.1 hη hη₁ hφ₁ hφ.2.2 hMove Γ
        (fun z L hL => (hΓ₁ z L hL).1) hΓ₂ hδ.1.le hdist
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
      have h := mul_le_mul_of_nonneg_right hContract hδ.1.le
      change (q * (K : ℝ) ^ a) * (A * δ) + 6 * δ ≤ A * δ
      linarith only [h, show (q * (K : ℝ) ^ a * A + 6) * δ =
          q * (K : ℝ) ^ a * (A * δ) + 6 * δ by ring]
    · calc
        _ ≤ ‖fderiv ℝ η b‖ + ‖fderiv ℝ η b'‖ := norm_sub_le _ _
        _ ≤ 2 * B * δ := by nlinarith [hηD b, hηD b']
        _ ≤ A * δ := mul_le_mul_of_nonneg_right hA hδ.1.le
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hA₀ hδ.1.le)
          (Real.one_le_rpow (le_of_not_ge hdist) ha.le)

/-- For a uniformly bounded Lyapunov chart system, the Hölder graph
transform gives one slope constant and a positive exponent. An affine
terminal foliation has zero variation of its graph derivatives. -/
theorem fakeLeaf_graph_isC1Hol_of_const_deriv (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∃ A > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      A * δ ≤ 1 ∧ ∃ a ∈ Ioc 0 C.α₂, ∀ F : CSGraphFoliation du ds,
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ δ) →
        (∀ y b c, fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) c) →
        ∀ x ∈ C.reg, ∀ n y, ∃ η : Eu ds → Eu du,
          IsC1Hol a (A * δ) η ∧ C.fakeLeaf x n F y = {p | p.1 = η p.2} := by
  obtain ⟨δ₁, hδ₁, hGraph⟩ := fakeLeaf_graph_isC1Hol (M := M) lam hlam
  let q₀ := Real.exp (-lam / 2)
  have hq₀ : 0 < q₀ := Real.exp_pos _
  have hq₁ : q₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let B := 2 / (1 - q₀) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let A := max (2 * B) (12 / (1 - q₀))
  have hA : 0 < A := (mul_pos (by norm_num) hB).trans_le (le_max_left _ _)
  let K : ℝ≥0 := (max 1 K₀ + 1).toNNReal
  have hK : (K : ℝ) = max 1 K₀ + 1 :=
    Real.coe_toNNReal _ (add_nonneg (zero_le_one.trans (le_max_left _ _)) zero_le_one)
  have hK₀ : 0 < (K : ℝ) := by rw [hK]; linarith [le_max_left 1 K₀]
  refine ⟨min δ₁ (min ((lam / 2) ^ 2) (min 1 A⁻¹)), by positivity, A, hA, ?_⟩
  intro δ hδ T μ du ds C hCK
  have hδ₁' := hδ.2.trans_le (min_le_left _ _)
  have hδ' := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδone := hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδInv := hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hAδ : A * δ ≤ 1 := by
    simpa only [mul_inv_cancel₀ hA.ne'] using mul_le_mul_of_nonneg_left hδInv.le hA.le
  have hQ : Real.exp (-lam + Real.sqrt δ) ≤ q₀ := by
    apply Real.exp_le_exp.mpr
    linarith [(Real.sqrt_lt' (show 0 < lam / 2 by positivity)).mpr hδ']
  have hBq : 2 / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 ≤ B := by
    change 2 / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 ≤ 2 / (1 - q₀) + 1
    refine add_le_add (div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ) by norm_num)
      (sub_pos.mpr hq₁) ?_) le_rfl
    linarith
  let f (a : ℝ) := q₀ * (K : ℝ) ^ a
  have hfc : Continuous f := continuous_const.mul (Real.continuous_const_rpow hK₀.ne')
  have hf₀ : f 0 < (1 + q₀) / 2 := by simp only [f, Real.rpow_zero, mul_one]; linarith
  obtain ⟨s, hs, hBall⟩ := Metric.mem_nhds_iff.mp (hfc.continuousAt.eventually_lt continuousAt_const hf₀)
  let a := min (s / 2) C.α₂
  have ha : 0 < a := lt_min (by positivity) C.α₂_pos
  have haC : a ≤ C.α₂ := min_le_right _ _
  have haρ : a < s := (min_le_left _ _).trans_lt (by linarith)
  have hqa : f a < (1 + q₀) / 2 := hBall (by rwa [Metric.mem_ball, Real.dist_eq,
    sub_zero, abs_of_pos ha])
  have hA₁ : 2 * B ≤ A := le_max_left _ _
  have hA₂ : 12 / (1 - q₀) ≤ A := le_max_right _ _
  have hCon : Real.exp (-lam + Real.sqrt δ) * (K : ℝ) ^ a * A + 6 ≤ A := by
    have hqCost : Real.exp (-lam + Real.sqrt δ) * (K : ℝ) ^ a ≤ (1 + q₀) / 2 :=
      (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hK₀.le _)).trans hqa.le
    have hProd := mul_le_mul_of_nonneg_right hqCost hA.le
    have hAux := (div_le_iff₀ (sub_pos.mpr hq₁)).mp hA₂
    nlinarith only [hProd, hAux]
  have hLip (x : M) (hx : x ∈ C.reg) : LipschitzWith K (C.fext x) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have hΔ := (C.lipschitz_pert x hx).dist_le_mul p q
    rw [Real.coe_toNNReal _ hδ.1.le, dist_eq_norm, dist_eq_norm] at hΔ
    let A₀ := C.lin x
    have hLin : ‖A₀ (p - q)‖ ≤ K₀ * ‖p - q‖ :=
      (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((C.norm_lin_le x hx).trans hCK) (norm_nonneg _))
    change ‖C.fext x p - C.fext x q‖ ≤ (K : ℝ) * ‖p - q‖
    have hEq : C.fext x p - C.fext x q =
        ((C.fext x p - A₀ p) - (C.fext x q - A₀ q)) + A₀ (p - q) := by
      rw [map_sub]
      abel
    rw [hEq]
    calc
      _ ≤ ‖(C.fext x p - A₀ p) - (C.fext x q - A₀ q)‖ + ‖A₀ (p - q)‖ := norm_add_le _ _
      _ ≤ δ * ‖p - q‖ + K₀ * ‖p - q‖ := add_le_add hΔ hLin
      _ = (δ + K₀) * ‖p - q‖ := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith [le_max_right 1 K₀]) (norm_nonneg _)
  refine ⟨hAδ, a, ⟨ha, haC⟩, fun F hF hFC => ?_⟩
  have hBδ : (2 / (1 - Real.exp (-lam + Real.sqrt δ)) + 1) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hBq.trans ((show B ≤ 2 * B by linarith).trans hA₁))
      hδ.1.le).trans hAδ
  exact hGraph δ ⟨hδ.1, hδ₁'⟩ T μ du ds C K hLip a ha haC 1 zero_le_one A hBδ
    ((mul_le_mul_of_nonneg_left hBq (by norm_num)).trans hA₁) hCon F
    (fun y b => by simpa only [one_mul] using hF y b) (fun y b c => by
      rw [hFC y b c, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hA.le hδ.1.le) (Real.rpow_nonneg (norm_nonneg _) _))

end RenormalisationCLT.Pesin.Maldonado
