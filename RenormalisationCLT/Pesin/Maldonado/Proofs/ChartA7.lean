import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA6
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Nonlinear pullback of a centre-stable graph
-/

open Filter Set MeasureTheory Function
open scoped ContDiff Topology NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A global family of unique solutions to a smooth implicit equation is smooth whenever the
partial derivative in the solved coordinate is invertible. -/
private theorem contDiff_of_unique_vertical_zeros
    {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℝ U] [NormedSpace ℝ V] [CompleteSpace U] [CompleteSpace V]
    {F : V × U → U} {g : V → U} (hF : ContDiff ℝ 1 F)
    (hzero : ∀ b a, F (b, a) = 0 ↔ a = g b)
    (hinv : ∀ b, (fderiv ℝ F (b, g b) ∘L ContinuousLinearMap.inr ℝ V U).IsInvertible) :
    ContDiff ℝ 1 g := by
  rw [contDiff_iff_contDiffAt]
  intro b
  have hB : ContDiffAt ℝ 1 F (b, g b) := hF.contDiffAt
  have hb : F (b, g b) = 0 := (hzero b (g b)).2 rfl
  have hev := hB.eventually_apply_implicitFunction one_ne_zero (hinv b)
  have heq : hB.implicitFunction one_ne_zero (hinv b) =ᶠ[𝓝 b] g := by
    filter_upwards [hev] with a ha
    exact (hzero a _).1 (ha.trans hb)
  exact (hB.contDiffAt_implicitFunction one_ne_zero (hinv b)).congr_of_eventuallyEq heq.symm

/-- The derivative of a smooth family satisfying a vertical equation is tangent to that
equation's zero set. -/
private theorem fderiv_vertical_zeros
    {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℝ U] [NormedSpace ℝ V]
    {F : V × U → U} {g : V → U} (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g)
    (hzero : ∀ b, F (b, g b) = 0) (b v : V) :
    fderiv ℝ F (b, g b) (v, fderiv ℝ g b v) = 0 := by
  have hG := ((hasFDerivAt_id b).prodMk ((hg.differentiable one_ne_zero b).hasFDerivAt))
  have h := (hF.differentiable one_ne_zero (b, g b)).hasFDerivAt.comp b hG
  have hconst : (fun a => F (a, g a)) = fun _ => 0 := funext hzero
  change HasFDerivAt (fun a => F (a, g a)) _ b at h
  rw [hconst] at h
  have heq := h.fderiv
  change fderiv ℝ (Function.const V (0 : U)) b = _ at heq
  rw [fderiv_const] at heq
  have hv := congrArg (fun D : V →L[ℝ] U => D v) heq.symm
  exact hv

private theorem exists_unique_vertical_zero
    {du ds : ℕ} {F : Coord du ds → Coord du ds} {A : Eu du ≃L[ℝ] Eu du}
    {G : Eu ds → Eu ds} {e : Coord du ds → Coord du ds}
    (hdecomp : ∀ a b, F (a, b) = (A a, G b) + e (a, b))
    {δ κ : ℝ≥0} (he : LipschitzWith δ e) {φ : Eu ds → Eu du} (hφ : LipschitzWith κ φ)
    (hsmall : ‖(A.symm : Eu du →L[ℝ] Eu du)‖₊ * (κ * δ + δ) < 1) (b : Eu ds) :
    ∃! a, (F (a, b)).1 = φ (F (a, b)).2 := by
  let step (a : Eu du) := A.symm (φ (F (a, b)).2 - (e (a, b)).1)
  have hstep (a : Eu du) : IsFixedPt step a ↔ (F (a, b)).1 = φ (F (a, b)).2 := by
    change A.symm (φ (F (a, b)).2 - (e (a, b)).1) = a ↔ (F (a, b)).1 = φ (F (a, b)).2
    have h := congrArg Prod.fst (hdecomp a b)
    change (F (a, b)).1 = A a + (e (a, b)).1 at h
    constructor
    · intro ha
      have he := congrArg A ha
      rw [A.apply_symm_apply] at he
      exact h.trans ((sub_eq_iff_eq_add.mp he).symm)
    · intro ha
      apply A.injective
      rw [A.apply_symm_apply]
      exact sub_eq_iff_eq_add.mpr (ha.symm.trans h)
  have hlip : LipschitzWith (‖(A.symm : Eu du →L[ℝ] Eu du)‖₊ * (κ * δ + δ)) step := by
    apply LipschitzWith.of_dist_le_mul
    intro a a'
    have hδb := he.dist_le_mul (a, b) (a', b)
    have hprod : ((a, b) : Coord du ds) - (a', b) = (a - a', 0) := by simp
    rw [dist_eq_norm, dist_eq_norm, hprod, ChartA.norm_inl] at hδb
    have h1 := norm_fst_le (e (a, b) - e (a', b))
    have h2 := norm_snd_le (e (a, b) - e (a', b))
    rw [dist_eq_norm, dist_eq_norm]
    change ‖A.symm (φ (F (a, b)).2 - (e (a, b)).1) -
      A.symm (φ (F (a', b)).2 - (e (a', b)).1)‖ ≤ _
    rw [← map_sub]
    refine ((A.symm : Eu du →L[ℝ] Eu du).le_opNorm _).trans ?_
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [show (φ (F (a, b)).2 - (e (a, b)).1) - (φ (F (a', b)).2 - (e (a', b)).1) =
      (φ (F (a, b)).2 - φ (F (a', b)).2) - ((e (a, b)).1 - (e (a', b)).1) by abel]
    have hFst : ‖(e (a, b)).1 - (e (a', b)).1‖ ≤ (δ : ℝ) * ‖a - a'‖ := h1.trans hδb
    have hSnd : ‖(e (a, b)).2 - (e (a', b)).2‖ ≤ (δ : ℝ) * ‖a - a'‖ := h2.trans hδb
    have hPhi : ‖φ (F (a, b)).2 - φ (F (a', b)).2‖ ≤ ((κ : ℝ) * δ) * ‖a - a'‖ := by
      have hsdiff : (F (a, b)).2 - (F (a', b)).2 =
          (e (a, b)).2 - (e (a', b)).2 := by
        rw [hdecomp a b, hdecomp a' b]
        simp
      have hbound := hφ.dist_le_mul (F (a, b)).2 (F (a', b)).2
      rw [dist_eq_norm, dist_eq_norm, hsdiff] at hbound
      exact hbound.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hSnd κ.coe_nonneg)
    exact (norm_sub_le _ _).trans (by linarith)
  have hc : ContractingWith (‖(A.symm : Eu du →L[ℝ] Eu du)‖₊ * (κ * δ + δ)) step := ⟨hsmall, hlip⟩
  refine ⟨ContractingWith.fixedPoint step hc, (hstep _).1 (hc.fixedPoint_isFixedPt), fun a ha => ?_⟩
  exact hc.fixedPoint_unique ((hstep _).2 ha)

set_option synthInstance.maxHeartbeats 80000 in
/-- Pulling back one smooth vertical graph yields another smooth graph. The derivative
estimate follows from the inverse graph transform for linear planes. -/
theorem preimage_verticalGraph {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    (C : LyapunovCharts T μ lam δ du ds) {x : M} (hx : x ∈ C.reg)
    (hδ : 0 ≤ δ) (hsmall : 2 * δ < 1) (hδLam : δ ≤ lam)
    (Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → Eu ds →L[ℝ] Eu du)
    (hΓ : ∀ z L, ‖L‖ ≤ 1 →
      fderiv ℝ (C.fext x) z ⁻¹' graphCS L = graphCS (Γ z L) ∧
      ‖Γ z L‖ ≤ Real.exp (-lam + Real.sqrt δ) * ‖L‖ + 2 * δ * min 1 (‖z‖ ^ C.α₂))
    {φ : Eu ds → Eu du} (hφ : ContDiff ℝ 1 φ) {κ : ℝ}
    (hκ : κ ≤ 1) (hφκ : ∀ b, ‖fderiv ℝ φ b‖ ≤ κ) :
    ∃ ψ : Eu ds → Eu du, ContDiff ℝ 1 ψ ∧
      (C.fext x) ⁻¹' {p | p.1 = φ p.2} = {p | p.1 = ψ p.2} ∧
      ∀ b, ‖fderiv ℝ ψ b‖ ≤ Real.exp (-lam + Real.sqrt δ) * κ + 2 * δ := by
  classical
  let f := (C.fext x : Coord du ds → Coord du ds)
  have hf : ContDiff ℝ 1 f := C.contDiff_fext x
  let A₀ := (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).comp
    ((C.lin x).comp (ContinuousLinearMap.inl ℝ (Eu du) (Eu ds)))
  have hlower (u : Eu du) : Real.exp (lam - δ) * ‖u‖ ≤ ‖A₀ u‖ := C.lin_expand x hx u
  have hAinj : Function.Injective A₀ := by
    intro u v huv
    have hu := hlower (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hu (Real.exp_pos _)))
  have hAsurj : Function.Surjective (A₀ : Eu du →ₗ[ℝ] Eu du) :=
    LinearMap.injective_iff_surjective.mp hAinj
  let A := (LinearEquiv.ofBijective (A₀ : Eu du →ₗ[ℝ] Eu du) ⟨hAinj, hAsurj⟩).toContinuousLinearEquiv
  have hA (u : Eu du) : A u = A₀ u := rfl
  have hAi : ‖(A.symm : Eu du →L[ℝ] Eu du)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    have hl := hlower (A.symm u)
    rw [← hA, A.apply_symm_apply] at hl
    rw [one_mul]
    change ‖A.symm u‖ ≤ ‖u‖
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sub_nonneg.mpr hδLam))).trans hl
  let e : Coord du ds → Coord du ds := fun p => f p - C.lin x p
  let G : Eu ds → Eu ds := fun b => (C.lin x (0, b)).2
  have hdecomp (a : Eu du) (b : Eu ds) : f (a, b) = (A a, G b) + e (a, b) := by
    change f (a, b) = (A a, G b) + (f (a, b) - C.lin x (a, b))
    rw [hA, ChartA.lin_apply C x (a, b)]
    change f (a, b) = (A₀ a, G b) + (f (a, b) - (A₀ a, G b))
    abel
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hφκ 0)
  have hφlip : LipschitzWith κ.toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable one_ne_zero) (fun b => by
      exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hκ0]; exact hφκ b))
  have hcontraction : ‖(A.symm : Eu du →L[ℝ] Eu du)‖₊ *
      (κ.toNNReal * δ.toNNReal + δ.toNNReal) < 1 := by
    apply NNReal.coe_lt_coe.mp
    push_cast
    rw [Real.coe_toNNReal _ hκ0, Real.coe_toNNReal _ hδ]
    calc
      _ ≤ 1 * (1 * δ + δ) := mul_le_mul hAi
        (add_le_add_left (mul_le_mul_of_nonneg_right hκ hδ) δ)
        (by positivity) zero_le_one
      _ < _ := by linarith
  have huniq (b : Eu ds) : ∃! a, (f (a, b)).1 = φ (f (a, b)).2 :=
    exists_unique_vertical_zero hdecomp (C.lipschitz_pert x hx) hφlip hcontraction b
  let ψ : Eu ds → Eu du := fun b => Classical.choose (huniq b)
  have hψ_eq (b : Eu ds) (a : Eu du) : (f (a, b)).1 = φ (f (a, b)).2 ↔ a = ψ b := by
    obtain ⟨h₁, h₂⟩ := Classical.choose_spec (huniq b)
    exact ⟨h₂ a, fun ha => ha.symm ▸ h₁⟩
  let swap := ContinuousLinearEquiv.prodComm ℝ (Eu ds) (Eu du)
  let H : Eu ds × Eu du → Eu du := fun w => (f (swap w)).1 - φ (f (swap w)).2
  have hH : ContDiff ℝ 1 H := by
    have ht := hf.comp swap.contDiff
    exact ht.fst.sub (hφ.comp ht.snd)
  have hHψ (b : Eu ds) (a : Eu du) : H (b, a) = 0 ↔ a = ψ b := by
    change (f (a, b)).1 - φ (f (a, b)).2 = 0 ↔ a = ψ b
    exact sub_eq_zero.trans (hψ_eq b a)
  have hDH (b db : Eu ds) (a da : Eu du) :
      fderiv ℝ H (b, a) (db, da) =
        (fderiv ℝ f (a, b) (da, db)).1 -
          fderiv ℝ φ (f (a, b)).2 (fderiv ℝ f (a, b) (da, db)).2 := by
    have hfd := (hf.differentiable one_ne_zero (a, b)).hasFDerivAt.comp (b, a)
      (swap : Eu ds × Eu du →L[ℝ] Eu du × Eu ds).hasFDerivAt
    have hφd := (hφ.differentiable one_ne_zero (f (a, b)).2).hasFDerivAt.comp (b, a) hfd.snd
    have he := (hfd.fst.sub hφd).fderiv
    change fderiv ℝ H (b, a) = _ at he
    rw [he]
    rfl
  have hpart (b : Eu ds) :
      (fderiv ℝ H (b, ψ b) ∘L ContinuousLinearMap.inr ℝ (Eu ds) (Eu du)).IsInvertible := by
    let Q := fderiv ℝ H (b, ψ b) ∘L ContinuousLinearMap.inr ℝ (Eu ds) (Eu du)
    let p : Coord du ds := (ψ b, b)
    let L := fderiv ℝ φ (f p).2
    have hL : ‖L‖ ≤ 1 := (hφκ _).trans hκ
    have hinj : Function.Injective Q := by
      intro u v huv
      have hzero : Q (u - v) = 0 := by rw [map_sub, huv, sub_self]
      change fderiv ℝ H (b, ψ b) (0, u - v) = 0 at hzero
      rw [hDH] at hzero
      have hv : ((u - v, 0) : Coord du ds) ∈ fderiv ℝ (C.fext x) p ⁻¹' graphCS L :=
        sub_eq_zero.mp hzero
      rw [(hΓ p L hL).1] at hv
      have hu : u - v = Γ p L 0 := hv
      exact sub_eq_zero.mp (hu.trans (map_zero _))
    let B := (LinearEquiv.ofBijective (Q : Eu du →ₗ[ℝ] Eu du)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    exact ⟨B, rfl⟩
  have hψ : ContDiff ℝ 1 ψ := contDiff_of_unique_vertical_zeros hH hHψ hpart
  refine ⟨ψ, hψ, ?_, ?_⟩
  · ext p
    exact hψ_eq p.2 p.1
  · intro b
    let p : Coord du ds := (ψ b, b)
    let L := fderiv ℝ φ (f p).2
    have hL : ‖L‖ ≤ 1 := (hφκ _).trans hκ
    have hψderiv : fderiv ℝ ψ b = Γ p L := by
      apply ContinuousLinearMap.ext
      intro v
      have hz := fderiv_vertical_zeros hH hψ (fun b => (hHψ b (ψ b)).2 rfl) b v
      rw [hDH] at hz
      have hv : ((fderiv ℝ ψ b v, v) : Coord du ds) ∈
          fderiv ℝ (C.fext x) p ⁻¹' graphCS L := sub_eq_zero.mp hz
      rw [(hΓ p L hL).1] at hv
      exact hv
    rw [hψderiv]
    have hmin : min 1 (‖p‖ ^ C.α₂) ≤ 1 := min_le_left _ _
    have hscalar : 2 * δ * min 1 (‖p‖ ^ C.α₂) ≤ 2 * δ :=
      mul_le_of_le_one_right (by positivity) hmin
    exact (hΓ p L hL).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hφκ _) (Real.exp_pos _).le) hscalar)

private theorem fwd_succ_first {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    (C : LyapunovCharts T μ lam δ du ds) (x : M) (n : ℕ) :
    C.fwd x (n + 1) = C.fwd (T x) n ∘ C.fext x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    change C.fext ((⇑T)^[n + 1] x) (C.fwd x (n + 1) z) =
      C.fext ((⇑T)^[n] (T x)) (C.fwd (T x) n (C.fext x z))
    rw [Function.iterate_succ_apply, ih]
    rfl

/-- Finite pullbacks of the centre-stable foliation are graphs with the stated uniform
slope bound. -/
theorem fakeLeaf_graph_proof {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ α₃ δf : ℝ, 0 < α₃ ∧ 0 < δf ∧ ∀ δ ∈ Ioo 0 δf, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg, ∀ n : ℕ, ∀ F : CSGraphFoliation du ds,
      ∀ κ : ℝ, κ ≤ 1 → (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ κ) → ∀ y : Coord du ds,
        ∃ η : Eu ds → Eu du, ContDiff ℝ 1 η ∧ C.fakeLeaf x n F y = {p | p.1 = η p.2} ∧
          ∀ b, ‖fderiv ℝ η b‖ ≤ 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) +
            Real.exp ((-lam + Real.sqrt δ) * n) * κ := by
  obtain ⟨δ₁, hδ₁, hΓ⟩ := graph_transform_cs_proof (M := M) lam hlam
  let freq (δ : ℝ) := Real.exp (-lam + Real.sqrt δ) + 2 * δ
  have hf0 : freq 0 < 1 := by
    simpa [freq] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hfc : Continuous freq := by dsimp [freq]; fun_prop
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), freq δ < 1 :=
    hfc.continuousAt.tendsto.eventually (eventually_lt_nhds hf0)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨1, min δ₁ (min δ₂ (min (1 / 2) lam)), one_pos, by positivity, ?_⟩
  intro δ hδ T μ du ds C x hx n F κ hκ hF y
  let rate := Real.exp (-lam + Real.sqrt δ)
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hd₁ : δ < δ₁ := hδ.2.trans_le (min_le_left _ _)
  have hd₂ : δ < δ₂ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhalf : 2 * δ < 1 := by
    have := hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hdLam : δ ≤ lam := hδ.2.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hbound : rate + 2 * δ < 1 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ0]
    exact hd₂
  have hr0 : 0 ≤ rate := (Real.exp_pos _).le
  have hr1 : rate < 1 := by linarith
  let A := 2 * δ / (1 - rate)
  have hA : 0 ≤ A := div_nonneg (by positivity) (sub_nonneg.mpr hr1.le)
  have hArec : rate * A + 2 * δ = A := by
    have hAeq : A * (1 - rate) = 2 * δ := div_mul_cancel₀ _ (sub_ne_zero.mpr hr1.ne')
    linarith only [show A - A * rate = 2 * δ from by simpa [mul_sub] using hAeq]
  have hgraph : ∃ η : Eu ds → Eu du, ContDiff ℝ 1 η ∧
      C.fakeLeaf x n F y = {p | p.1 = η p.2} ∧
      ∀ b, ‖fderiv ℝ η b‖ ≤ min 1 (A + rate ^ n * κ) := by
    induction n generalizing x y with
    | zero =>
      refine ⟨F.Φ y, F.contDiff y, rfl, fun b => le_min ((hF y b).trans hκ) ?_⟩
      simpa only [pow_zero, one_mul] using (hF y b).trans (le_add_of_nonneg_left hA)
    | succ n ih =>
      have hTx : T x ∈ C.reg := (C.apply_mem_reg_iff x).mpr hx
      obtain ⟨φ, hφ, hφG, hφκ⟩ := ih (T x) hTx (C.fext x y)
      obtain ⟨Γ, hΓx, _⟩ := hΓ δ ⟨hδ.1, hd₁⟩ T μ du ds C x hx
      obtain ⟨η, hη, hηG, hηκ⟩ := preimage_verticalGraph C hx hδ0 hhalf hdLam
        Γ hΓx hφ (min_le_left _ _) hφκ
      refine ⟨η, hη, ?_, fun b => le_min ?_ ?_⟩
      · have hstep : C.fakeLeaf x (n + 1) F y =
            C.fext x ⁻¹' C.fakeLeaf (T x) n F (C.fext x y) := by
          simp only [LyapunovCharts.fakeLeaf, fwd_succ_first, Function.comp_apply, Set.preimage_comp]
        rw [hstep, hφG, hηG]
      · exact (hηκ b).trans ((add_le_add_left
          (mul_le_of_le_one_right hr0 (min_le_left _ _)) _).trans hbound.le)
      · calc
          _ ≤ rate * min 1 (A + rate ^ n * κ) + 2 * δ := hηκ b
          _ ≤ rate * (A + rate ^ n * κ) + 2 * δ :=
            add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hr0) _
          _ = A + rate ^ (n + 1) * κ := by
            rw [mul_add, add_right_comm, hArec, pow_succ']
            ring
  obtain ⟨η, hη, hηG, hηκ⟩ := hgraph
  refine ⟨η, hη, hηG, fun b => (hηκ b).trans ?_⟩
  rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
  exact min_le_right _ _

end RenormalisationCLT.Pesin.Maldonado
