import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Pesin.Charts.AdaptedLocalBounds
import RenormalisationCLT.Pesin.Charts.TemperedExtensions

/-! Lyapunov charts on the regular set, with their globally extended local maps. -/

open Bundle Set Filter Metric MeasureTheory
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCharts

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {S : X ≃ₜ X} {ν : Measure X} {lam₀ δ₀ : ℝ} {u s : ℕ}

/-- The global chart dynamics have derivative Hölder bounds at the original
exponent, with the inverse radius controlling the local constant. -/
def HasFullHolderCharts (C : LocalLyapunovCharts S ν lam₀ δ₀ u s) (β : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C.reg, ∀ p q : Coord u s,
    ‖fderiv ℝ (C.fext x) p - fderiv ℝ (C.fext x) q‖ ≤ B * (C.rad x)⁻¹ * ‖p - q‖ ^ β

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ]
  {d du ds : ℕ} {lam ε : ℝ} {C : CollaredTangentAtlas I μ}
  {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : LyapunovLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) lam ε du ds)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
/-- The local Lyapunov chart axioms follow from the adapted linear data and a
uniform bound on its forward and inverse steps. This construction allows a
smaller Hölder exponent, as needed for comparison between distinct charts. -/
theorem exists_localLyapunovCharts_with_radius_and_step_bounds {β δ θ : ℝ}
    (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hε : ε ≤ δ) (hslow : ε / (β / 2) ≤ δ)
    (hθ : 0 < θ) (hθβ : θ ≤ β / 2) (G : ℝ≥0) (hG : 1 ≤ G)
    (hStep : ∀ x, ‖(D.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ G)
    (hInv : ∀ x, ‖((D.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ G) :
    ∃ C' : LocalLyapunovCharts T.toHomeomorph μ lam δ du ds,
      C'.α₂ = θ ∧ C'.reg = D.reg ∧
        (∀ x : D.reg, C'.chart x = adaptedChart D x) ∧ HasFullHolderCharts C' β ∧
        (∀ x : D.reg, D.K x ≤ (C'.rad x)⁻¹) ∧
        (∀ x : D.reg, MapsTo (C'.chart x) (ball 0 (C'.rad x))
          (closedBall (C.centre (C.pick x)) (C.outer (C.pick x)))) ∧ C'.K = (G : ℝ) := by
  classical
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  let S := T.toHomeomorph.toMeasurableEquiv
  let V := Coord du ds
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η.toNNReal ≤ δ.toNNReal := Real.toNNReal_mono (by dsimp [η]; linarith)
  obtain ⟨s, hs, B, hB, hLocal⟩ := exists_adapted_local_bounds D hT hβ hβ1
  obtain ⟨ρ, hρm, hρ, hρT, F, hF⟩ :=
    exists_tempered_smooth_extensions S D.measurable_K D.one_le_K D.K_apply_le D.K_symm_apply_le
      hβ hβ1 hs (zero_le_one.trans hB) hη D.step (adaptedRep D) G hInv (adaptedRep_zero D)
      (hasFDerivAt_adaptedRep_zero D) (fun x => (hLocal x).2.2.2.1)
      (fun x => (hLocal x).2.2.2.2.1)
  let W := max B ((G : ℝ) + η + 1)
  have hWB : B ≤ W := le_max_left _ _
  have hW : 0 < W := zero_lt_one.trans_le (hB.trans hWB)
  have hW₁ : 1 ≤ W := hB.trans hWB
  let rad (x : M) := ρ x / W
  have hrPos (x : M) : 0 < rad x := div_pos (hρ x).1 hW
  have hrρ (x : M) : rad x ≤ ρ x := div_le_self (hρ x).1.le hW₁
  have hrS (x : M) : rad x ≤ s := (hrρ x).trans
    (((hρ x).2.1.trans (min_le_right _ _)).trans (by linarith))
  have hrB (x : M) : B * D.K x ≤ (rad x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (hrPos x)]
    change B * D.K x * (ρ x / W) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ hW]
    have h := mul_le_mul_of_nonneg_left (hρ x).2.2 (zero_le_one.trans hB)
    calc
      _ = B * (D.K x * ρ x) := by ring
      _ ≤ B := by simpa only [mul_one] using h
      _ ≤ 1 * W := by simpa
  have hrMetric (x : M) : B ≤ (rad x)⁻¹ :=
    (le_mul_of_one_le_right (zero_le_one.trans hB) (D.one_le_K x)).trans (hrB x)
  have hregae : ∀ᵐ x ∂μ, x ∈ D.reg := ae_iff.mpr D.measure_reg_compl
  let z : D.reg := ⟨hregae.exists.choose, hregae.exists.choose_spec⟩
  let chart (x : M) : OpenPartialHomeomorph V M :=
    if h : x ∈ D.reg then adaptedChart D ⟨x, h⟩ else adaptedChart D z
  let fext (x : M) : V ≃ₜ V := if h : x ∈ D.reg then F ⟨x, h⟩ else Homeomorph.refl V
  let lin (x : M) : V →L[ℝ] V :=
    if h : x ∈ D.reg then (D.step ⟨x, h⟩ : V →L[ℝ] V) else ContinuousLinearMap.id ℝ V
  have hchart (x : D.reg) : chart x = adaptedChart D x := dite_eq_left x.property
  have hfext (x : D.reg) : fext x = F x := dite_eq_left x.property
  have hlin (x : D.reg) : lin x = (D.step x : V →L[ℝ] V) := dite_eq_left x.property
  have hAt (x : M) (hx : x ∈ D.reg) : (T x : M) ∈ D.reg := (D.apply_mem_reg_iff x).mpr hx
  have hSmall (x : D.reg) {p : V} (hp : p ∈ ball (0 : V) (rad x)) :
      p ∈ closedBall (0 : V) (ρ x) ∧ p ∈ closedBall (0 : V) s :=
    ⟨closedBall_subset_closedBall (hrρ x) (ball_subset_closedBall hp),
      closedBall_subset_closedBall (hrS x) (ball_subset_closedBall hp)⟩
  have hForward (x : D.reg) {p : V} (hp : p ∈ closedBall (0 : V) (ρ x)) :
      F x p ∈ (chart (T x)).source ∧ chart (T x) (F x p) = T (chart x p) := by
    have hp' : p ∈ closedBall (0 : V) s := closedBall_subset_closedBall
      (((hρ x).2.1.trans (min_le_right _ _)).trans (by linarith)) hp
    rw [(hF x).1 p hp, hchart x, hchart (⟨T x, hAt x x.property⟩ : D.reg)]
    exact (hLocal x).2.2.1 p hp'
  have hn₁ (x : D.reg) : (F x) 0 = 0 := (hF x).2.2.2.1
  have hn₂ (x : D.reg) : (F x).symm 0 = 0 :=
    (F x).injective (by rw [(F x).apply_symm_apply, hn₁])
  have hfderiv (x : D.reg) : fderiv ℝ (F x) 0 = (D.step x : V →L[ℝ] V) := (hF x).2.2.2.2.1
  let hDraft : LocalLyapunovCharts T.toHomeomorph μ lam δ du ds := {
    α₂ := θ
    α₂_pos := hθ
    α₂_le_one := hθβ.trans (by linarith)
    K := G
    one_le_K := by exact_mod_cast hG
    reg := D.reg
    measurableSet_reg := D.measurableSet_reg
    measure_reg_compl := D.measure_reg_compl
    apply_mem_reg_iff := D.apply_mem_reg_iff
    rad := rad
    measurable_rad := hρm.div_const W
    rad_pos := fun x _ => hrPos x
    rad_le_one := fun x => (hrρ x).trans ((hρ x).2.1.trans (min_le_left _ _))
    rad_apply_le := fun x _ => by
      change ρ (S x) / W ≤ Real.exp δ * (ρ x / W)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((hρT x).2.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hslow) (hρ x).1.le)) hW.le
    le_rad_apply := fun x _ => by
      change Real.exp (-δ) * (ρ x / W) ≤ ρ (S x) / W
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg hslow)) (hρ x).1.le).trans (hρT x).1) hW.le
    chart := chart
    chart_zero := fun x hx => by rw [hchart (⟨x, hx⟩ : D.reg), adaptedChart_zero]
    ball_subset_source := fun x hx p hp => by
      rw [hchart (⟨x, hx⟩ : D.reg)]
      exact (hLocal ⟨x, hx⟩).1 (hSmall ⟨x, hx⟩ hp).2
    dist_chart_le := fun x hx p hp q hq => by
      rw [hchart (⟨x, hx⟩ : D.reg)]
      exact ((hLocal ⟨x, hx⟩).2.1 p (hSmall ⟨x, hx⟩ hp).2 q (hSmall ⟨x, hx⟩ hq).2).1.trans
        (mul_le_mul_of_nonneg_right (hrMetric x) dist_nonneg)
    dist_le_chart := fun x hx p hp q hq => by
      rw [hchart (⟨x, hx⟩ : D.reg)]
      exact ((hLocal ⟨x, hx⟩).2.1 p (hSmall ⟨x, hx⟩ hp).2 q (hSmall ⟨x, hx⟩ hq).2).2.trans
        (mul_le_mul_of_nonneg_right (hrB x) dist_nonneg)
    fext := fext
    contDiff_fext := fun x => by
      by_cases hx : x ∈ D.reg
      · rw [hfext (⟨x, hx⟩ : D.reg)]
        exact (hF ⟨x, hx⟩).2.1
      · rw [show fext x = Homeomorph.refl V from dite_eq_right hx]
        exact (contDiff_id : ContDiff ℝ 1 (id : V → V))
    contDiff_fext_symm := fun x => by
      by_cases hx : x ∈ D.reg
      · rw [hfext (⟨x, hx⟩ : D.reg)]
        exact (hF ⟨x, hx⟩).2.2.1
      · rw [show fext x = Homeomorph.refl V from dite_eq_right hx]
        exact (contDiff_id : ContDiff ℝ 1 (id : V → V))
    fext_zero := fun x => by
      by_cases hx : x ∈ D.reg
      · rw [hfext (⟨x, hx⟩ : D.reg), hn₁]
      · rw [show fext x = Homeomorph.refl V from dite_eq_right hx]
        rfl
    chart_fext := fun x hx p hp => by
      rw [hfext (⟨x, hx⟩ : D.reg)]
      exact hForward ⟨x, hx⟩ (hSmall ⟨x, hx⟩ hp).1
    chart_fext_symm := fun x hx p hp => by
      let y : D.reg := ⟨x, hx⟩
      rw [hfext y]
      have hL := (hF y).2.2.2.2.2.2.2.1.dist_le_mul p 0
      simp only [hn₂ y, map_zero, sub_zero, dist_zero_right,
        Real.coe_toNNReal _ hη.le] at hL
      have hInvNorm : ‖((D.step y).symm : V →L[ℝ] V)‖ ≤ G := hInv y
      have hpN : ‖p‖ < rad x := mem_ball_zero_iff.mp hp
      have hBound : ‖(F y).symm p‖ ≤ ((G : ℝ) + η) * ‖p‖ := by
        calc
          _ ≤ ‖(F y).symm p - (D.step y).symm p‖ + ‖(D.step y).symm p‖ := by
            simpa only [sub_add_cancel] using norm_add_le ((F y).symm p - (D.step y).symm p) ((D.step y).symm p)
          _ ≤ η * ‖p‖ + (G : ℝ) * ‖p‖ := add_le_add hL
            (((D.step y).symm.toContinuousLinearMap.le_opNorm p).trans
              (mul_le_mul_of_nonneg_right hInvNorm (norm_nonneg _)))
          _ = _ := by ring
      have hPrev : (F y).symm p ∈ closedBall (0 : V) (ρ x) := by
        rw [mem_closedBall_zero_iff]
        have hWG : (G : ℝ) + η ≤ W :=
          (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
        calc
          _ ≤ ((G : ℝ) + η) * ‖p‖ := hBound
          _ ≤ W * rad x := mul_le_mul hWG hpN.le (norm_nonneg _) hW.le
          _ = _ := by dsimp [rad]; rw [mul_comm, div_mul_cancel₀ _ hW.ne']
      have hback := hForward y hPrev
      rw [(F y).apply_symm_apply] at hback
      refine ⟨?_, ?_⟩
      · rw [hchart y]
        exact (hLocal y).1 (closedBall_subset_closedBall
          (((hρ x).2.1.trans (min_le_right _ _)).trans (by linarith)) hPrev)
      · have heq := congrArg T.symm hback.2
        rw [T.symm_apply_apply] at heq
        exact heq.symm
    lin := lin
    fderiv_fext_zero := fun x => by
      by_cases hx : x ∈ D.reg
      · rw [hfext (⟨x, hx⟩ : D.reg), hlin (⟨x, hx⟩ : D.reg), hfderiv]
      · rw [show fext x = Homeomorph.refl V from dite_eq_right hx,
          show lin x = ContinuousLinearMap.id ℝ V from dite_eq_right hx]
        exact (hasFDerivAt_id (0 : V)).fderiv
    lin_inl_snd := fun x a => by
      by_cases hx : x ∈ D.reg
      · rw [hlin (⟨x, hx⟩ : D.reg)]
        exact (D.step_expand ⟨x, hx⟩ a).1
      · rw [show lin x = ContinuousLinearMap.id ℝ V from dite_eq_right hx]
        rfl
    lin_inr_fst := fun x b => by
      by_cases hx : x ∈ D.reg
      · rw [hlin (⟨x, hx⟩ : D.reg)]
        exact (D.step_contract ⟨x, hx⟩ b).1
      · rw [show lin x = ContinuousLinearMap.id ℝ V from dite_eq_right hx]
        rfl
    norm_lin_le := fun x hx => by rw [hlin (⟨x, hx⟩ : D.reg)]; exact hStep ⟨x, hx⟩
    norm_fderiv_symm_le := fun x hx => by
      rw [hfext (⟨x, hx⟩ : D.reg), (hF ⟨x, hx⟩).2.2.2.2.2.1]
      exact hInv ⟨x, hx⟩
    lin_expand := fun x hx a => by
      rw [hlin (⟨x, hx⟩ : D.reg)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_left hε _)) (norm_nonneg _)).trans
        (D.step_expand ⟨x, hx⟩ a).2
    lin_contract := fun x hx b => by
      rw [hlin (⟨x, hx⟩ : D.reg)]
      exact (D.step_contract ⟨x, hx⟩ b).2.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) (norm_nonneg _))
    lipschitz_pert := fun x hx => by
      rw [hfext (⟨x, hx⟩ : D.reg), hlin (⟨x, hx⟩ : D.reg)]
      exact (hF ⟨x, hx⟩).2.2.2.2.2.2.1.weaken hηδ
    lipschitz_pert_symm := fun x hx => by
      rw [hfext (⟨x, hx⟩ : D.reg), (hF ⟨x, hx⟩).2.2.2.2.2.1]
      exact (hF ⟨x, hx⟩).2.2.2.2.2.2.2.1.weaken hηδ
    holder_fderiv := fun x hx p q => by
      let y : D.reg := ⟨x, hx⟩
      rw [hfext y]
      rcases (norm_nonneg (p - q)).eq_or_lt with hzero | hpq
      · have hpq' := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        subst q
        simp [hθ.ne']
      by_cases hsmall : ‖p - q‖ ≤ 1
      · exact ((hF y).2.2.2.2.2.2.2.2.1 p q).trans
          (mul_le_mul (by dsimp [η]; linarith) (Real.rpow_le_rpow_of_exponent_ge hpq hsmall hθβ)
            (Real.rpow_nonneg (norm_nonneg _) _) hδ.le)
      · have hDerivative (v : V) : ‖fderiv ℝ (F y) v - (D.step y : V →L[ℝ] V)‖ ≤ η := by
          have h := norm_fderiv_le_of_lipschitz ℝ (E := V) (F := V) (x₀ := v) (hF y).2.2.2.2.2.2.1
          change ‖fderiv ℝ ((F y : V → V) - (↑(D.step y : V →L[ℝ] V) : V → V)) v‖ ≤ _ at h
          rw [(((hF y).2.1.differentiable one_ne_zero v).hasFDerivAt.sub
            (D.step y).toContinuousLinearMap.hasFDerivAt).fderiv, Real.coe_toNNReal _ hη.le] at h
          exact h
        calc
          _ = ‖(fderiv ℝ (F y) p - (D.step y : V →L[ℝ] V)) -
              (fderiv ℝ (F y) q - (D.step y : V →L[ℝ] V))‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ η + η := (norm_sub_le _ _).trans (add_le_add (hDerivative p) (hDerivative q))
          _ = δ := by dsimp [η]; ring
          _ ≤ _ := le_mul_of_one_le_right hδ.le (Real.one_le_rpow (le_of_not_ge hsmall) hθ.le)
  }
  let Bfull := 1 + 8 * (PesinCore.bumpC1 V + PesinCore.bumpC2 V) * (2 : ℝ) ^ β
  have hBF : 0 ≤ Bfull := by
    have := PesinCore.bumpC1_nonneg V
    have := PesinCore.bumpC2_nonneg V
    dsimp [Bfull]
    positivity
  refine ⟨hDraft, rfl, rfl, hchart, ⟨Bfull, hBF, ?_⟩, (fun x => ?_),
    (fun x p hp => ?_), rfl⟩
  rotate_left
  · exact (le_mul_of_one_le_left (zero_le_one.trans (D.one_le_K x)) hB).trans (hrB x)
  · change chart x p ∈ _
    rw [hchart x]
    exact (hLocal x).2.2.2.2.2 (hSmall x hp).2
  intro x hx p q
  let y : D.reg := ⟨x, hx⟩
  change ‖fderiv ℝ (fext x) p - fderiv ℝ (fext x) q‖ ≤ Bfull * (rad x)⁻¹ * ‖p - q‖ ^ β
  rw [hfext y]
  exact ((hF y).2.2.2.2.2.2.2.2.2 p q).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hrB x) hBF) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Local Lyapunov charts with a radius bound and image in the ordinary collar. -/
theorem exists_localLyapunovCharts_with_radius_bound {β δ θ : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hε : ε ≤ δ) (hslow : ε / (β / 2) ≤ δ)
    (hθ : 0 < θ) (hθβ : θ ≤ β / 2) (G : ℝ≥0) (hG : 1 ≤ G)
    (hStep : ∀ x, ‖(D.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ G)
    (hInv : ∀ x, ‖((D.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ G) :
    ∃ C' : LocalLyapunovCharts T.toHomeomorph μ lam δ du ds,
      C'.α₂ = θ ∧ C'.reg = D.reg ∧
        (∀ x : D.reg, C'.chart x = adaptedChart D x) ∧ HasFullHolderCharts C' β ∧
        (∀ x : D.reg, D.K x ≤ (C'.rad x)⁻¹) ∧
        (∀ x : D.reg, MapsTo (C'.chart x) (ball 0 (C'.rad x))
          (closedBall (C.centre (C.pick x)) (C.outer (C.pick x)))) := by
  obtain ⟨C', hα, hreg, hchart, hfull, hr, hcollar, _⟩ :=
    exists_localLyapunovCharts_with_radius_and_step_bounds D hT hβ hβ1 hδ hε hslow hθ hθβ G hG hStep hInv
  exact ⟨C', hα, hreg, hchart, hfull, hr, hcollar⟩

/-- The local Lyapunov chart axioms follow from the adapted linear data and
uniform bounds on the forward and inverse steps. -/
theorem exists_localLyapunovCharts {β δ θ : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hε : ε ≤ δ) (hslow : ε / (β / 2) ≤ δ)
    (hθ : 0 < θ) (hθβ : θ ≤ β / 2) (G : ℝ≥0) (hG : 1 ≤ G)
    (hStep : ∀ x, ‖(D.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ G)
    (hInv : ∀ x, ‖((D.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ G) :
    ∃ C' : LocalLyapunovCharts T.toHomeomorph μ lam δ du ds,
      C'.α₂ = θ ∧ C'.reg = D.reg ∧
        (∀ x : D.reg, C'.chart x = adaptedChart D x) ∧ HasFullHolderCharts C' β := by
  obtain ⟨C', hα, hreg, hchart, hfull, _, _⟩ :=
    exists_localLyapunovCharts_with_radius_bound D hT hβ hβ1 hδ hε hslow hθ hθβ G hG hStep hInv
  exact ⟨C', hα, hreg, hchart, hfull⟩

end RenormalisationCLT.Pesin.Maldonado
