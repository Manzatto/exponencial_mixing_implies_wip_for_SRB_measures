import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA5
import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Pesin.Unstable.GlobalChartExtension

/-! Graph coordinates for the pullback of a vertical foliation under a change of chart. -/

open Set
open scoped NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 65000

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- Fibers of a smooth horizontal coordinate close to the first projection form
a global (C^1) centre-stable graph foliation. It is enough to extend the horizontal
coordinate of the chart transition. The second coordinate is used as the graph parameter. -/
theorem exists_csGraphFoliation_of_near_projection (g : Coord du ds → Eu du)
    (hg : ContDiff ℝ 1 g) {e : ℝ≥0}
    (hLip : LipschitzWith e (fun p => g p - p.1)) (he : (e : ℝ) ≤ 1 / 2) :
    ∃ F : CSGraphFoliation du ds,
      (∀ y, F.leaf y = {p | g p = g y}) ∧
      ∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ 2 * (e : ℝ) := by
  let E := Coord du ds
  let A := ContinuousLinearEquiv.refl ℝ E
  let h : E → E := fun p => (g p - p.1, 0)
  have hSmooth : ContDiff ℝ 1 h := (hg.sub contDiff_fst).prodMk contDiff_const
  have hLip' : LipschitzWith e h := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    change max (dist (g p - p.1) (g q - q.1)) (dist (0 : Eu ds) 0) ≤ (e : ℝ) * dist p q
    rw [dist_self, max_eq_left dist_nonneg]
    exact hLip.dist_le_mul p q
  have hK : ‖(A.symm : E →L[ℝ] E)‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
  obtain ⟨f, hf, _, hfInv, hDev⟩ :=
    PesinCore.exists_homeomorph_add_lipschitz A hSmooth hLip' hK (by simpa using he)
  have hfEq (p : E) : f p = (g p, p.2) := by
    rw [hf]
    change p + (g p - p.1, 0) = (g p, p.2)
    refine Prod.ext ?_ ?_
    · change p.1 + (g p - p.1) = g p
      abel
    · exact add_zero _
  have hfInv₂ (p : E) : (f.symm p).2 = p.2 := by
    have heq := f.apply_symm_apply p
    rw [hfEq] at heq
    have h := congrArg (fun z : E => z.2) heq
    exact h
  let Φ (y : E) (b : Eu ds) := (f.symm (g y, b)).1
  have hChar (y p : E) : p.1 = Φ y p.2 ↔ g p = g y := by
    constructor
    · intro h₁
      have hEq : p = f.symm (g y, p.2) := Prod.ext h₁ (hfInv₂ (g y, p.2)).symm
      have hp := congrArg f hEq
      rw [f.apply_symm_apply, hfEq] at hp
      exact congrArg Prod.fst hp
    · intro h₁
      have hp : f p = (g y, p.2) := by rw [hfEq, h₁]
      exact congrArg (fun z : E => z.1) ((f.symm_apply_eq).mpr hp.symm).symm
  have hΦ (y : E) : ContDiff ℝ 1 (Φ y) :=
    (hfInv.comp (contDiff_const.prodMk contDiff_id)).fst
  let F : CSGraphFoliation du ds :=
    { Φ := Φ
      mem_self := fun y => (hChar y y).2 rfl
      eq_of_mem := fun y p hp => by
        have hp' := (hChar y p).1 hp
        funext b
        simp only [Φ, hp']
      contDiff := hΦ }
  refine ⟨F, fun y => Set.ext fun p => hChar y p, ?_⟩
  have hDev' : LipschitzWith (2 * e) (fun p : E => f.symm p - p) := by
    simpa only [one_pow, mul_one, A, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply] using hDev
  intro y b
  let sl (u : Eu ds) : E := (g y, u)
  have hsl : LipschitzWith 1 sl := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change max (dist (g y) (g y)) (dist u v) ≤ (1 : ℝ) * dist u v
    rw [dist_self, max_eq_right dist_nonneg, one_mul]
  have hProj : LipschitzWith 1 (Prod.fst : E → Eu du) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq, le_max_left]
  have hbound : LipschitzWith (2 * e) (fun u => Φ y u - g y) := by
    have hEq : (fun u => Φ y u - g y) = Prod.fst ∘ (fun p : E => f.symm p - p) ∘ sl := rfl
    rw [hEq]
    simpa only [one_mul, mul_one] using hProj.comp (hDev'.comp hsl)
  have hder := norm_fderiv_le_of_lipschitz ℝ (x₀ := b) hbound
  have hEq := ((hΦ y).differentiable one_ne_zero b).hasFDerivAt.sub_const (g y)
  rw [hEq.fderiv] at hder
  exact_mod_cast hder

open Metric PesinCore in
/-- A local horizontal coordinate can be cut off against the first projection.
Its level sets then agree with a global graph foliation on the inner ball. -/
theorem exists_csGraphFoliation_of_local_near_projection (g : Coord du ds → Eu du)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ z ∈ closedBall 0 (2 * ρ), ContDiffAt ℝ 1 g z) {e : ℝ≥0}
    (hDer : ∀ z ∈ closedBall 0 (2 * ρ),
      ‖fderiv ℝ g z - ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)‖ ≤ (e : ℝ))
    (he : (((1 + 2 * bumpC1nn (Coord du ds)) * e : ℝ≥0) : ℝ) ≤ 1 / 2) :
    ∃ F : CSGraphFoliation du ds,
      (∀ y ∈ closedBall 0 ρ, ∀ p ∈ closedBall 0 ρ, p ∈ F.leaf y ↔ g p = g y) ∧
      ∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ 2 * (((1 + 2 * bumpC1nn (Coord du ds)) * e : ℝ≥0) : ℝ) := by
  let h (p : Coord du ds) : Eu du := g p - p.1 - g 0
  let g' (p : Coord du ds) : Eu du := p.1 + smoothCutoff ρ h p + g 0
  have hh₀ : h 0 = 0 := by simp [h]
  have hh (z : Coord du ds) (hz : z ∈ closedBall 0 (2 * ρ)) : ContDiffAt ℝ 1 h z :=
    ((hg z hz).sub contDiff_fst.contDiffAt).sub contDiffAt_const
  have hhDer (z : Coord du ds) (hz : z ∈ closedBall 0 (2 * ρ)) : ‖fderiv ℝ h z‖ ≤ (e : ℝ) := by
    have hG := ((hg z hz).differentiableAt one_ne_zero).hasFDerivAt
    have hF := ((ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).hasFDerivAt (x := z))
    change ‖fderiv ℝ (fun p => (g - (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) :
      Coord du ds → Eu du)) p - g 0) z‖ ≤ (e : ℝ)
    rw [((hG.sub hF).sub_const (g 0)).fderiv]
    exact hDer z hz
  have hg'Smooth : ContDiff ℝ 1 g' :=
    (contDiff_fst.add (contDiff_smoothCutoff hρ hh)).add contDiff_const
  have hLip : LipschitzWith ((1 + 2 * bumpC1nn (Coord du ds)) * e) (fun p => g' p - p.1) := by
    have hEq : (fun p => g' p - p.1) = fun p => smoothCutoff ρ h p + g 0 := by
      funext p
      dsimp [g']
      abel
    rw [hEq]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact (lipschitzWith_smoothCutoff hρ hh hh₀ hhDer).dist_le_mul x y
  obtain ⟨F, hF, hSlope⟩ := exists_csGraphFoliation_of_near_projection g' hg'Smooth hLip he
  refine ⟨F, ?_, hSlope⟩
  have hEqual (p : Coord du ds) (hp : p ∈ closedBall 0 ρ) : g' p = g p := by
    simp only [g', smoothCutoff_eq hρ (mem_closedBall_zero_iff.mp hp), h]
    abel
  intro y hy p hp
  rw [hF y, mem_ofPred_eq, hEqual p hp, hEqual y hy]

open Metric MeasureTheory Filter Topology PesinCore in
/-- At two nearby regular references a uniformly small terminal graph
foliation extends the fibers of the second chart's horizontal coordinate. -/
theorem terminal_foliation_of_uniform_chart_transitions
    {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M} {μ : Measure M}
    {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)
    (hTrans : UniformSmoothChartTransitions C) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    ∃ ρ > 0, ∀ p ∈ C.pesinSet τ, ∀ q ∈ C.pesinSet τ, dist p q < ρ →
      ∃ F : CSGraphFoliation du ds,
        (∀ y ∈ closedBall 0 ρ, ∀ z ∈ closedBall 0 ρ, z ∈ F.leaf y ↔
          ((C.chart q).symm (C.chart p z)).1 = ((C.chart q).symm (C.chart p y)).1) ∧
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ 1 / 2) ∧
        ∀ y b, ‖fderiv ℝ (F.Φ y) b‖ < κ := by
  obtain ⟨τ₁, hτ₁, hChange⟩ := C.changeCoord
  let t := min τ (τ₁ / 2)
  have ht : 0 < t := lt_min hτ (by positivity)
  have ht₁ : t < τ₁ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨D, hD⟩ := hChange t ⟨ht, ht₁⟩
  obtain ⟨ρ₀, hρ₀, hSmooth⟩ := hTrans t ht
  let K : ℝ≥0 := 1 + 2 * bumpC1nn (Coord du ds)
  have hK : 0 < (K : ℝ) := by
    rw [show K = _ from rfl, NNReal.coe_add, NNReal.coe_one]
    exact add_pos_of_pos_of_nonneg zero_lt_one (NNReal.coe_nonneg _)
  let e : ℝ≥0 := (min κ 1 / (4 * K)).toNNReal
  have heZero : 0 < min κ 1 / (4 * (K : ℝ)) := by positivity
  have he : (e : ℝ) = min κ 1 / (4 * (K : ℝ)) :=
    Real.coe_toNNReal _ heZero.le
  have hKe : ((K * e : ℝ≥0) : ℝ) = min κ 1 / 4 := by
    rw [NNReal.coe_mul, he]
    field_simp
  let f (s : ℝ) := max 0 D * (s ^ C.α₂ + 2 * s)
  have hfc : Continuous f :=
    continuous_const.mul ((Real.continuous_rpow_const C.α₂_pos.le).add
      (continuous_const.mul continuous_id))
  have hf0 : f 0 < e := by
    simpa only [f, Real.zero_rpow C.α₂_pos.ne', mul_zero, add_zero] using
      (show 0 < (e : ℝ) by rwa [he])
  obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp (hfc.continuousAt.eventually_lt continuousAt_const hf0)
  let ρ := min (a / 2) (min ρ₀ t / 3)
  have hρ : 0 < ρ := by positivity
  have hρ₁ : 2 * ρ < min ρ₀ t := by
    have ha := min_le_right (a / 2) (min ρ₀ t / 3)
    linarith [lt_min hρ₀ ht]
  have hρ₀' := hρ₁.trans_le (min_le_left _ _)
  have hρt := hρ₁.trans_le (min_le_right _ _)
  have hρa : ρ < a := (min_le_left _ _).trans_lt (by linarith)
  have hfρ : f ρ < e := hA (by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ])
  refine ⟨ρ, hρ, ?_⟩
  intro p hp q hq hpq
  have hPt : p ∈ C.pesinSet t := C.pesinSet_antitone (min_le_left _ _) hp
  have hQt : q ∈ C.pesinSet t := C.pesinSet_antitone (min_le_left _ _) hq
  have hS := (hSmooth p hPt q hQt (hpq.trans (by linarith))).2
  let G : Coord du ds → Coord du ds := (C.chart q).symm ∘ C.chart p
  let P := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  have hGS (z : Coord du ds) (hz : z ∈ closedBall 0 (2 * ρ)) : ContDiffAt ℝ 1 G z :=
    hS.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans_lt hρ₀')))
  have hPS (z : Coord du ds) (hz : z ∈ closedBall 0 (2 * ρ)) :
      ContDiffAt ℝ 1 (P ∘ G) z := P.contDiff.contDiffAt.comp z (hGS z hz)
  have hDer (z : Coord du ds) (hz : z ∈ closedBall 0 (2 * ρ)) :
      ‖fderiv ℝ (P ∘ G) z - P‖ ≤ (e : ℝ) := by
    have hF := (P.hasFDerivAt.comp z ((hGS z hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hNorm : ‖z‖ ≤ 2 * ρ := mem_closedBall_zero_iff.mp hz
    have hCG := hD p hp.1 q hq.1 hPt.2 hQt.2 (hpq.trans (by linarith)) z
      (mem_ball_zero_iff.mpr (hNorm.trans_lt hρt))
    rw [hF, show P ∘L fderiv ℝ G z - P = P ∘L
        (fderiv ℝ G z - ContinuousLinearMap.id ℝ (Coord du ds)) by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]]
    calc
      _ ≤ ‖P‖ * ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ (Coord du ds)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ (Coord du ds)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
      _ ≤ D * (dist p q ^ C.α₂ + ‖z‖) := hCG
      _ ≤ f ρ := mul_le_mul (le_max_right _ _) (add_le_add
        (Real.rpow_le_rpow dist_nonneg hpq.le C.α₂_pos.le) hNorm)
        (add_nonneg (Real.rpow_nonneg dist_nonneg _) (norm_nonneg _)) (le_max_left _ _)
      _ ≤ _ := hfρ.le
  have hBudget : ((K * e : ℝ≥0) : ℝ) ≤ 1 / 2 := by
    rw [hKe]
    linarith [min_le_right κ 1]
  obtain ⟨F, hLabels, hSlope⟩ :=
    exists_csGraphFoliation_of_local_near_projection (P ∘ G) hρ hPS hDer hBudget
  refine ⟨F, hLabels, fun y b => (hSlope y b).trans (by
    rw [show (1 + 2 * bumpC1nn (Coord du ds)) = K from rfl, hKe]
    linarith [min_le_right κ 1]), fun y b => (hSlope y b).trans_lt ?_⟩
  rw [show (1 + 2 * bumpC1nn (Coord du ds)) = K from rfl, hKe]
  linarith [min_le_left κ 1]

end RenormalisationCLT.Pesin.Maldonado
