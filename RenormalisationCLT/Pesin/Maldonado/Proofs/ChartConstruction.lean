import RenormalisationCLT.Pesin.Maldonado.Proofs.LocalCharts

/-! Completing the Lyapunov charts from coherent adapted frames on regular blocks. -/

open Bundle Set Metric MeasureTheory
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- Shrinking to another positive slowly varying radius preserves the local
Lyapunov chart properties. -/
def LocalLyapunovCharts.shrinkRadius (C : LocalLyapunovCharts T μ lam δ du ds)
    (r : M → ℝ) (hm : Measurable r) (hpos : ∀ x ∈ C.reg, 0 < r x)
    (hle : ∀ x, r x ≤ C.rad x)
    (hupper : ∀ x ∈ C.reg, r (T x) ≤ Real.exp δ * r x)
    (hlower : ∀ x ∈ C.reg, Real.exp (-δ) * r x ≤ r (T x)) :
    LocalLyapunovCharts T μ lam δ du ds :=
  { C with
  rad := r
  measurable_rad := hm
  rad_pos := hpos
  rad_le_one x := (hle x).trans (C.rad_le_one x)
  rad_apply_le := hupper
  le_rad_apply := hlower
  ball_subset_source x hx := (ball_subset_ball (hle x)).trans (C.ball_subset_source x hx)
  dist_chart_le x hx p hp q hq :=
    (C.dist_chart_le x hx p (ball_subset_ball (hle x) hp) q (ball_subset_ball (hle x) hq)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (hpos x hx) (hle x)) dist_nonneg)
  dist_le_chart x hx p hp q hq :=
    (C.dist_le_chart x hx p (ball_subset_ball (hle x) hp) q (ball_subset_ball (hle x) hq)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (hpos x hx) (hle x)) dist_nonneg)
  chart_fext x hx p hp := C.chart_fext x hx p (ball_subset_ball (hle x) hp)
  chart_fext_symm x hx p hp := C.chart_fext_symm x hx p (ball_subset_ball (hle x) hp) }

section Manifold

open PesinCharts PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [BorelSpace M] {T' : M ≃ₘ^1⟮I, I⟯ M} [IsProbabilityMeasure μ]
  {d : ℕ} {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  {ε : ℝ} (D : LyapunovLinearData T'.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T') lam ε du ds)

/-- The genuine manifold charts use affine rescalings of ordinary smooth charts. -/
def HasAffineCharts (C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds) : Prop :=
  ∀ x ∈ C'.reg, ∃ (centre : M) (L : Coord du ds ≃L[ℝ] E),
    C'.chart x = affineChart I centre x L

/-- Close regular points of a Pesin block use the same ordinary atlas chart. -/
def HasCoherentAffineCharts (C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds) : Prop :=
  ∃ (centre : C'.reg → M) (frame : C'.reg → Coord du ds ≃L[ℝ] E),
    (∀ x : C'.reg, C'.chart x = affineChart I (centre x) x (frame x)) ∧
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∀ x y : C'.reg,
      τ ≤ C'.rad x → τ ≤ C'.rad y → dist (x : M) y < τ → centre x = centre y

/-- The ordinary chart has a uniformly sized collar at the center. The
adapted frames have bounded norm and a conorm controlled by the Pesin radius. -/
def HasCollaredAffineCharts (C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds) : Prop :=
  ∃ (A : CollaredTangentAtlas I μ) (frame : C'.reg → Coord du ds ≃L[ℝ] E), ∃ b > (0 : ℝ),
    ∃ R > (0 : ℝ), ∀ x : C'.reg,
      C'.chart x = affineChart I (A.centre (A.pick x)) x (frame x) ∧
      ‖(frame x : Coord du ds →L[ℝ] E)‖ ≤ b ∧
      ‖((frame x).symm : E →L[ℝ] Coord du ds)‖ ≤ b * (C'.rad x)⁻¹ ∧
      ball (x : M) R ⊆ closedBall (A.centre (A.pick x)) (A.outer (A.pick x)) ∧
      MapsTo (C'.chart x) (ball 0 (C'.rad x))
        (closedBall (A.centre (A.pick x)) (A.outer (A.pick x)))

set_option maxHeartbeats 500000 in
/-- On every bounded regular block assume close points use the same ordinary
chart and have Hölder-close adapted frames. Tempered shrinking puts each
Pesin set inside the corresponding scale of validity. -/
theorem exists_affineLyapunovCharts_of_holder_frames_with_step_bound {β θ a m : ℝ}
    (hT : IsC1PlusHolder I I β T')
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hε : ε ≤ δ)
    (hslow : ε / (β / 2) ≤ δ) (hslow' : ε * m ≤ δ)
    (hθ : 0 < θ) (hθβ : θ ≤ β / 2) (ha : 0 < a) (hm : 0 < m)
    (G : ℝ≥0) (hG : 1 ≤ G)
    (hStep : ∀ x, ‖(D.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ G)
    (hInv : ∀ x, ‖((D.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ G)
    (hFrames : ∀ L ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ x y : D.reg,
      D.K x ≤ L → D.K y ≤ L → dist (x : M) y < a * L ^ (-m) →
      C.pick x = C.pick y ∧
        ‖(frameInChart D x : Coord du ds →L[ℝ] E) - (frameInChart D y : Coord du ds →L[ℝ] E)‖ ≤
          B * dist (x : M) y ^ θ) :
    ∃ C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds,
      HasAffineCharts C' ∧ HasFullHolderCharts C'.toLocalLyapunovCharts β ∧
        HasCoherentAffineCharts C' ∧ HasCollaredAffineCharts C' ∧ C'.K = (G : ℝ) := by
  classical
  obtain ⟨C₀, hCθ, hCreg, hCchart, hFull, hRadK, hToCollar, hK⟩ :=
    exists_localLyapunovCharts_with_radius_and_step_bounds D hT hβ hβ1 hδ hε hslow hθ hθβ G hG hStep hInv
  obtain ⟨r₂, hrm, hr₂, hTime, hBal⟩ :=
    exists_tempered_radius T'.toHomeomorph.toMeasurableEquiv D.measurable_K D.one_le_K one_pos hm.le ha
      D.K_apply_le D.K_symm_apply_le
  let r (x : M) := min (C₀.rad x) (r₂ x)
  have hr (x : M) (hx : x ∈ C₀.reg) : 0 < r x := lt_min (C₀.rad_pos x hx) (hr₂ x).1
  have hlow (x : M) (hx : x ∈ C₀.reg) : Real.exp (-δ) * r x ≤ r (T' x) := by
    have hTime' := (hTime x).1
    rw [div_one] at hTime'
    have hT₂ : Real.exp (-δ) * r₂ x ≤ r₂ (T' x) :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hslow')) (hr₂ x).1.le).trans hTime'
    change Real.exp (-δ) * min (C₀.rad x) (r₂ x) ≤ min (C₀.rad (T' x)) (r₂ (T' x))
    exact le_min
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans (C₀.le_rad_apply x hx))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans hT₂)
  have hup (x : M) (hx : x ∈ C₀.reg) : r (T' x) ≤ Real.exp δ * r x := by
    have hTime' := (hTime x).2
    rw [div_one] at hTime'
    have hT₂ : r₂ (T' x) ≤ Real.exp δ * r₂ x :=
      hTime'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hslow') (hr₂ x).1.le)
    change min (C₀.rad (T' x)) (r₂ (T' x)) ≤ Real.exp δ * min (C₀.rad x) (r₂ x)
    rcases le_total (C₀.rad x) (r₂ x) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (C₀.rad_apply_le x hx)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hT₂
  let C₁ := C₀.shrinkRadius r (C₀.measurable_rad.min hrm) hr (fun _ => min_le_left _ _) hup hlow
  have hBlock {τ : ℝ} (hτ : τ ∈ Ioo 0 a) (p q : D.reg)
      (hpR : τ ≤ r p) (hqR : τ ≤ r q) (hpq : dist (p : M) q < τ) :
      D.K p ≤ (a / τ) ^ (1 / m) ∧ D.K q ≤ (a / τ) ^ (1 / m) ∧
        dist (p : M) q < a * ((a / τ) ^ (1 / m)) ^ (-m) := by
    let L := (a / τ) ^ (1 / m)
    have hratio : 1 ≤ a / τ := (one_le_div hτ.1).mpr hτ.2.le
    have hL : 1 ≤ L := Real.one_le_rpow hratio (by positivity)
    have hLP : L ^ m = a / τ := by
      dsimp [L]
      rw [← Real.rpow_mul (zero_le_one.trans hratio), one_div, inv_mul_cancel₀ hm.ne', Real.rpow_one]
    have hτL : a * L ^ (-m) = τ := by
      rw [Real.rpow_neg (zero_le_one.trans hL), hLP, ← div_eq_mul_inv]
      field_simp
    have hK (x : M) (hx : τ ≤ r x) : D.K x ≤ L := by
      have hle : τ ≤ r₂ x := hx.trans (min_le_right _ _)
      have hBal' : D.K x ^ m * r₂ x = a := by simpa only [Real.rpow_one] using hBal x
      have hPow : D.K x ^ m ≤ L ^ m := by
        rw [hLP, le_div_iff₀ hτ.1]
        exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (zero_le_one.trans (D.one_le_K x)) _)).trans_eq hBal'
      exact (Real.rpow_le_rpow_iff (zero_le_one.trans (D.one_le_K x)) (zero_le_one.trans hL) hm).mp hPow
    refine ⟨hK p hpR, hK q hqR, ?_⟩
    change dist (p : M) q < a * L ^ (-m)
    rwa [hτL]
  have hChange : ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∃ B : ℝ,
      ∀ p ∈ C₁.reg, ∀ q ∈ C₁.reg, τ ≤ C₁.rad p → τ ≤ C₁.rad q → dist p q < τ →
      ∀ z ∈ ball (0 : Coord du ds) τ,
      ‖fderiv ℝ ((C₁.chart q).symm ∘ C₁.chart p) z - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤
        B * (dist p q ^ C₁.α₂ + ‖z‖) := by
    refine ⟨a, ha, ?_⟩
    intro τ hτ
    let L := (a / τ) ^ (1 / m)
    have hratio : 1 ≤ a / τ := (one_le_div hτ.1).mpr hτ.2.le
    have hL : 1 ≤ L := Real.one_le_rpow hratio (by positivity)
    obtain ⟨B, hB, hBnd⟩ := hFrames L hL
    let U := ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖
    refine ⟨(L * U) * B, ?_⟩
    intro p hp q hq hpR hqR hpq v hv
    let p' : D.reg := ⟨p, hCreg ▸ hp⟩
    let q' : D.reg := ⟨q, hCreg ▸ hq⟩
    obtain ⟨hpK, hqK, hClose⟩ := hBlock hτ p' q' hpR hqR hpq
    obtain ⟨hLabel, hFrame⟩ := hBnd p' q' hpK hqK hClose
    have hv' : v ∈ (adaptedChart D p').source := by
      rw [← hCchart p']
      exact C₀.ball_subset_source _ hp
        (ball_subset_ball (hpR.trans (min_le_left _ _)) hv)
    have hV : v ∈ (affineChart I (C.centre (C.pick p)) p (frameInChart D p')).source := hv'
    have hTrans := norm_fderiv_affineChart_transition_sub_id_le I
      (y := q) (Ly := frameInChart D q') hV
    have hP : C₁.chart p = affineChart I (C.centre (C.pick p)) p (frameInChart D p') := hCchart p'
    have hQ : C₁.chart q = affineChart I (C.centre (C.pick p)) q (frameInChart D q') := by
      rw [show C₁.chart q = adaptedChart D q' from hCchart q']
      change affineChart I (C.centre (C.pick q)) q (frameInChart D q') = _
      rw [show C.pick q = C.pick p from hLabel.symm]
    rw [hP, hQ, show C₁.α₂ = θ from hCθ]
    apply hTrans.trans
    have hN : ‖((frameInChart D q').symm : E →L[ℝ] Coord du ds)‖ ≤ L * U :=
      (norm_frameInChart_bounds D q').2.trans (mul_le_mul_of_nonneg_right hqK (norm_nonneg _))
    calc
      _ ≤ (L * U) * (B * dist p q ^ θ) :=
        mul_le_mul hN hFrame (norm_nonneg _) (by have := zero_le_one.trans hL; positivity)
      _ = ((L * U) * B) * dist p q ^ θ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (by have := zero_le_one.trans hL; positivity)
  refine ⟨{ C₁ with changeCoord := hChange }, ?_, ?_, ?_, ?_, hK⟩
  · intro x hx
    let y : D.reg := ⟨x, hCreg ▸ hx⟩
    exact ⟨C.centre (C.pick x), frameInChart D y, hCchart y⟩
  · obtain ⟨K, hK, hD⟩ := hFull
    refine ⟨K, hK, fun x hx p q => (hD x hx p q).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (hr x hx) (min_le_left _ _)) hK
  · let toReg (x : C₁.reg) : D.reg := ⟨x, hCreg ▸ x.property⟩
    refine ⟨fun x => C.centre (C.pick x), fun x => frameInChart D (toReg x),
      fun x => hCchart (toReg x), a, ha, ?_⟩
    intro τ hτ x y hx hy hxy
    let L := (a / τ) ^ (1 / m)
    have hL : 1 ≤ L := Real.one_le_rpow ((one_le_div hτ.1).mpr hτ.2.le) (by positivity)
    obtain ⟨_, _, hCmp⟩ := hFrames L hL
    obtain ⟨hxK, hyK, hClose⟩ := hBlock hτ (toReg x) (toReg y) hx hy hxy
    exact congrArg C.centre (hCmp (toReg x) (toReg y) hxK hyK hClose).1
  · let toReg (x : C₁.reg) : D.reg := ⟨x, hCreg ▸ x.property⟩
    let b := 1 + max (2 * ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖)
      ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖
    have hb : 0 < b := by dsimp [b]; positivity
    let y : M := Classical.choice (nonempty_of_isProbabilityMeasure μ)
    let : Nonempty (Fin C.N) := ⟨C.pick y⟩
    let gap (i : Fin C.N) := C.outer i - C.inner i
    let R := Finset.univ.inf' Finset.univ_nonempty gap
    have hR : 0 < R := by
      dsimp [R]
      rw [Finset.lt_inf'_iff]
      exact fun i _ => sub_pos.mpr (C.inner_lt_outer i)
    refine ⟨C, fun x => frameInChart D (toReg x), b, hb, R, hR, fun x => ⟨hCchart (toReg x), ?_, ?_, ?_, ?_⟩⟩
    · exact (norm_frameInChart_bounds D (toReg x)).1.trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))
    · have hK : D.K (toReg x) ≤ (r x)⁻¹ :=
        (hRadK (toReg x)).trans (inv_anti₀ (hr x x.property) (min_le_left _ _))
      refine (norm_frameInChart_bounds D (toReg x)).2.trans ?_
      rw [mul_comm (D.K (toReg x))]
      exact mul_le_mul ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
        hK (zero_le_one.trans (D.one_le_K _)) hb.le
    · intro z hz
      have hRi : R ≤ gap (C.pick x) := Finset.inf'_le _ (Finset.mem_univ _)
      have hx := mem_ball.mp (C.pick_mem (x : M))
      have hz' := mem_ball.mp hz
      exact mem_closedBall.mpr (by
        have hTri := dist_triangle z (x : M) (C.centre (C.pick x))
        dsimp [gap] at hRi
        linarith)
    · intro p hp
      exact hToCollar (toReg x) (ball_subset_ball (min_le_left _ _) hp)

/-- Lyapunov charts with coherent affine transitions and ordinary collars. -/
theorem exists_affineLyapunovCharts_of_holder_frames_with_collars {β θ a m : ℝ}
    (hT : IsC1PlusHolder I I β T')
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hε : ε ≤ δ)
    (hslow : ε / (β / 2) ≤ δ) (hslow' : ε * m ≤ δ)
    (hθ : 0 < θ) (hθβ : θ ≤ β / 2) (ha : 0 < a) (hm : 0 < m)
    (G : ℝ≥0) (hG : 1 ≤ G)
    (hStep : ∀ x, ‖(D.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ G)
    (hInv : ∀ x, ‖((D.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ G)
    (hFrames : ∀ L ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ x y : D.reg,
      D.K x ≤ L → D.K y ≤ L → dist (x : M) y < a * L ^ (-m) →
      C.pick x = C.pick y ∧
        ‖(frameInChart D x : Coord du ds →L[ℝ] E) - (frameInChart D y : Coord du ds →L[ℝ] E)‖ ≤
          B * dist (x : M) y ^ θ) :
    ∃ C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds,
      HasAffineCharts C' ∧ HasFullHolderCharts C'.toLocalLyapunovCharts β ∧
        HasCoherentAffineCharts C' ∧ HasCollaredAffineCharts C' := by
  obtain ⟨C', ha', hf, hc, hcollar, _⟩ :=
    exists_affineLyapunovCharts_of_holder_frames_with_step_bound D
      hT hβ hβ1 hδ hε hslow hslow' hθ hθβ ha hm G hG hStep hInv hFrames
  exact ⟨C', ha', hf, hc, hcollar⟩

/-- Lyapunov charts with coherent affine transitions on each regular block. -/
theorem exists_affineLyapunovCharts_of_holder_frames {β θ a m : ℝ} (hT : IsC1PlusHolder I I β T')
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hε : ε ≤ δ)
    (hslow : ε / (β / 2) ≤ δ) (hslow' : ε * m ≤ δ)
    (hθ : 0 < θ) (hθβ : θ ≤ β / 2) (ha : 0 < a) (hm : 0 < m)
    (G : ℝ≥0) (hG : 1 ≤ G)
    (hStep : ∀ x, ‖(D.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ G)
    (hInv : ∀ x, ‖((D.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ G)
    (hFrames : ∀ L ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ x y : D.reg,
      D.K x ≤ L → D.K y ≤ L → dist (x : M) y < a * L ^ (-m) →
      C.pick x = C.pick y ∧
        ‖(frameInChart D x : Coord du ds →L[ℝ] E) - (frameInChart D y : Coord du ds →L[ℝ] E)‖ ≤
          B * dist (x : M) y ^ θ) :
    ∃ C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds,
      HasAffineCharts C' ∧ HasFullHolderCharts C'.toLocalLyapunovCharts β ∧
        HasCoherentAffineCharts C' := by
  obtain ⟨C', ha', hf, hc, _⟩ := exists_affineLyapunovCharts_of_holder_frames_with_collars D
    hT hβ hβ1 hδ hε hslow hslow' hθ hθβ ha hm G hG hStep hInv hFrames
  exact ⟨C', ha', hf, hc⟩

end Manifold

end RenormalisationCLT.Pesin.Maldonado
