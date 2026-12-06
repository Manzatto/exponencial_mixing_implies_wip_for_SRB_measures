import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesFineGrid
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesMassScale

open Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam δ : ℝ} {du ds : ℕ}

/-- The two grids produce the geometric and mass properties of good boxes
(P1)–(P5). The level and compact subset of the regular block are fixed
before the sequences of scales. -/
theorem exists_eventual_goodBoxes_geometry [Nontrivial (Coord du ds)]
    (C : LyapunovCharts T μ lam δ du ds) {τ ε e A γ : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hεs : ε < 1 / 20) (he : 0 < e) (hA : 0 ≤ A)
    (hγ : 0 < γ) (hγ₂ : γ ≤ C.α₂ / 2)
    (hOpen : ∀ z ∈ C.reg, ball z (C.rad z ^ 2 / 2) ⊆
      C.chart z '' ball (0 : Coord du ds) (C.rad z / 2))
    (hInside : ∀ x ∈ C.reg, ∀ p : Coord du ds, ‖p‖ ≤ 3 / 4 * C.rad x →
      ball (C.chart x p) (C.rad x ^ 2 / 4) ⊆ C.chart x '' ball 0 (C.rad x))
    {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ C.pesinSet τ) (hKmass : 1 - ε ^ 3 < μ.real K)
    (hChange : ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < e →
      ∃ (F : Coord du ds ≃L[ℝ] Coord du ds) (a : Coord du ds),
        ‖(F : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤
          A * dist x y ^ C.α₂ ∧
        ∀ p ∈ (C.chart x).source,
          F p + a ∈ (C.chart y).source ∧ C.chart y (F p + a) = C.chart x p) :
    ∃ D > 0, ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ →
      ∀ᶠ n in atTop, ∃ N : ℕ, ∃ z : Fin N → M, ∃ c : Fin N → Coord du ds,
        let R (i : Fin N) := boxSet (c i) (ξ n) (r n)
        let S (i : Fin N) := C.chart (z i) '' R i
        Pairwise (Function.onFun Disjoint S) ∧
        (∀ i, z i ∈ C.pesinSet τ ∧ ‖c i‖ < 2 * τ⁻¹ ^ 2 * ξ n ∧
          R i ⊆ ball 0 (C.rad (z i)) ∧ IsOpen (S i) ∧
          D * (ξ n) ^ (2 * (du + ds)) ≤ μ.real (S i) ∧
          μ.real (C.chart (z i) '' boundaryLayer (R i) (l n)) ≤ 2 * ε * μ.real (S i) ∧
          μ.real (S i ∩ (C.pesinSet τ)ᶜ) ≤ 2 * ε * μ.real (S i)) ∧
        1 - 12 * ε < ∑ i, μ.real (S i) := by
  classical
  obtain ⟨N₀, w, Q, C₀, hQ, hQdisj, hKQ, hC₀, hCollar⟩ :=
    exists_coarse_chart_atoms C hOpen (R := C.pesinSet τ) (fun _ h => h.1) hK hKreg
  have hQm (i : Fin N₀) := (hQ i).2.1.measurableSet
  have hQmass : 1 - ε ^ 3 < ∑ i, μ.real (Q i) := by
    have hsub : K ⊆ (⋃ i, Q i) ∪ (K \ ⋃ i, Q i) := by
      intro x hx
      by_cases h : x ∈ ⋃ i, Q i
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    have h := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [show μ.real (K \ ⋃ i, Q i) = 0 by simp [measureReal_def, hKQ], add_zero,
      measureReal_iUnion_fintype hQdisj hQm] at h
    exact hKmass.trans_le h
  have hBad : μ.real ((C.pesinSet τ)ᶜ) / ε < ε := by
    have hMass := hKmass.trans_le (measureReal_mono hKreg)
    rw [measureReal_compl (C.measurableSet_pesinSet τ), probReal_univ]
    apply (div_lt_iff₀ hε).mpr
    have hE : ε ^ 3 ≤ ε * ε := by
      rw [pow_succ, sq]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [hMass, hE]
  let d := du + ds
  let a := Real.sqrt (du + 1)
  let a' := Real.sqrt (ds + 1)
  let G := Real.sqrt ((max du ds : ℕ) + 1)
  let C₁ := 30 + (8 / 3) * G / a
  let κ := ε / ((N₀ : ℝ) + 1) / (2 ^ d)
  let V := (τ⁻¹ ^ 2 * (2 * G)) ^ d / κ
  let D := (1 - ε) * (ε / V) * ((2 / a) ^ du * (2 / a') ^ ds)
  have hε₁ : ε < 1 := by linarith
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha' : 0 < a' := Real.sqrt_pos.2 (by positivity)
  have hG : 0 < G := Real.sqrt_pos.2 (by positivity)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro l r ξ hs
  let B (n : ℕ) := Real.sqrt (ξ n)
  let s (n : ℕ) := τ⁻¹ ^ 2 * C₁ * ξ n
  let u (n : ℕ) := ξ n / a
  let v (n : ℕ) := r n / a'
  let uf (n : ℕ) := u n + 10 * l n
  let vf (n : ℕ) := v n + 10 * l n
  let t (n : ℕ) := 30 * l n
  let f (n : ℕ) := t n + 2 * G * uf n
  have hΞ (n : ℕ) := (hs.1 n).2.2
  have hB₀ : Tendsto B atTop (𝓝 0) := by
    simpa only [B, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs.2.1
  have hs₀ : Tendsto s atTop (𝓝 0) := by simpa only [s, mul_zero] using hs.2.1.const_mul (τ⁻¹ ^ 2 * C₁)
  have hCoarseErr : Tendsto (fun n => (N₀ : ℝ) * C₀ * (τ⁻¹ * (s n + 2 * G * B n))) atTop (𝓝 0) := by
    have h := (hs₀.add (hB₀.const_mul (2 * G))).const_mul ((N₀ : ℝ) * C₀ * τ⁻¹)
    simp only [mul_zero, add_zero] at h
    simpa only [mul_assoc] using h
  have hNear₀ : Tendsto (fun n => τ⁻¹ * (2 * G * B n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hB₀.const_mul (2 * G)).const_mul τ⁻¹
  have hf₀ : Tendsto (fun n => (τ⁻¹ * C₁) * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.1.const_mul (τ⁻¹ * C₁)
  obtain ⟨hS, hCoarseRatio⟩ := tendsto_coarse_grid_band_ratio (K := τ⁻¹ ^ 2 * C₁) hΞ hs.2.1
  obtain ⟨hWidths, hFineRatio⟩ := eventually_fine_grid_widths (du := du) (ds := ds) hs
  have hCoarseShift : Tendsto (fun n => (1 + (2 : ℝ) ^ d / ε) *
      (du * (s n / (B n - s n)) + ds * (s n / (B n - s n)))) atTop (𝓝 0) := by
    have h := ((hCoarseRatio.const_mul (du : ℝ)).add (hCoarseRatio.const_mul (ds : ℝ))).const_mul
      (1 + (2 : ℝ) ^ d / ε)
    simpa only [mul_zero, add_zero] using h
  have hFineShift : Tendsto (fun n => (1 + (2 : ℝ) ^ d / ε) *
      (du * (t n / (uf n - t n)) + ds * (t n / (vf n - t n)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hFineRatio.const_mul (1 + (2 : ℝ) ^ d / ε)
  have hSmall₀ : Tendsto (fun n => 3 * ξ n) atTop (𝓝 0) := by simpa only [mul_zero] using hs.2.1.const_mul 3
  have hγle : γ ≤ 1 := by linarith only [hγ₂, C.α₂_le_one]
  filter_upwards [
    hS, hWidths, hCoarseShift.eventually_lt_const hε, hFineShift.eventually_lt_const hε,
    hCoarseErr.eventually_lt_const hε, hNear₀.eventually_lt_const (lt_min he (by positivity : 0 < τ ^ 2 / 2)),
    hf₀.eventually_lt_const (by positivity : 0 < τ ^ 2 / 4),
    hSmall₀.eventually_lt_const hτ, hs.2.1.eventually_lt_const one_pos,
    eventually_sq_le_stable_width hγle hs,
    eventually_affine_fine_cell_error (L := τ⁻¹ * (2 * G)) (W := C₁)
      hγ hγ₂ hA (by positivity) hs] with
    n hnS hnW hnCS hnFS hnErr hnNear hnB hnSm hnξ1 hnSq hnAff
  obtain ⟨hl, hr, hξ⟩ := hs.1 n
  rcases hnW with ⟨htv, hvu, hrξ, huBound, hvBound, hfBound⟩
  have hB : 0 < B n := Real.sqrt_pos.mpr hξ
  have hsPos : 0 < s n := by dsimp [s]; positivity
  have hCoarseBand :
      (∑ i, μ.real (thickening (τ⁻¹ * (s n + 2 * G * B n)) (frontier (Q i)))) ≤ ε := by
    calc
      _ ≤ ∑ _i : Fin N₀, C₀ * (τ⁻¹ * (s n + 2 * G * B n)) := by
        apply Finset.sum_le_sum
        intro i _
        have hwidth : 0 < τ⁻¹ * (s n + 2 * G * B n) := by positivity
        have h := hCollar _ hwidth
        have hSub : frontier (Q i) ⊆ ⋃ j, frontier (Q j) := subset_iUnion (fun j => frontier (Q j)) i
        have ht := (measure_mono (thickening_subset_of_subset _ hSub)).trans h
        simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hC₀ hwidth.le)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        mul_assoc] using hnErr.le
  obtain ⟨N₁, ix, c, p, hDisj, hc, hMass₁⟩ := exists_coarse_grid_family C w Q
    (τ := τ) (R := B n) (s := s n) (ε := ε) (κ := κ) (L := ε)
    hτ hsPos hnS hε hε₁ hκ (fun i => (hQ i).1) (fun i => (hQ i).2.1)
    (fun i => (hQ i).2.2) hQdisj hnCS.le hCoarseBand
  let Z (j : Fin N₁) := euclideanRectangle (c j) (B n) (B n)
  let F (j : Fin N₁) := C.chart (w (ix j)) '' Z j
  let x (j : Fin N₁) := C.chart (w (ix j)) (p j)
  have hx (j : Fin N₁) : x j ∈ C.pesinSet τ := (hc j).2.2.2.1
  have hFopen (j : Fin N₁) : IsOpen (F j) := by
    apply (C.chart (w (ix j))).isOpen_image_of_subset_source (isOpen_euclideanRectangle _ _ _)
    have hw := (hQ (ix j)).1.1
    exact ((hc j).2.1.trans (ball_subset_ball (half_le_self (C.rad_pos _ hw).le))).trans
      (C.ball_subset_source _ hw)
  have hVol₀ (i : Fin N₀) : volume.real ((C.chart (w i)).symm '' Q i) ≤ 2 ^ d := by
    have hU := (coarse_chart_atom_coordinates C (hQ i).1.1 (hQ i).2.1 (hQ i).2.2).2.1
    have hr₁ : C.rad (w i) / 2 ≤ 1 := by linarith [C.rad_le_one (w i)]
    have hSub : (C.chart (w i)).symm '' Q i ⊆ euclideanRectangle (0 : Coord du ds) 1 1 := by
      intro x hx
      have hN := mem_ball_zero_iff.mp (ball_subset_ball hr₁ (hU hx))
      exact ⟨ball_subset_euclideanCube _ _ (mem_ball_zero_iff.mpr ((norm_fst_le x).trans_lt hN)),
        ball_subset_euclideanCube _ _ (mem_ball_zero_iff.mpr ((norm_snd_le x).trans_lt hN))⟩
    have hFin : volume (euclideanRectangle (0 : Coord du ds) 1 1) ≠ ∞ := by
      rw [volume_euclideanRectangle]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    refine (measureReal_mono (μ := volume) hSub hFin).trans_eq ?_
    rw [volume_real_euclideanRectangle _ zero_le_one zero_le_one, mul_one, ← pow_add]
  have hCut : κ * (∑ i, volume.real ((C.chart (w i)).symm '' Q i)) ≤ ε := by
    calc
      _ ≤ κ * ∑ _i : Fin N₀, 2 ^ d :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hVol₀ i) hκ.le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        have hN : (0 : ℝ) < N₀ + 1 := by positivity
        have h := div_le_one_of_le₀ (show (N₀ : ℝ) ≤ N₀ + 1 by linarith) hN.le
        calc
          _ = ε * ((N₀ : ℝ) / (N₀ + 1)) := by dsimp [κ]; field_simp
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h hε.le
  have hCoarseMass : 1 - 6 * ε < ∑ j, μ.real (F j) := by
    have hEq := mul_lt_mul_of_pos_left hQmass (sub_pos.mpr hε₁)
    have hεpow : ε ^ 3 ≤ ε := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁.le
      rw [pow_succ]
      exact mul_le_of_le_one_left hε.le this
    have hLoss : (1 - ε) * (1 - ε ^ 3) ≥ 1 - 2 * ε := by
      nlinarith only [hεpow, mul_nonneg hε.le (show 0 ≤ ε ^ 3 by positivity)]
    exact lt_of_lt_of_le (show 1 - 6 * ε < (1 - ε) * (∑ i, μ.real (Q i)) - 2 * ε -
        κ * (∑ i, volume.real ((C.chart (w i)).symm '' Q i)) -
        μ.real ((C.pesinSet τ)ᶜ) / ε by linarith) hMass₁
  have hFone : (∑ j, μ.real (F j)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hDisj (fun j => (hFopen j).measurableSet), ← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hCoord (j : Fin N₁) :=
    recentered_coarse_atom_bounds C hOpen hτ hB (hQ (ix j)).1 (hx j)
      ((hc j).2.1.trans (ball_subset_ball (half_le_self (C.rad_pos _ (hQ (ix j)).1.1).le)))
      (hc j).2.2.1 rfl (hnNear.trans_le (min_le_right _ _)).le
  have hFineVol (j : Fin N₁) : volume.real ((C.chart (x j)).symm '' F j) ≤ V * μ.real (F j) := by
    refine (hCoord j).2.trans ?_
    have h := mul_le_mul_of_nonneg_left (hc j).2.2.2.2.1 hV.le
    convert h using 1
    dsimp [V, d]
    rw [mul_pow, mul_pow]
    field_simp [hκ.ne']
    ring
  have hFineBand (j : Fin N₁) : μ.real (thickening (τ⁻¹ * f n) (frontier (F j))) ≤ ε * μ.real (F j) := by
    have hh : τ⁻¹ * f n ≤ τ ^ 2 / 4 := by
      refine (mul_le_mul_of_nonneg_left hfBound (inv_nonneg.mpr hτ.le)).trans ?_
      simpa only [mul_assoc] using hnB.le
    have hw : τ⁻¹ * (τ⁻¹ * f n) ≤ s n := by
      calc
        _ ≤ τ⁻¹ * (τ⁻¹ * (C₁ * ξ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfBound (inv_nonneg.mpr hτ.le))
            (inv_nonneg.mpr hτ.le)
        _ = _ := by simp only [s, pow_two]; ring
    have hPre := thickening_coarse_cell_frontier_subset C hτ (hQ (ix j)).1
      (hInside _ (hQ (ix j)).1.1) (hc j).2.1 hh
    exact (measureReal_mono (hPre.trans (image_mono (thickening_mono hw _)))).trans (hc j).2.2.2.2.2
  have hFineChange (j : Fin N₁) (y : M) (hy : y ∈ F j ∩ C.pesinSet τ) :
      ∃ (P : Coord du ds ≃L[ℝ] Coord du ds) (b : Coord du ds) (g : ℝ), g ≤ 1 / 2 ∧
        ‖(P : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ g ∧
        2 * g * (G * uf n) ≤ l n ∧
        ∀ q ∈ (C.chart (x j)).source, P q + b ∈ (C.chart y).source ∧
          C.chart y (P q + b) = C.chart (x j) q := by
    obtain ⟨q, hq, hqy⟩ := hy.1
    have hDom := (hc j).2.1.trans (ball_subset_ball
      (half_le_self (C.rad_pos _ (hQ (ix j)).1.1).le))
    have h₁ := norm_sub_lt_of_mem_euclideanRectangle hB le_rfl (hc j).2.2.1
    have h₂ := norm_sub_lt_of_mem_euclideanRectangle hB le_rfl hq
    rw [← dist_eq_norm] at h₁ h₂
    have hSep : dist (p j) q ≤ 2 * G * B n := by
      linarith only [h₁, h₂, dist_triangle_right (p j) q (c j)]
    have hDist : dist (x j) y ≤ τ⁻¹ * (2 * G * B n) := by
      rw [← hqy]
      exact (C.dist_chart_le _ (hQ (ix j)).1.1 _ (hDom (hc j).2.2.1) _ (hDom hq)).trans
        (mul_le_mul (inv_anti₀ hτ (hQ (ix j)).1.2) hSep dist_nonneg (inv_nonneg.mpr hτ.le))
    obtain ⟨P, b, hP, hT⟩ := hChange _ (hx j) y hy.2
      (hDist.trans_lt (hnNear.trans_le (min_le_left _ _)))
    have hw₀ : 0 ≤ G * uf n := by dsimp [uf, u]; positivity
    have hw : G * uf n ≤ C₁ * ξ n := by
      refine le_trans ?_ hfBound
      change G * uf n ≤ 30 * l n + 2 * G * uf n
      nlinarith only [hw₀, hl]
    have haff := hnAff (dist (x j) y) ⟨dist_nonneg, by simpa only [B, mul_assoc] using hDist⟩
      (G * uf n) ⟨hw₀, hw⟩
    exact ⟨P, b, A * dist (x j) y ^ C.α₂, haff.1, hP, haff.2, hT⟩
  obtain ⟨N, z, c', hPair, hGeom, hFineMass⟩ := exists_fine_grid_family C x F
    hτ hξ hr hrξ hl hnSm.le hε hε₁ hV hx hFopen (fun i => (hCoord i).1) hDisj hFineVol
    htv hvu huBound hvBound hnFS.le hFineBand hFineChange
  refine ⟨N, z, c', hPair, ?_, ?_⟩
  · intro i
    obtain ⟨hz, hc', hRad, hm, hBand, hPesin⟩ := hGeom i
    have hQ' : IsOpen (C.chart (z i) '' boxSet (c' i) (ξ n) (r n)) :=
      (C.chart (z i)).isOpen_image_of_subset_source ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _))
        (hRad.trans (C.ball_subset_source _ hz.1))
    have hErr : ε / (1 - ε) ≤ 2 * ε := by
      apply (div_le_iff₀ (sub_pos.mpr hε₁)).mpr
      nlinarith only [hε, hεs, mul_nonneg hε.le (show 0 ≤ 1 - 2 * ε by linarith)]
    have hVol := volume_chartCube_prod_lower (c' i) hξ hnξ1.le hnSq
    rw [show chartCube (c' i).1 (ξ n) ×ˢ chartCube (c' i).2 (r n) =
      euclideanRectangle (c' i) (u n) (v n) by simp only [chartCube, euclideanRectangle, u, v, a, a', Fintype.card_fin],
      volume_real_euclideanRectangle _ (by dsimp [u]; positivity) (by dsimp [v]; positivity)] at hVol
    have hVlarge :
        (2 * u n) ^ du * (2 * v n) ^ ds ≤ (2 * uf n) ^ du * (2 * vf n) ^ ds := by
      have hu₀ : 0 ≤ 2 * u n := by dsimp [u]; positivity
      have hv₀ : 0 ≤ 2 * v n := by dsimp [v]; positivity
      have hU' : 2 * u n ≤ 2 * uf n := by dsimp [uf]; linarith
      have hV' : 2 * v n ≤ 2 * vf n := by dsimp [vf]; linarith
      exact mul_le_mul (pow_le_pow_left₀ hu₀ hU' _) (pow_le_pow_left₀ hv₀ hV' _)
        (pow_nonneg hv₀ _) (pow_nonneg (hu₀.trans hU') _)
    refine ⟨hz, hc', hRad, hQ', ?_, ?_, ?_⟩
    · exact le_trans (by
        dsimp only [D]
        rw [mul_assoc]
        have h := mul_le_mul_of_nonneg_left (hVol.trans hVlarge) (show 0 ≤ ε / V by positivity)
        have hh := mul_le_mul_of_nonneg_left h (sub_pos.mpr hε₁).le
        simpa only [a, a', mul_assoc] using hh) hm
    · exact hBand.trans (mul_le_mul_of_nonneg_right hErr measureReal_nonneg)
    · exact hPesin.trans (mul_le_mul_of_nonneg_right hErr measureReal_nonneg)
  · let m := ∑ j, μ.real (F j)
    have hm : 0 ≤ m := Finset.sum_nonneg fun j _ => measureReal_nonneg
    have hLower : m - 6 * ε ≤ (1 - ε) * ((1 - 4 * ε) * m - μ.real ((C.pesinSet τ)ᶜ) / ε) := by
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hBad.le ((1 - 4 * ε) * m))
        (sub_pos.mpr hε₁).le
      refine le_trans ?_ h
      nlinarith only [mul_nonneg (show 0 ≤ 1 - m by linarith [hFone]) hε.le,
        mul_nonneg (sq_nonneg ε) hm, sq_nonneg ε]
    exact (show 1 - 12 * ε < m - 6 * ε by linarith only [hCoarseMass]).trans_le
      (hLower.trans hFineMass)

end RenormalisationCLT.Pesin.Maldonado
