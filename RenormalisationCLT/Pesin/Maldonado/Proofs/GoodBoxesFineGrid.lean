import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesCellTransport
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesChartGrid
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesCoarseGrid

open Set Metric MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {lam δ : ℝ} {du ds : ℕ}
  [Nontrivial (Coord du ds)]

/-- The fine-grid step on a single atom. The output consists of normalized
boxes in genuine charts and carries the mass estimate of the old grid
through the change of center. -/
theorem exists_recentered_fine_grid
    (C : LyapunovCharts T μ lam δ du ds)
    {x : M} {Q : Set M} {τ ξ r l ε b : ℝ}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ) (hl : 0 < l)
    (hSmall : 3 * ξ ≤ τ) (hε : 0 < ε) (hε₁ : ε < 1) (hb : 0 < b)
    (hx : x ∈ C.pesinSet τ) (hQ : IsOpen Q)
    (hSub : Q ⊆ C.chart x '' ball (0 : Coord du ds) (C.rad x / 2)) :
    let u := ξ / Real.sqrt (du + 1)
    let v := r / Real.sqrt (ds + 1)
    let uf := u + 10 * l
    let vf := v + 10 * l
    let t := 30 * l
    let D := t + 2 * Real.sqrt ((max du ds : ℕ) + 1) * uf
    let U := (C.chart x).symm '' Q
    20 * l < v → v ≤ u →
    Real.sqrt (du + 1) * uf ≤ (4 / 3) * ξ →
    Real.sqrt (ds + 1) * vf ≤ (4 / 3) * ξ →
    (∀ y ∈ Q ∩ C.pesinSet τ,
      ∃ (A : Coord du ds ≃L[ℝ] Coord du ds) (a : Coord du ds) (s : ℝ), s ≤ 1 / 2 ∧
        ‖(A : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ s ∧
        2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * uf) ≤ l ∧
        ∀ p ∈ (C.chart x).source, A p + a ∈ (C.chart y).source ∧ C.chart y (A p + a) = C.chart x p) →
    ∃ N : ℕ, ∃ y : Fin N → M, ∃ c : Fin N → Coord du ds,
      let R (i : Fin N) := boxSet (c i) ξ r
      let S (i : Fin N) := C.chart (y i) '' R i
      Pairwise (Function.onFun Disjoint S) ∧
      (∀ i, y i ∈ C.pesinSet τ ∧ ‖c i‖ < 2 * τ⁻¹ ^ 2 * ξ ∧ R i ⊆ ball 0 (C.rad (y i)) ∧
        S i ⊆ Q ∧ (1 - ε) * b ≤ μ.real (S i) ∧
        μ.real (C.chart (y i) '' boundaryLayer (R i) l) ≤ ε / (1 - ε) * μ.real (S i) ∧
        μ.real (S i ∩ (C.pesinSet τ)ᶜ) ≤ ε / (1 - ε) * μ.real (S i)) ∧
      (1 - ε) * (μ.real Q - 2 * μ.real (thickening ((C.rad x)⁻¹ * D) (frontier Q)) -
        (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real Q *
          (du * (t / (uf - t)) + ds * (t / (vf - t)))) -
        (volume.real U / ((2 * uf) ^ du * (2 * vf) ^ ds)) * b -
        μ.real (Q ∩ (C.pesinSet τ)ᶜ) / ε) ≤ ∑ i, μ.real (S i) := by
  dsimp only
  intro hlv hvu hu hv hChange
  let u := ξ / Real.sqrt (du + 1)
  let v := r / Real.sqrt (ds + 1)
  let uf := u + 10 * l
  let vf := v + 10 * l
  let t := 30 * l
  have ht : 0 < t := by dsimp [t]; positivity
  have htvf : t < vf := by dsimp [t, vf]; change 20 * l < v at hlv; linarith
  have hvfu : vf ≤ uf := add_le_add hvu le_rfl
  obtain ⟨N, c, p, hDisj, hCell, hSum⟩ :=
    exists_chart_grid C hx.1 hQ (C.measurableSet_pesinSet τ) hSub ht htvf hvfu hε hε₁ hb
  let R (i : Fin N) := euclideanRectangle (c i) uf vf
  let y (i : Fin N) := C.chart x (p i)
  have hy (i : Fin N) : y i ∈ Q ∩ C.pesinSet τ :=
    ⟨(hCell i).1 (mem_image_of_mem _ (hCell i).2.2.1), (hCell i).2.2.2.1⟩
  choose A a s hA using fun i => hChange (y i) (hy i)
  let c' (i : Fin N) := A i (c i) + a i
  let R' (i : Fin N) := boxSet (c' i) ξ r
  let S (i : Fin N) := C.chart (y i) '' R' i
  have hRad := C.rad_pos x hx.1
  have hSource (i : Fin N) : R i ⊆ (C.chart x).source := by
    have hU := (coarse_chart_atom_coordinates C hx.1 hQ hSub).2.1
    exact ((hCell i).2.1.trans hU).trans
      ((ball_subset_ball (half_le_self hRad.le)).trans (C.ball_subset_source x hx.1))
  have hNew (i : Fin N) :
      ‖c' i‖ < 2 * τ⁻¹ ^ 2 * ξ ∧ R' i ⊆ ball 0 (C.rad (y i)) ∧
      S i ⊆ C.chart x '' R i ∧ (1 - ε) * μ.real (C.chart x '' R i) ≤ μ.real (S i) ∧
      μ.real (C.chart (y i) '' boundaryLayer (R' i) l) ≤ ε / (1 - ε) * μ.real (S i) ∧
      μ.real (S i ∩ (C.pesinSet τ)ᶜ) ≤ ε / (1 - ε) * μ.real (S i) := by
    have hBand := (hCell i).2.2.2.2.2.1
    have hBand' : μ.real (C.chart x '' (R i ∩ thickening t (frontier (R i)))) ≤
        ε * μ.real (C.chart x '' R i) :=
      (measureReal_mono (image_mono inter_subset_right)).trans hBand
    exact normalize_recentered_fine_cell C (A i) (a i) hτ hξ hr hrξ hl (hy i).2 hSmall
      hε.le hε₁ (hA i).1 (hA i).2.1 rfl (hA i).2.2.2
      hlv hvu hu hv (hA i).2.2.1 (hSource i) (hCell i).2.2.1 hBand' (hCell i).2.2.2.2.2.2
  refine ⟨N, y, c', ?_, ?_, ?_⟩
  · intro i j hij
    exact Disjoint.mono (hNew i).2.2.1 (hNew j).2.2.1 (hDisj hij)
  · intro i
    rcases hNew i with ⟨hc', hR', hOuter, hMass, hBand, hBlock⟩
    exact ⟨(hy i).2, hc', hR', hOuter.trans (hCell i).1,
      (mul_le_mul_of_nonneg_left (hCell i).2.2.2.2.1 (sub_pos.mpr hε₁).le).trans hMass,
      hBand, hBlock⟩
  · apply (mul_le_mul_of_nonneg_left hSum (sub_pos.mpr hε₁).le).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hNew i).2.2.2.1

/-- Sum the fine grids over the disjoint coarse atoms. A uniform bound
on their volume-to-mass ratios gives one minimum mass for all final boxes. -/
theorem exists_fine_grid_family (C : LyapunovCharts T μ lam δ du ds)
    {J : ℕ} (x : Fin J → M) (Q : Fin J → Set M) {τ ξ r l ε V : ℝ}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ) (hl : 0 < l)
    (hSmall : 3 * ξ ≤ τ) (hε : 0 < ε) (hε₁ : ε < 1) (hV : 0 < V)
    (hx : ∀ i, x i ∈ C.pesinSet τ) (hQ : ∀ i, IsOpen (Q i))
    (hSub : ∀ i, Q i ⊆ C.chart (x i) '' ball (0 : Coord du ds) (C.rad (x i) / 2))
    (hDisj : Pairwise (Function.onFun Disjoint Q))
    (hVol : ∀ i, volume.real ((C.chart (x i)).symm '' Q i) ≤ V * μ.real (Q i)) :
    let u := ξ / Real.sqrt (du + 1)
    let v := r / Real.sqrt (ds + 1)
    let uf := u + 10 * l
    let vf := v + 10 * l
    let t := 30 * l
    let D := t + 2 * Real.sqrt ((max du ds : ℕ) + 1) * uf
    let b := (ε / V) * ((2 * uf) ^ du * (2 * vf) ^ ds)
    20 * l < v → v ≤ u →
    Real.sqrt (du + 1) * uf ≤ (4 / 3) * ξ →
    Real.sqrt (ds + 1) * vf ≤ (4 / 3) * ξ →
    (1 + (2 : ℝ) ^ (du + ds) / ε) *
      (du * (t / (uf - t)) + ds * (t / (vf - t))) ≤ ε →
    (∀ i, μ.real (thickening (τ⁻¹ * D) (frontier (Q i))) ≤ ε * μ.real (Q i)) →
    (∀ i, ∀ y ∈ Q i ∩ C.pesinSet τ,
      ∃ (A : Coord du ds ≃L[ℝ] Coord du ds) (a : Coord du ds) (s : ℝ), s ≤ 1 / 2 ∧
        ‖(A : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ s ∧
        2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * uf) ≤ l ∧
        ∀ p ∈ (C.chart (x i)).source,
          A p + a ∈ (C.chart y).source ∧ C.chart y (A p + a) = C.chart (x i) p) →
    ∃ N : ℕ, ∃ y : Fin N → M, ∃ c : Fin N → Coord du ds,
      let R (i : Fin N) := boxSet (c i) ξ r
      let S (i : Fin N) := C.chart (y i) '' R i
      Pairwise (Function.onFun Disjoint S) ∧
      (∀ i, y i ∈ C.pesinSet τ ∧ ‖c i‖ < 2 * τ⁻¹ ^ 2 * ξ ∧ R i ⊆ ball 0 (C.rad (y i)) ∧
        (1 - ε) * b ≤ μ.real (S i) ∧
        μ.real (C.chart (y i) '' boundaryLayer (R i) l) ≤ ε / (1 - ε) * μ.real (S i) ∧
        μ.real (S i ∩ (C.pesinSet τ)ᶜ) ≤ ε / (1 - ε) * μ.real (S i)) ∧
      (1 - ε) * ((1 - 4 * ε) * (∑ i, μ.real (Q i)) - μ.real ((C.pesinSet τ)ᶜ) / ε) ≤
        ∑ i, μ.real (S i) := by
  classical
  dsimp only
  intro hlv hvu hu hv hShift hBand hChange
  let u := ξ / Real.sqrt (du + 1)
  let v := r / Real.sqrt (ds + 1)
  let uf := u + 10 * l
  let vf := v + 10 * l
  let t := 30 * l
  let D := t + 2 * Real.sqrt ((max du ds : ℕ) + 1) * uf
  let b := (ε / V) * ((2 * uf) ^ du * (2 * vf) ^ ds)
  have hb : 0 < b := by dsimp [b, uf, vf, u, v]; positivity
  choose N y c hFine using fun i =>
    exists_recentered_fine_grid C hτ hξ hr hrξ hl hSmall hε hε₁ hb (hx i) (hQ i) (hSub i)
      hlv hvu hu hv (hChange i)
  let I := Σ i : Fin J, Fin (N i)
  let R (i : I) := boxSet (c i.1 i.2) ξ r
  let S (i : I) := C.chart (y i.1 i.2) '' R i
  have hPair : Pairwise (Function.onFun Disjoint S) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hNe
    by_cases h : i = i'
    · subst i'
      exact (hFine i).1 (fun he => hNe (congrArg (Sigma.mk i) he))
    · exact Disjoint.mono ((hFine i).2.1 j).2.2.2.1 ((hFine i').2.1 j').2.2.2.1 (hDisj h)
  have hBudget (i : Fin J) :
      (1 - ε) * ((1 - 4 * ε) * μ.real (Q i) - μ.real (Q i ∩ (C.pesinSet τ)ᶜ) / ε) ≤
        ∑ j : Fin (N i), μ.real (S ⟨i, j⟩) := by
    have hm := (hFine i).2.2
    have hCoef : 0 ≤ 1 - ε := (sub_pos.mpr hε₁).le
    have hD : 0 ≤ D := by dsimp [D, t, uf, u]; positivity
    have hBoundary := (measureReal_mono (μ := μ) (thickening_mono
      (mul_le_mul_of_nonneg_right (inv_anti₀ hτ (hx i).2) hD) (frontier (Q i)))).trans (hBand i)
    have hShiftMass :
        (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real (Q i) *
          (du * (t / (uf - t)) + ds * (t / (vf - t)))) ≤ ε * μ.real (Q i) := by
      calc
        _ = ((1 + (2 : ℝ) ^ (du + ds) / ε) *
          (du * (t / (uf - t)) + ds * (t / (vf - t)))) * μ.real (Q i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hShift measureReal_nonneg
    have hVolEq :
        (volume.real ((C.chart (x i)).symm '' Q i) / ((2 * uf) ^ du * (2 * vf) ^ ds)) * b =
          (ε / V) * volume.real ((C.chart (x i)).symm '' Q i) := by
      have hw : 0 < (2 * uf) ^ du * (2 * vf) ^ ds := by dsimp [uf, vf, u, v]; positivity
      let w := (2 * uf) ^ du * (2 * vf) ^ ds
      let a := volume.real ((C.chart (x i)).symm '' Q i)
      change a / w * (ε / V * w) = ε / V * a
      calc
        _ = ε / V * (a / w * w) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hw.ne']
    have hVolMass : (ε / V) * volume.real ((C.chart (x i)).symm '' Q i) ≤ ε * μ.real (Q i) := by
      calc
        _ ≤ (ε / V) * (V * μ.real (Q i)) := mul_le_mul_of_nonneg_left (hVol i) (by positivity)
        _ = _ := by field_simp
    rw [hVolEq] at hm
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hBoundary, hShiftMass, hVolMass]) hCoef) hm
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun j => y (e j).1 (e j).2, fun j => c (e j).1 (e j).2,
    fun _ _ h => hPair (e.injective.ne h), ?_, ?_⟩
  · intro j
    rcases (hFine (e j).1).2.1 (e j).2 with ⟨hj, hc, hRj, _, hm, hB, hP⟩
    exact ⟨hj, hc, hRj, hm, hB, hP⟩
  · change _ ≤ ∑ i, μ.real (S (e i))
    rw [e.sum_comp (fun j => μ.real (S j)), Fintype.sum_sigma]
    have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hBudget i
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div] at hSum
    have hBad := div_le_div_of_nonneg_right
      (sum_measureReal_inter_le μ Q _ (fun i => (hQ i).measurableSet)
        (C.measurableSet_pesinSet τ).compl hDisj) hε.le
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hBad _) (sub_pos.mpr hε₁).le).trans hSum

end RenormalisationCLT.Pesin.Maldonado
