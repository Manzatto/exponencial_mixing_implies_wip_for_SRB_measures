import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesChartGrid

open Set Metric MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

/-- The total exceptional mass of disjoint measurable atoms is bounded by
the mass of the exceptional set. Both grids use the same bound. -/
theorem sum_measureReal_inter_le {M ι : Type*} [MeasurableSpace M] [Fintype ι]
    (μ : Measure M) [IsFiniteMeasure μ] (Q : ι → Set M) (H : Set M)
    (hQ : ∀ i, MeasurableSet (Q i)) (hH : MeasurableSet H)
    (hDisj : Pairwise (Function.onFun Disjoint Q)) :
    (∑ i, μ.real (Q i ∩ H)) ≤ μ.real H := by
  have hPair : Pairwise (Function.onFun Disjoint fun i => Q i ∩ H) :=
    fun _ _ hij => Disjoint.mono inter_subset_left inter_subset_left (hDisj hij)
  rw [← measureReal_iUnion_fintype hPair (fun i => (hQ i).inter hH)]
  exact measureReal_mono (iUnion_subset fun _ => inter_subset_right)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {lam δ : ℝ} {du ds : ℕ}

/-- Apply the first grid on a finite chart partition. Gluing the dependent
families charges the regular-set complement once over the whole manifold. -/
theorem exists_coarse_grid_family (C : LyapunovCharts T μ lam δ du ds)
    {K : ℕ} (w : Fin K → M) (Q : Fin K → Set M) {τ R s ε κ L : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hsR : s < R) (hε : 0 < ε) (hε₁ : ε < 1) (hκ : 0 < κ)
    (hw : ∀ i, w i ∈ C.pesinSet τ) (hQ : ∀ i, IsOpen (Q i))
    (hSub : ∀ i, Q i ⊆ C.chart (w i) '' ball (0 : Coord du ds) (C.rad (w i) / 2))
    (hDisj : Pairwise (Function.onFun Disjoint Q))
    (hShift : (1 + (2 : ℝ) ^ (du + ds) / ε) *
      (du * (s / (R - s)) + ds * (s / (R - s))) ≤ ε)
    (hBoundary :
      (∑ i, μ.real (thickening (τ⁻¹ * (s + 2 * Real.sqrt ((max du ds : ℕ) + 1) * R))
        (frontier (Q i)))) ≤ L) :
    ∃ N : ℕ, ∃ parent : Fin N → Fin K, ∃ c p : Fin N → Coord du ds,
      let Z (j : Fin N) := euclideanRectangle (c j) R R
      let S (j : Fin N) := C.chart (w (parent j)) '' Z j
      Pairwise (Function.onFun Disjoint S) ∧
      (∀ j, S j ⊆ Q (parent j) ∧
        Z j ⊆ ball 0 (C.rad (w (parent j)) / 2) ∧ p j ∈ Z j ∧
        C.chart (w (parent j)) (p j) ∈ C.pesinSet τ ∧
        κ * (2 * R) ^ (du + ds) ≤ μ.real (S j) ∧
        μ.real (C.chart (w (parent j)) '' thickening s (frontier (Z j))) ≤ ε * μ.real (S j)) ∧
      (1 - ε) * (∑ i, μ.real (Q i)) - 2 * L -
        κ * (∑ i, volume.real ((C.chart (w i)).symm '' Q i)) -
        μ.real ((C.pesinSet τ)ᶜ) / ε ≤ ∑ j, μ.real (S j) := by
  classical
  let d := s + 2 * Real.sqrt ((max du ds : ℕ) + 1) * R
  let b := κ * (2 * R) ^ (du + ds)
  have hR := hs.trans hsR
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  choose N c p hGrid using fun i =>
    exists_chart_grid C (hw i).1 (hQ i) (C.measurableSet_pesinSet τ) (hSub i)
      hs hsR le_rfl hε hε₁ hb
  let J := Σ i : Fin K, Fin (N i)
  let Z (j : J) := euclideanRectangle (c j.1 j.2) R R
  let S (j : J) := C.chart (w j.1) '' Z j
  have hCell (j : J) : S j ⊆ Q j.1 ∧
      Z j ⊆ ball 0 (C.rad (w j.1) / 2) ∧ p j.1 j.2 ∈ Z j ∧
      C.chart (w j.1) (p j.1 j.2) ∈ C.pesinSet τ ∧
      b ≤ μ.real (S j) ∧
      μ.real (C.chart (w j.1) '' thickening s (frontier (Z j))) ≤ ε * μ.real (S j) := by
    obtain ⟨hS, hZ, hp, hpP, hMass, hBand, _⟩ := (hGrid j.1).2.1 j.2
    have hBall := (coarse_chart_atom_coordinates C (hw j.1).1 (hQ j.1) (hSub j.1)).2.1
    exact ⟨hS, hZ.trans hBall, hp, hpP, hMass, hBand⟩
  have hPair : Pairwise (Function.onFun Disjoint S) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hNe
    by_cases h : i = i'
    · subst i'
      exact (hGrid i).1 (fun he => hNe (congrArg (Sigma.mk i) he))
    · exact Disjoint.mono (hCell ⟨i, j⟩).1 (hCell ⟨i', j'⟩).1 (hDisj h)
  have hShiftMass (i : Fin K) :
      (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real (Q i) *
        (du * (s / (R - s)) + ds * (s / (R - s)))) ≤ ε * μ.real (Q i) := by
    calc
      _ = ((1 + (2 : ℝ) ^ (du + ds) / ε) *
        (du * (s / (R - s)) + ds * (s / (R - s)))) * μ.real (Q i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hShift measureReal_nonneg
  have hCellMass (i : Fin K) :
      (1 - ε) * μ.real (Q i) - 2 * μ.real (thickening (τ⁻¹ * d) (frontier (Q i))) -
        κ * volume.real ((C.chart (w i)).symm '' Q i) -
        μ.real (Q i ∩ (C.pesinSet τ)ᶜ) / ε ≤
        ∑ j : Fin (N i), μ.real (S ⟨i, j⟩) := by
    have h0 := (hGrid i).2.2
    have hBand := measureReal_mono (μ := μ) (thickening_mono
      (mul_le_mul_of_nonneg_right (inv_anti₀ hτ (hw i).2) hd) (frontier (Q i)))
    have hEq : (volume.real ((C.chart (w i)).symm '' Q i) / ((2 * R) ^ du * (2 * R) ^ ds)) * b =
        κ * volume.real ((C.chart (w i)).symm '' Q i) := by
      dsimp only [b]
      rw [← pow_add]
      field_simp
    rw [hEq] at h0
    change μ.real (Q i) - 2 * μ.real (thickening ((C.rad (w i))⁻¹ * d) (frontier (Q i))) - _ - _ -
      μ.real (Q i ∩ (C.pesinSet τ)ᶜ) / ε ≤ ∑ j : Fin (N i), μ.real (S ⟨i, j⟩) at h0
    linarith only [h0, hBand, hShiftMass i]
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => (e j).1, fun j => c (e j).1 (e j).2,
    fun j => p (e j).1 (e j).2, fun _ _ h => hPair (e.injective.ne h), fun j => hCell (e j), ?_⟩
  change _ ≤ ∑ j, μ.real (S (e j))
  rw [e.sum_comp (fun j => μ.real (S j)), Fintype.sum_sigma]
  have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCellMass i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hSum
  have hBad := div_le_div_of_nonneg_right
    (sum_measureReal_inter_le μ Q _ (fun i => (hQ i).measurableSet)
      (C.measurableSet_pesinSet τ).compl hDisj) hε.le
  change (1 - ε) * (∑ i, μ.real (Q i)) - 2 * L - _ - _ ≤ _
  change (∑ i, μ.real (thickening (τ⁻¹ * d) (frontier (Q i)))) ≤ L at hBoundary
  linarith only [hSum, hBoundary, hBad]

end RenormalisationCLT.Pesin.Maldonado
