import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIndexedExhaustion
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityForwardExhaustion
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityTargetPlaques

/-! The dynamic reference formula on an arbitrary disintegration of relatively open plaques. -/

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory ProbabilityTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsFiniteMeasure μ]
  {du ds : ℕ} {lam δ γ κ τ β : ℝ}

set_option maxHeartbeats 1000000 in
/-- Apply the dynamic reference formula to any Borel-indexed disintegration
by relatively open pieces of local unstable plaques on a fixed Pesin block. -/
theorem ae_plaque_density_of_dynamicReference
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (P : MeasurablePartition M) (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ)
    (hRate : lam / 2 ≤ γ - 2 * δ) (hκ : γ - δ < κ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hPair : ∀ x ∈ C.reg, ∀ y ∈ C.localUnstable x (C.rad x),
      ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    (hPar : ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds, ContDiff ℝ 1 η ∧ LipschitzWith 1 η ∧
      ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    {φ : M → ℝ} (hφ : Measurable φ) {Z : Set M}
    (hZ : μ Zᶜ = 0) (hSat : ∀ x ∈ Z, globalUnstable T.toHomeomorph x ⊆ Z)
    {K ζ : ℝ} (hK : 0 ≤ K) (hζ : 0 < ζ) (hβ : 0 < β)
    (hHol : ∀ z ∈ C.pesinSet τ, ∀ x ∈ C.localUnstable z (C.rad z) ∩ Z,
      ∀ y ∈ C.localUnstable z (C.rad z) ∩ Z, ∀ n : ℕ,
        |backwardLogJacTerm T.toHomeomorph.symm φ x y n| ≤ K * Real.exp (-ζ * n) * dist x y ^ β)
    (hLocal : let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ∀ᵐ x ∂μ, ∃ r > 0, C.localUnstable x r ⊆ J.atom x)
    (hExhaust : let e := T.toHomeomorph.toMeasurableEquiv
      let J := P.backwardJoin e
      ∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T.toHomeomorph x,
        y ∈ ⋃ n, (J.pullback (e.symm.measurable.iterate n)).atom x)
    (hFormula : let e := T.toHomeomorph.toMeasurableEquiv
      let J := P.backwardJoin e
      ∀ n, let R := J.pullback (e.symm.measurable.iterate n)
        ∀ᵐ x ∂μ,
          let m := ((μH[(du : ℝ)] : Measure M).restrict (R.atom x)).withDensity (backwardJacWeight e.symm φ x)
          m univ ≠ 0 ∧ m univ ≠ ⊤ ∧ R.condMeasure μ x = normalizeReference m)
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    (W : A → Set M) (center : A → M) (idx : M → A) (hIdx : Measurable idx)
    {X : Set M} (hX : MeasurableSet X) (ν : Measure A)
    (η : Kernel A M) [IsMarkovKernel η]
    (hc : ∀ a, center a ∈ C.pesinSet τ)
    (hSub : ∀ a, W a ⊆ C.localUnstable (center a) (C.rad (center a)))
    (hOpen : ∀ a, ∀ x ∈ W a, ∃ r > 0,
      C.localUnstable (center a) (C.rad (center a)) ∩ ball x r ⊆ W a)
    (hOwn : ∀ a, ∀ x ∈ W a, idx x = a) (hWX : ∀ a, W a ⊆ X)
    (hCover : ∀ x ∈ X, x ∈ W (idx x))
    (hSupp : ∀ a, ∀ᵐ x ∂η a, x ∈ W a)
    (hDis : ∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ a, η a S ∂ν) :
    ∀ᵐ a ∂ν, W a ⊆ Z ∧ MeasurableSet (W a) ∧
      ∃ ρ : M → ℝ≥0∞, η a = ((μH[(du : ℝ)] : Measure M).restrict (W a)).withDensity ρ ∧
        ∀ y ∈ W a, ∀ z ∈ W a, ρ y = backwardJacWeight T.toHomeomorph.symm φ z y * ρ z := by
  let e := T.toHomeomorph.toMeasurableEquiv
  let J := P.backwardJoin e
  let R (n : ℕ) := J.pullback (e.symm.measurable.iterate n)
  let vol := (μH[(du : ℝ)] : Measure M)
  have hκpos : 0 < κ := by linarith
  have hLeaf (a : A) (x : M) (hx : x ∈ W a) : W a ⊆ globalUnstable T.toHomeomorph x := by
    intro y hy
    refine ⟨κ / 2, half_pos hκpos, ?_⟩
    filter_upwards [PesinUnstable.eventually_mul_exp_le (C := (C.rad (center a))⁻¹ ^ 2 * dist x y)
      hκpos] with n hn
    exact (hPair _ (hc a).1 _ (hSub a hx) _ (hSub a hy) n).trans (by
      simpa only [neg_mul, mul_right_comm] using hn)
  have hBind : μ.restrict X = η ∘ₘ ν := by
    ext S hS
    rw [Measure.restrict_apply hS, Measure.bind_apply hS η.aemeasurable]
    exact hDis S hS
  have hνZ : ∀ᵐ a ∂ν, W a ⊆ Z :=
    ae_plaque_subset_of_saturated_conull ν η hBind W hSupp Z
      ((Measure.restrict_le_self : μ.restrict X ≤ μ).absolutelyContinuous hZ)
      (fun a x hx h => (hLeaf a x hx).trans (hSat x h))
  have hμX : μ.restrict X ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hμW : ∀ᵐ x ∂μ.restrict X, x ∈ W (idx x) := (ae_restrict_mem hX).mono hCover
  have hμZ : ∀ᵐ x ∂μ.restrict X, W (idx x) ⊆ Z := by
    filter_upwards [hμW, hμX.ae_le (ae_iff.mpr hZ)] with x hx hxZ
    exact (hLeaf _ _ hx).trans (hSat _ hxZ)
  have hWparam (a : A) : ∃ f : Eu du → M, ∃ U : Set (Eu du), IsOpen U ∧
      ContMDiffOn 𝓘(ℝ, Eu du) I 1 f U ∧ InjOn f U ∧
      (∀ u ∈ U, Injective (plaqueTangentMap I f u)) ∧ f '' U = W a ∧ MeasurableSet (W a) := by
    obtain ⟨g, hg, _, hG⟩ := hPar _ (hc a).1
    obtain ⟨U, _, hOp, hSmooth, hInj, hImm, hEq, hMeas⟩ :=
      exists_open_param_of_localUnstable_cut C hAffine (hc a).1 hg hG
        (hNorm _ (hc a).1) (hSub a) (hOpen a)
    exact ⟨_, U, hOp, hSmooth, hInj, hImm, hEq, hMeas⟩
  have hWmeas (a : A) : MeasurableSet (W a) := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := hWparam a
    exact h
  have hCut₀ : ∀ᵐ x ∂μ.restrict X, 0 < vol (W (idx x) ∩ J.atom x) := by
    have hReg : ∀ᵐ x ∂μ, x ∈ C.reg := ae_iff.mpr C.measure_reg_compl
    filter_upwards [hμW, hμX.ae_le hLocal, hμX.ae_le hReg] with x hx hDisk hxr
    obtain ⟨r, hr, hrSub⟩ := hDisk
    obtain ⟨f, U, hU, hf, hInj, hImm, hEq, _⟩ := hWparam (idx x)
    have hPos := hausdorffMeasure_inter_localUnstable_pos_of_open_param (I := I)
      C hδ hGap hRate hκ hBack (hPair _ (hc (idx x)).1) hU hf hInj hImm
      (hEq.symm ▸ hSub (idx x)) (hEq.symm ▸ hx) hxr hr
    rw [hEq] at hPos
    exact hPos.trans_le (measure_mono (inter_subset_inter_right _ hrSub))
  have hMono (x : M) : Monotone (fun n => (R n).atom x) :=
    P.monotone_atom_backwardJoin_pullback_symm e x
  have hCut (n : ℕ) : ∀ᵐ x ∂μ.restrict X, vol (W (idx x) ∩ (R n).atom x) ≠ 0 :=
    hCut₀.mono fun x hx => (hx.trans_le (measure_mono
      (inter_subset_inter_right _ (hMono x (Nat.zero_le n))))).ne'
  have hExhaust' : ∀ᵐ x ∂μ.restrict X, Monotone (fun n => (R n).atom x) ∧
      W (idx x) ⊆ ⋃ n, (R n).atom x := by
    filter_upwards [hμX.ae_le hExhaust, hμW] with x hx hW
    exact ⟨hMono x, (hLeaf _ _ hW).trans hx⟩
  have hSummable (a : A) (ha : W a ⊆ Z) (x y : M) (hx : x ∈ W a) (hy : y ∈ W a) :=
    backwardJacWeight_comparison (g := ⇑e.symm) (φ := φ) (x := x) (y := y)
      (K := K) (D := dist x y ^ β) hζ
      (fun n => hHol (center a) (hc a) x ⟨hSub a hx, ha hx⟩ y ⟨hSub a hy, ha hy⟩ n)
  have hM : ∀ᵐ x ∂μ.restrict X,
      let m := (vol.restrict (W (idx x))).withDensity (backwardJacWeight e.symm φ x)
      m univ ≠ 0 ∧ m univ ≠ ⊤ := by
    filter_upwards [hCut₀, hμW, hμZ] with x hx hWx hZx
    let a := idx x
    have hPos : (vol.restrict (W a)) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]
      exact (hx.trans_le (measure_mono inter_subset_left)).ne'
    obtain ⟨g, _, hLip, hG⟩ := hPar _ (hc a).1
    have hFin : (vol.restrict (W a)) univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact ((measure_mono (hSub a)).trans_lt (hausdorffMeasure_localUnstable_lt_top C
        (hc a).1 hLip hG (hNorm _ (hc a).1))).ne
    let b := ENNReal.ofReal (Real.exp (K * (diam (univ : Set M)) ^ β / (1 - Real.exp (-ζ))))
    have hB : ∀ᵐ y ∂(vol.restrict (W a)), backwardJacWeight e.symm φ x y ≤ b := by
      filter_upwards [ae_restrict_mem (hWmeas a)] with y hy
      refine (hSummable a hZx x y hWx hy).2.2.trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hζ.le)))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
        (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) hβ.le) hK
    exact withDensity_backwardJacWeight_mass e.symm.measurable hφ x (vol.restrict (W a))
      hPos hFin ENNReal.ofReal_ne_top hB
  have hSums : ∀ᵐ a ∂ν, ∀ y ∈ W a, ∀ z ∈ W a, Summable (backwardLogJacTerm e.symm φ y z) :=
    hνZ.mono fun a ha y hy z hz => (hSummable a ha y z hy hz).1
  have hIdent := ae_indexed_plaque_density_of_atomExhaustion R μ vol hX ν η W idx hIdx
    hWmeas hWX hOwn hSupp hDis e.symm.measurable hφ hFormula hCut hExhaust' hM hSums
  exact (hνZ.and hIdent).mono fun a ha => ⟨ha.1, hWmeas a, ha.2⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
