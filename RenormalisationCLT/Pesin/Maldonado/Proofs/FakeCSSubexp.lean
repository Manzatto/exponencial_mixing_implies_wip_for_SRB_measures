import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSSelection
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSScales
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSBoxCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphCoordinates

/-! The measure selection and subexponential estimate (F3) of Proposition 4.1. -/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- The subexponential estimate (F3) holds on any selected component with
an initial and terminal Pesin reference point. -/
theorem exists_fakeCS_subexp_of_component_reference (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M)
      (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      GoodBoxesMixing.ChartOpen C → UniformSmoothChartTransitions C →
      ∀ τ > 0, ∀ (D η β₀ γ : ℝ), 0 ≤ γ →
      ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
      ∃ N, ∀ n > N, ∀ B Bb : BoxFamily M du ds,
        IsGoodBoxFamily C τ η D γ (l n) (r n) (ξ n) B →
        IsGoodBoxFamily C τ η D γ (lb n) (rb n) (ξb n) Bb →
        ∀ j (Ij : Finset (Fin Bb.N)) {x w : M},
          x ∈ B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij →
          w ∈ connectedComponentIn (B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij) x →
          w ∈ C.pesinSet τ → (⇑T)^[n] w ∈ C.pesinSet τ →
          ∀ i ∈ Ij, (⇑T)^[n] w ∈ Bb.box C (ξb n) (rb n) i →
          let L := B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij x
          ∀ y ∈ L, ∀ z ∈ L, ∀ k ≤ n,
            dist ((⇑T)^[k] y) ((⇑T)^[k] z) ≤
              τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist y z := by
  obtain ⟨δ₁, hδ₁, hPoint⟩ := chart_fwd_eq_iterate_of_small_endpoints (M := M) lam hlam K₀
  obtain ⟨δ₂, hδ₂, hPair⟩ := chart_realization_and_dist_of_small_endpoints (M := M) lam hlam K₀
  refine ⟨min (min δ₁ δ₂) (lam ^ 2), by positivity, ?_⟩
  intro δ hδ T μ du ds C hK hOpen hTrans τ hτ D η β₀ γ hγ l r ξ lb rb ξb hSc
  have hδp := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδq := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hRate : Real.exp (-lam + Real.sqrt δ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [(Real.sqrt_lt' hlam).2 (hδ.2.trans_le (min_le_right _ _))]
  let κ := δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)))
  have hκ : 0 < κ := div_pos hδ.1 (mul_pos (Real.exp_pos _) (sub_pos.mpr hRate))
  obtain ⟨ρ, hρ, hFol⟩ := terminal_foliation_of_uniform_chart_transitions C hTrans hτ hκ
  let R (n : ℕ) := 2 * τ⁻¹ ^ 2 * ξ n
  let Rb (n : ℕ) := 2 * τ⁻¹ ^ 2 * ξb n
  have hR : SmallO R (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) :=
    (hSc.smallO_source_box_chart hγ).const_mul_real _
  have hRb : SmallO (fun n => (4 * τ⁻¹ ^ 2) * ξb n) (fun n => Real.exp (-(δ * n))) :=
    hSc.2.2.2.2.2.2.const_mul_real _
  obtain ⟨Np, hNp⟩ := hPoint δ ⟨hδ.1, hδp⟩ T μ du ds C hK τ hτ R _ hR hRb
  obtain ⟨Nq, hNq⟩ := hPair δ ⟨hδ.1, hδq⟩ T μ du ds C hK τ hτ R _ hR hRb
  have hR0 : Tendsto R atTop (𝓝 0) := by
    simpa only [R, mul_zero] using tendsto_const_nhds.mul hSc.1.2.1
  have hRb0 : Tendsto Rb atTop (𝓝 0) := by
    simpa only [Rb, mul_zero] using tendsto_const_nhds.mul hSc.2.1.2.1
  have hCenters0 : Tendsto (fun n => τ⁻¹ * (1 + 2 * τ⁻¹ ^ 2) * ξb n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hSc.2.1.2.1
  have hEventually : ∀ᶠ n in atTop, r n ≤ ξ n ∧ rb n ≤ ξb n ∧
      R n < τ ∧ Rb n < min τ ρ ∧ τ⁻¹ * (1 + 2 * τ⁻¹ ^ 2) * ξb n < ρ := by
    filter_upwards [hSc.1.eventually_width_le_radius, hSc.2.1.eventually_width_le_radius,
      hR0.eventually_lt_const hτ, hRb0.eventually_lt_const (lt_min hτ hρ),
      hCenters0.eventually_lt_const hρ] with n hn hb hr hrb hc
    exact ⟨hn, hb, hr, hrb, hc⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  refine ⟨max N (max Np Nq), ?_⟩
  intro n hn B Bb hB hBb j Ij x w hx hw hwτ hwnτ i hi hwni L y hy z hz k hk
  obtain ⟨hr, hrb, hWidth, hEnds, hCenters⟩ := hN n ((le_max_left _ _).trans hn.le)
  have hnp := (le_max_left Np Nq).trans_lt ((le_max_right _ _).trans_lt hn)
  have hnq := (le_max_right Np Nq).trans_lt ((le_max_right _ _).trans_lt hn)
  have hWidthb := hEnds.trans_le (min_le_left _ _)
  have hEndρ := hEnds.trans_le (min_le_right _ _)
  have hξ := (hSc.1.1 n).2.2
  have hξb := (hSc.2.1.1 n).2.2
  have hLarge : Rb n < (4 * τ⁻¹ ^ 2) * ξb n := by
    dsimp [Rb]
    by_contra! hn
    have h := mul_pos (by positivity : 0 < τ⁻¹ ^ 2) hξb
    nlinarith only [h, hn]
  let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
  have hModel (p : Coord du ds) (hp : ‖p.2‖ < R n) (hp' : ‖C.fwd w n p‖ ≤ Rb n) :
      C.chart ((⇑T)^[n] w) (C.fwd w n p) = (⇑T)^[n] (C.chart w p) :=
    hNp n hnp w hwτ p hp (hp'.trans_lt hLarge) n le_rfl
  have hCoords := modelCoordinates_of_pullback_component C hOpen hB hBb hτ hξ hξb hr hrb
    hWidth.le hWidthb j i n Ij hw hwτ hwnτ hwni hModel
  have hInit (v : M) (hv : v ∈ connectedComponentIn U x) :
      v ∈ (C.chart w).target ∧ ‖((C.chart w).symm v).2‖ < R n :=
    ⟨(hCoords v hv).2.1, (hCoords v hv).2.2.1⟩
  have hTerm (v : M) (hv : v ∈ connectedComponentIn U x) :
      (⇑T)^[n] v ∈ (C.chart ((⇑T)^[n] w)).target ∧ ‖C.fwd w n ((C.chart w).symm v)‖ < Rb n :=
    ⟨(hCoords v hv).2.2.2.1, (hCoords v hv).2.2.2.2.1⟩
  have hReal (v : M) (hv : v ∈ connectedComponentIn U x) :
      C.fwd w n ((C.chart w).symm v) = (C.chart ((⇑T)^[n] w)).symm ((⇑T)^[n] v) :=
    (hCoords v hv).2.2.2.2.2
  have hCenter : dist ((⇑T)^[n] w) (Bb.z i) < ρ :=
    (dist_reference_box_center_lt C hBb hτ hrb hwni).trans hCenters
  obtain ⟨F, hF, hFHalf, hFSmall⟩ := hFol _ hwnτ _ (hBb.center_mem i) hCenter
  have hxCC : x ∈ connectedComponentIn U x := mem_connectedComponentIn hx
  have hxi := (hCoords x hxCC).1
  have hVert (v : M) (hv : v ∈
      B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij x) :
      v ∈ connectedComponentIn U x ∧
        ((C.chart (Bb.z i)).symm ((⇑T)^[n] v)).1 =
          ((C.chart (Bb.z i)).symm ((⇑T)^[n] x)).1 := by
    rw [fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb hi hxi] at hv
    exact ⟨hv.1, hv.2.2.2⟩
  obtain ⟨hyCC, hyEq⟩ := hVert y hy
  obtain ⟨hzCC, hzEq⟩ := hVert z hz
  let p := (C.chart w).symm y
  let q := (C.chart w).symm z
  have hqp : q ∈ C.fakeLeaf w n F p := by
    change C.fwd w n q ∈ F.leaf (C.fwd w n p)
    apply (hF _ (mem_closedBall_zero_iff.mpr ((hTerm y hyCC).2.trans hEndρ).le) _
      (mem_closedBall_zero_iff.mpr ((hTerm z hzCC).2.trans hEndρ).le)).mpr
    rw [show C.fwd w n p = _ from hReal y hyCC, show C.fwd w n q = _ from hReal z hzCC,
      (C.chart ((⇑T)^[n] w)).right_inv (hTerm y hyCC).1,
      (C.chart ((⇑T)^[n] w)).right_inv (hTerm z hzCC).1]
    exact hzEq.trans hyEq.symm
  have hDist := (hNq n hnq w hwτ F hFHalf hFSmall p q hqp (hInit y hyCC).2
    (hInit z hzCC).2 ((hTerm y hyCC).2.trans hLarge) k hk).2.2
  rwa [show C.chart w p = y from (C.chart w).right_inv (hInit y hyCC).1,
    show C.chart w q = z from (C.chart w).right_inv (hInit z hzCC).1] at hDist

/-- The good-component selection of Proposition 4.1 satisfies (F3) for the
original dynamics. The terminal foliation is built separately in the chart of
each component's Pesin reference point. -/
theorem exists_fakeCS_goodComponents_subexp [BorelSpace M] (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
      (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      GoodBoxesMixing.ChartOpen C → UniformSmoothChartTransitions C →
      ∀ τ > 0, ∀ e ∈ Ioo 0 (1 / 8 : ℝ), ∀ (D β₀ γ : ℝ), 0 ≤ γ →
      ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
      ∃ N, ∀ n > N, ∀ B Bb : BoxFamily M du ds,
        IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B →
        IsGoodBoxFamily C τ (e ^ 1000) D γ (lb n) (rb n) (ξb n) Bb →
        MeasurePreserving T μ μ →
        ∃ (J : Finset (Fin B.N)) (Good : Fin B.N → Set M),
          ENNReal.ofReal (1 - e ^ 80) < μ (⋃ j ∈ J, B.box C (ξ n) (r n) j) ∧
          ENNReal.ofReal (1 - e ^ 3) < μ (⋃ i, Bb.box C (ξb n) (rb n) i) ∧
          ∀ j ∈ J,
            let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Finset.univ
            Good j ⊆ U ∧
            (∀ x ∈ Good j, connectedComponentIn U x ⊆ Good j) ∧
            ENNReal.ofReal (1 - e ^ 2) * μ (B.box C (ξ n) (r n) j) ≤ μ (Good j) ∧
            ∀ x ∈ Good j,
              let L := B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Finset.univ x
              ∀ y ∈ L, ∀ z ∈ L, ∀ k ≤ n,
                dist ((⇑T)^[k] y) ((⇑T)^[k] z) ≤
                  τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist y z := by
  obtain ⟨δ₀, hδ₀, hSubexp⟩ := exists_fakeCS_subexp_of_component_reference (M := M) lam hlam K₀
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ T μ hμ du ds C hK hOpen hTrans τ hτ e he D β₀ γ hγ l r ξ lb rb ξb hSc
  obtain ⟨N, hN⟩ := hSubexp δ hδ T μ du ds C hK hOpen hTrans τ hτ D (e ^ 1000) β₀ γ hγ
    l r ξ lb rb ξb hSc
  refine ⟨N, ?_⟩
  intro n hn B Bb hB hBb hPres
  obtain ⟨J, Good, hJ, hI, hGood⟩ := exists_fakeCS_goodComponents he.1 he.2 hB hBb hPres n
  refine ⟨J, Good, hJ, hI, fun j hj => ?_⟩
  obtain ⟨hSubset, hSat, hMass, hRef⟩ := hGood j hj
  refine ⟨hSubset, hSat, hMass, fun x hx => ?_⟩
  obtain ⟨i, w, hw, hwτ, hwnτ, hwnCore⟩ := hRef x hx
  exact hN n hn B Bb hB hBb j Finset.univ (hSubset hx) hw hwτ hwnτ i (Finset.mem_univ _)
    (BoxFamily.coreBox_subset_box i hwnCore)

set_option maxRecDepth 4096 in
/-- The component selection with a loss estimate for every retained pair also
satisfies (F3) on those same components and target indices. -/
theorem exists_fakeCS_referenceComponents_subexp [BorelSpace M] [LocallyConnectedSpace M]
    (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
      (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      GoodBoxesMixing.ChartOpen C → UniformSmoothChartTransitions C →
      ∀ τ > 0, ∀ e ∈ Ioo 0 (1 / 8 : ℝ), ∀ D > 0, ∀ (β₀ γ : ℝ), 0 ≤ γ →
      ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
      ∃ N, ∀ n > N, ∀ B Bb : BoxFamily M du ds,
        IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B →
        IsGoodBoxFamily C τ (e ^ 1000) D γ (lb n) (rb n) (ξb n) Bb →
        MeasurePreserving T μ μ → ∀ σ ≥ 0,
        (∀ j, MeasurableSet (B.plaqueUnion C (ξ n) (r n) (l n) τ j)) →
        (∀ j, μ.real (B.plaqueUnion C (ξ n) (r n) (l n) τ j \
            B.horizontalCoreBox C (ξ n) (r n) σ j) ≤
          e ^ 10 * μ.real (B.plaqueUnion C (ξ n) (r n) (l n) τ j)) →
        (∀ j i, ApproxMul (1 + e ^ 10)
          (μ (B.box C (ξ n) (r n) j ∩ (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i))
          (μ (B.box C (ξ n) (r n) j) * μ (Bb.box C (ξb n) (rb n) i))) →
        ∃ J : Finset (Fin B.N), 1 - e ^ 80 < μ.real (⋃ j ∈ J, B.box C (ξ n) (r n) j) ∧
          ∀ j ∈ J, ∃ (Ij : Finset (Fin Bb.N)) (Good : Set M),
            let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
            let K := B.componentReferenceSet C τ (ξ n) (r n) (l n) σ
              (Bb.badReferenceSet C τ (ξb n) (rb n) (lb n) n) j
            1 - e ^ 3 < μ.real (⋃ i ∈ Ij, Bb.box C (ξb n) (rb n) i) ∧
            IsOpen Good ∧ Good ⊆ U ∧
            (∀ x ∈ Good, connectedComponentIn U x ⊆ Good ∧ (connectedComponentIn U x ∩ K).Nonempty) ∧
            (1 - e ^ 2) * μ.real (B.box C (ξ n) (r n) j) ≤ μ.real Good ∧
            (∀ i ∈ Ij, let A := B.box C (ξ n) (r n) j ∩ (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i
              μ.real (A \ (Good ∩ B.plaqueUnion C (ξ n) (r n) (l n) τ j)) ≤ e ^ 5 * μ.real A) ∧
            ∀ x ∈ Good,
              let L := B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij x
              ∀ y ∈ L, ∀ z ∈ L, ∀ k ≤ n,
                dist ((⇑T)^[k] y) ((⇑T)^[k] z) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist y z := by
  obtain ⟨δ₀, hδ₀, hSubexp⟩ := exists_fakeCS_subexp_of_component_reference (M := M) lam hlam K₀
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ T μ hμ du ds C hK hOpen hTrans τ hτ e he D hD β₀ γ hγ l r ξ lb rb ξb hSc
  obtain ⟨N, hN⟩ := hSubexp δ hδ T μ du ds C hK hOpen hTrans τ hτ D (e ^ 1000) β₀ γ hγ
    l r ξ lb rb ξb hSc
  refine ⟨N, ?_⟩
  intro n hn B Bb hB hBb hPres σ hσ hMeas hStripe hMix
  obtain ⟨J, hJ, hSelected⟩ := exists_fakeCS_referenceComponents he.1 he.2 hσ hB hBb hD
    (hSc.1.1 n).2.2 hPres n hMeas hStripe hMix
  refine ⟨J, hJ, ?_⟩
  intro j hj
  obtain ⟨Ij, Good, hCov, hGoodOpen, hGU, hRef, hMass, hPair⟩ := hSelected j hj
  refine ⟨Ij, Good, hCov, hGoodOpen, hGU, hRef, hMass, hPair, ?_⟩
  intro x hx
  obtain ⟨w, hw, hwK⟩ := (hRef x hx).2
  have hwValid : w ∈ C.pesinSet τ ∧ (⇑T)^[n] w ∈ C.pesinSet τ ∧
      ∃ i, (⇑T)^[n] w ∈ Bb.coreBox C (ξb n) (rb n) (lb n) i := by
    have hBad := hwK.1.1.2
    simpa [badReferenceSet] using hBad
  have hxU := hGU hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU.2
  have hwi := component_mapsTo_box hBb hxU hxi hw
  exact hN n hn B Bb hB hBb j Ij hxU hw hwValid.1 hwValid.2.1 i hi hwi

end RenormalisationCLT.Pesin.Maldonado
