import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSCrossing
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphSubset
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponentModel

/-! The full crossing (F1) for a selected component of good boxes. -/

open Set Filter Topology Metric MeasureTheory Manifold Bundle
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
include I in
/-- On a component with a reference point in both cores, the small graph from
the chart model coincides with the actual fake leaf over the whole stable cube.
The backward scale comparison makes the pullback of a terminal plaque fit
inside the initial margin. -/
theorem exists_fakeCS_mostlyVertical_of_component_reference (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∃ Kf > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M)
      (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      GoodBoxesMixing.ChartOpen C → UniformAffineChartTransitions C →
      ∃ α > 0, ∀ τ > 0, ∀ σ > 0, ∀ eAffine > 0, ∀ (η D β₀ γ K : ℝ), 0 ≤ γ → 0 ≤ K →
      ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
      SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξb n) l →
      ∃ N, ∀ n > N, ∀ B Bb : BoxFamily M du ds,
        IsGoodBoxFamily C τ η D γ (l n) (r n) (ξ n) B →
        IsGoodBoxFamily C τ η D γ (lb n) (rb n) (ξb n) Bb →
        ∀ j (Ij : Finset (Fin Bb.N)) {x w : M},
          x ∈ B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij →
          w ∈ connectedComponentIn (B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij) x →
          w ∈ C.pesinSet τ →
          w ∈ B.coreBox C (ξ n) (r n) (l n) j →
          w ∈ B.horizontalCoreBox C (ξ n) (r n) σ j →
          ∀ i ∈ Ij, (⇑T)^[n] w ∈ Bb.goodCenters C (ξb n) (rb n) (lb n) τ i →
          (∃ g : Eu du → Eu ds, Differentiable ℝ g ∧
            (C.chart (Bb.z i)).symm '' Bb.plaqueOf C (ξb n) (rb n) τ i ((⇑T)^[n] w) =
              hGraph (Bb.c i) (ξb n) g ∧
            ∀ a ∈ chartCube (Bb.c i).1 (ξb n), ‖fderiv ℝ g a‖ ≤ K * (ξb n) ^ γ) →
          (∃ ψ : Eu ds → Eu du, IsC1Hol α (Kf * δ) ψ ∧
            MapsTo ψ (closure (chartCube (B.c j).2 (r n))) (chartCube (B.c j).1 (ξ n)) ∧
            (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij x =
              vGraph (B.c j) (r n) ψ) ∧
          Nonempty (FakeCSComponentModel C (ξ n) (r n) (ξb n) (rb n) eAffine n j Ij i x w) := by
  obtain ⟨δ₁, hδ₁, hPoint⟩ := chart_fwd_eq_iterate_of_small_endpoints (M := M) lam hlam K₀
  obtain ⟨δ₂, hδ₂, hPair⟩ := chart_realization_and_dist_of_small_endpoints_with_domains (M := M) lam hlam K₀
  obtain ⟨δ₃, hδ₃, A, hA, hGraph⟩ := fakeLeaf_graph_isC1Hol_of_const_deriv (M := M) lam hlam K₀
  obtain ⟨δ₄, hδ₄, hPull⟩ := exists_lemma52_pulledBack_plaque_bound (M := M) lam hlam
  obtain ⟨δ₅, hδ₅, hSeparation⟩ := norm_fwd_sub_le_of_small_terminal_slope (M := M) lam hlam K₀
  let Kf := 12 * (A + 1)
  have hKf : 0 < Kf := by dsimp [Kf]; positivity
  refine ⟨min δ₅ (min (min δ₁ δ₂) (min (min δ₃ δ₄) (min (min (1 / 2) (lam ^ 2)) Kf⁻¹))),
    by positivity, Kf, hKf, ?_⟩
  intro δ hδ T μ du ds C hK hOpen hAffine
  have hm := hδ.2.trans_le (min_le_right _ _)
  have hδa := hm.trans_le (min_le_left _ _)
  have hδb := hm.trans_le (min_le_right _ _)
  have hδc := hδb.trans_le (min_le_left _ _)
  have hδd := hδb.trans_le (min_le_right _ _)
  have hδe := hδd.trans_le (min_le_left _ _)
  have hp := hδa.trans_le (min_le_left _ _)
  have hq := hδa.trans_le (min_le_right _ _)
  have hg := hδc.trans_le (min_le_left _ _)
  have hs := hδc.trans_le (min_le_right _ _)
  have hδhalf := (hδe.trans_le (min_le_left _ _)).le
  have hδf : Kf * δ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hδd.trans_le (min_le_right _ _)).le hKf.le
    rwa [mul_inv_cancel₀ hKf.ne'] at h
  have hExp : Real.exp (-lam + Real.sqrt δ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [(Real.sqrt_lt' hlam).2 (hδe.trans_le (min_le_right _ _))]
  have hExp' : 0 < Real.exp (-lam + Real.sqrt δ) := Real.exp_pos _
  have hProd : Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)) < 1 := by
    calc
      _ ≤ 1 * (1 - Real.exp (-lam + Real.sqrt δ)) :=
        mul_le_mul_of_nonneg_right hExp.le (sub_pos.mpr hExp).le
      _ < 1 := by rw [one_mul]; linarith
  obtain ⟨hAδ, α, hα, hGraphs⟩ := hGraph δ ⟨hδ.1, hg⟩ T μ du ds C hK
  refine ⟨α, hα.1, ?_⟩
  intro τ hτ σ hσ eAffine heAffine η D β₀ γ K hγ hK₁ l r ξ lb rb ξb hSc hInverse
  obtain ⟨ρ, hρ, hAT⟩ := hAffine τ hτ (min eAffine (δ / 2)) (lt_min heAffine (div_pos hδ.1 (by norm_num)))
  obtain ⟨Λ, _, hShift⟩ := hPull δ ⟨hδ.1, hs⟩ T μ du ds C τ hτ
  let R (n : ℕ) := 2 * τ⁻¹ ^ 2 * ξ n
  let Rb (n : ℕ) := 2 * τ⁻¹ ^ 2 * ξb n
  let Λ₀ := 1 + 2 * τ⁻¹ ^ 2
  have hτ₀ : 0 < 3 / 4 * τ := by positivity
  have hτ₁ : 0 < τ / 4 := by positivity
  have hR : SmallO R (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) :=
    (hSc.smallO_source_box_chart hγ).const_mul_real _
  have hRb : SmallO (fun n => (4 * τ⁻¹ ^ 2) * ξb n) (fun n => Real.exp (-(δ * n))) :=
    hSc.2.2.2.2.2.2.const_mul_real _
  obtain ⟨Np, hNp⟩ := hPoint δ ⟨hδ.1, hp⟩ T μ du ds C hK τ hτ R _ hR hRb
  obtain ⟨Nq, hNq⟩ := hPair δ ⟨hδ.1, hq⟩ T μ du ds C hK τ hτ R _ hR hRb
  have hMul0 {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (a : ℝ) :
      Tendsto (fun n => a * s n) atTop (𝓝 0) := by simpa only [mul_zero] using hs.const_mul a
  have hRad := hMul0 hSc.1.2.1 (2 * τ⁻¹ ^ 2 + 1)
  have hRadb := hMul0 hSc.2.1.2.1 (2 * τ⁻¹ ^ 2 + 1)
  have hCen := hMul0 hSc.1.2.1 (τ⁻¹ * Λ₀)
  have hCenb := hMul0 hSc.2.1.2.1 (τ⁻¹ * Λ₀)
  have hSmallb := hMul0 hSc.2.1.2.1 Λ
  have hIn : ∀ᶠ n : ℕ in atTop, (2 * τ⁻¹ ^ 3) * (Real.exp (-(lam / 2 * n)) * ξb n) < τ * l n := by
    have hh := hInverse.const_mul_real (2 * τ⁻¹ ^ 3)
    unfold SmallO at hh
    exact (hh.eventually_lt_const hτ).mono (fun n hn => (div_lt_iff₀ (hSc.1.1 n).1).mp hn)
  have hHoriz := hSc.1.eventually_horizontal_margin (A := 2) (m := σ / Real.sqrt (du + 1)) (by positivity)
  have hL := hSc.1.eventually_horizontal_margin (A := 0) zero_lt_one
  have hLb := hSc.2.1.eventually_horizontal_margin (A := 0) zero_lt_one
  have hTerm := hSc.eventually_terminal_margin (A := 2 * τ⁻¹ ^ 4) (K := 2 * K)
  have hBounds : ∀ᶠ n : ℕ in atTop, r n ≤ ξ n ∧ rb n ≤ ξb n ∧
      l n ≤ τ / 4 ∧ lb n ≤ τ / 4 ∧ (2 * τ⁻¹ ^ 2 + 1) * ξ n ≤ 3 / 4 * τ ∧
      (2 * τ⁻¹ ^ 2 + 1) * ξb n ≤ 3 / 4 * τ ∧
      (τ⁻¹ * Λ₀) * ξ n < ρ ∧ (τ⁻¹ * Λ₀) * ξb n < ρ ∧ Λ * ξb n ≤ Real.exp (-δ) * τ ∧
      (2 * τ⁻¹ ^ 3) * (Real.exp (-(lam / 2 * n)) * ξb n) < τ * l n ∧
      l n + 2 * r n ≤ (σ / Real.sqrt (du + 1)) * ξ n ∧
      (2 * τ⁻¹ ^ 4) * Real.exp (2 * Real.sqrt δ * n) * r n + (2 * K) * ξb n ^ (1 + γ) < lb n := by
    filter_upwards [hSc.1.eventually_width_le_radius, hSc.2.1.eventually_width_le_radius,
      hL, hLb, hSc.1.2.1.eventually_lt_const hτ₁, hSc.2.1.2.1.eventually_lt_const hτ₁,
      hRad.eventually_lt_const hτ₀, hRadb.eventually_lt_const hτ₀, hCen.eventually_lt_const hρ,
      hCenb.eventually_lt_const hρ, hSmallb.eventually_lt_const (mul_pos (Real.exp_pos _) hτ),
      hIn, hHoriz, hTerm] with n hr hrb hl hlb hξ hξb hR₀ hRb₀ hD hDb hb hi hh ht
    simp only [zero_mul, add_zero, one_mul] at hl hlb
    exact ⟨hr, hrb, hl.trans hξ.le, hlb.trans hξb.le, hR₀.le, hRb₀.le, hD, hDb, hb.le, hi, hh, ht⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBounds
  refine ⟨max N (max Np Nq), ?_⟩
  intro n hn B Bb hB hBb j Ij x w hx hw hwτ hwCore hwHoriz i hi hwTerm
  rintro ⟨g, hgDiff, hgEq, hgDer⟩
  obtain ⟨hr, hrb, hl, hlb, hRoom, hRoomb, hNear, hNearb, hRadb, hInv, hHoriz, hTerm⟩ :=
    hN n ((le_max_left _ _).trans hn.le)
  have hn' := le_max_right N (max Np Nq) |>.trans_lt hn
  have hnp := (le_max_left Np Nq).trans_lt hn'
  have hnq := (le_max_right Np Nq).trans_lt hn'
  obtain ⟨hlpos, hrpos, hξ⟩ := hSc.1.1 n
  obtain ⟨hlbpos, hrbpos, hξb⟩ := hSc.2.1.1 n
  have hWidth (s : ℝ) (h : 0 ≤ s) (hs : (2 * τ⁻¹ ^ 2 + 1) * s ≤ 3 / 4 * τ) :
      2 * τ⁻¹ ^ 2 * s < τ := by
    nlinarith only [hs, h, hτ]
  have hLarge : Rb n < (4 * τ⁻¹ ^ 2) * ξb n := by
    dsimp [Rb]
    nlinarith only [mul_pos (by positivity : 0 < τ⁻¹ ^ 2) hξb]
  have hwj : w ∈ B.box C (ξ n) (r n) j := coreBox_subset_box j hwCore
  have hwni : (⇑T)^[n] w ∈ Bb.box C (ξb n) (rb n) i := coreBox_subset_box i hwTerm.1
  have hTarget (y : M) (hy : y ∈ B.box C (ξ n) (r n) j) :
      y ∈ (C.chart w).target ∧ ‖(C.chart w).symm y‖ < R n :=
    box_in_reference_chart C hOpen hB hτ hξ hr (hWidth _ hξ.le hRoom).le hwτ hwj hy
  have hModel (p : Coord du ds) (hp : ‖p.2‖ < R n) (hp' : ‖C.fwd w n p‖ ≤ Rb n) :
      C.chart ((⇑T)^[n] w) (C.fwd w n p) = (⇑T)^[n] (C.chart w p) :=
    hNp n hnp w hwτ p hp (hp'.trans_lt hLarge) n le_rfl
  let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
  have hCoords := modelCoordinates_of_pullback_component C hOpen hB hBb hτ hξ hξb hr hrb
    (hWidth _ hξ.le hRoom).le (hWidth _ hξb.le hRoomb) j i n Ij hw hwτ hwTerm.2 hwni hModel
  have hxi := (hCoords x (mem_connectedComponentIn hx)).1
  have hDist : dist (B.z j) w < ρ :=
    (dist_comm _ _).trans_lt ((dist_reference_box_center_lt C hB hτ hr hwj).trans hNear)
  have hDistb : dist (Bb.z i) ((⇑T)^[n] w) < ρ :=
    (dist_comm _ _).trans_lt ((dist_reference_box_center_lt C hBb hτ hrb hwni).trans hNearb)
  obtain ⟨A₁, b₁, hA₁, hAT₁⟩ := hAT _ (hB.center_mem j) _ hwτ hDist
  obtain ⟨A₂, b₂, hA₂, hAT₂⟩ := hAT _ (hBb.center_mem i) _ hwTerm.2 hDistb
  obtain ⟨A₀, b₀, hA₀, hAT₀⟩ := hAT _ hwτ _ (hB.center_mem j) ((dist_comm _ _).trans_lt hDist)
  have hA₁δ := hA₁.trans (min_le_right _ _)
  have hA₂δ := hA₂.trans (min_le_right _ _)
  have hEnd (y : M) (hy : y ∈ connectedComponentIn U x) :
      C.fwd w n ((C.chart w).symm y) ∈ (C.chart ((⇑T)^[n] w)).source ∧
      C.chart ((⇑T)^[n] w) (C.fwd w n ((C.chart w).symm y)) = (⇑T)^[n] y := by
    have h := hCoords y hy
    rw [h.2.2.2.2.2]
    exact ⟨(C.chart ((⇑T)^[n] w)).map_target h.2.2.2.1,
      (C.chart ((⇑T)^[n] w)).right_inv h.2.2.2.1⟩
  have hComponentModel : Nonempty (FakeCSComponentModel C (ξ n) (r n) (ξb n) (rb n)
      eAffine n j Ij i x w) :=
    fakeCSComponentModel_of_affine_coordinates C hB hrpos hδ.1.le hδhalf A₀ A₂ b₀ b₂
      (hA₀.trans (min_le_left _ _)) (hA₀.trans ((min_le_right _ _).trans (by linarith only [hδhalf])))
      (hA₂.trans (min_le_left _ _)) hA₂δ hAT₀ hAT₂
      (fun u hu => ⟨(hCoords u hu).1, hEnd u hu⟩) hAδ
      (fun F hF hConst p => hGraphs F hF hConst w hwτ.1 n p)
      (fun F hF p q hLeaf k hk =>
        hSeparation δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C hK F hF w hwτ.1 n p p q
          (F.mem_self _) hLeaf k hk)
  refine ⟨?_, hComponentModel⟩
  obtain ⟨ψ, F, hψ, hF, hLabel, hEq, hSub⟩ := fakeCSLeaf_graph_of_affine_models C hB hBb hx hxi
    (fun y hy => (hCoords y hy).2.1) hEnd A₁ A₂ b₁ b₂
    (hA₁δ.trans (by linarith [hδ.1])) hA₂δ hAT₁ hAT₂ hα.1.le
    (hα.2.trans C.α₂_le_one) hA.le hδ.1.le hδhalf hAδ
    (fun F hF hConst => hGraphs F hF hConst w hwτ.1 n ((C.chart w).symm x))
  have hStab : ∀ y ∈ Bb.plaqueOf C (ξb n) (rb n) τ i ((⇑T)^[n] w),
      dist ((C.chart (Bb.z i)).symm y).2 ((C.chart (Bb.z i)).symm ((⇑T)^[n] w)).2 ≤
        (2 * K) * ξb n ^ (1 + γ) := by
    intro y hy
    have hSelf : (⇑T)^[n] w ∈ Bb.plaqueOf C (ξb n) (rb n) τ i ((⇑T)^[n] w) := by
      exact ⟨⟨0, ⟨C.zero_mem_chartUnstable _, by simpa using hτ⟩, C.chart_zero _ hwTerm.2.1⟩, hwni⟩
    have hyG := mem_image_of_mem (C.chart (Bb.z i)).symm hy
    have hwG := mem_image_of_mem (C.chart (Bb.z i)).symm hSelf
    rw [hgEq] at hyG hwG
    rw [hyG.2, hwG.2, dist_eq_norm]
    exact norm_sub_le_of_uniformSlope_on_chartCube hgDiff (Bb.c i).1 hξb hK₁ hgDer hyG.1 hwG.1
  have hBack (y : M) (hy : y ∈ Bb.plaqueOf C (ξb n) (rb n) τ i ((⇑T)^[n] w)) :
      dist ((⇑T.symm)^[n] y) w < τ * l n := by
    have h := hShift hBb hrbpos hrb hRadb i _ hwTerm y hy n
    rw [(show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n w] at h
    exact h.trans_lt hInv
  have hMargin : l n + 2 * (Kf * δ) * r n ≤ σ * ξ n / Real.sqrt (du + 1) := by
    rw [mul_div_right_comm]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show 2 * (Kf * δ) ≤ 2 by linarith only [hδf])
      hrpos.le)).trans hHoriz
  refine ⟨ψ, hψ, isMostlyVertical_of_model_with_core_margins (I := I)
    (S := (2 * K) * ξb n ^ (1 + γ)) hB hBb hτ hξ hξb hrpos hr hrb
    hlpos hl hlbpos hlb hRoom hRoomb hσ.le hi hx hxi hw hwCore hwHoriz hwTerm hBack
    (mul_nonneg (mul_nonneg (by norm_num) hK₁) (Real.rpow_nonneg hξb.le _)) hStab hTerm
    (mul_nonneg hKf.le hδ.1.le) hδf hψ hMargin F A₁ A₂ b₁ b₂
    (hA₁δ.trans_lt (by linarith)) hAT₁ hAT₂ (fun y hy => (hTarget y hy).1) hEq hSub hLabel ?_⟩
  intro u hu v hv huF hvF
  let p := (C.chart w).symm u
  let q := (C.chart w).symm v
  have hvRead := hTarget v hv
  have hq' : ‖q.2‖ < R n := (le_max_right _ _).trans_lt hvRead.2
  have hSep := hNq n hnq w hwτ F (fun a b => (hF a b).trans hδhalf)
    (fun a b => (hF a b).trans_lt ((lt_div_iff₀ (mul_pos hExp' (sub_pos.mpr hExp))).mpr
      (mul_lt_of_lt_one_right hδ.1 hProd))) p q ?_ (hCoords u hu).2.2.1 hq'
    ((hCoords u hu).2.2.2.2.1.trans hLarge) n le_rfl
  · obtain ⟨_, hOrbit, hMetric, _, hSource⟩ := hSep
    rw [(C.chart w).right_inv (hCoords u hu).2.1, (C.chart w).right_inv hvRead.1] at hMetric
    exact ⟨C.ball_subset_source _ (C.iterate_mem_reg hwτ.1 n) hSource,
      hOrbit.trans (congrArg ((⇑T)^[n]) ((C.chart w).right_inv hvRead.1)), hMetric⟩
  · change (C.fwd w n q).1 = F.Φ (C.fwd w n p) (C.fwd w n q).2
    rw [F.eq_of_mem _ _ huF]
    exact hvF

end RenormalisationCLT.Pesin.Maldonado
