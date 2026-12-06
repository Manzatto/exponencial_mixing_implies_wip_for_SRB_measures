import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Unstable.LeafPathLift
import RenormalisationCLT.Pesin.Unstable.LeafMetric
import RenormalisationCLT.Manifold.MetricDerivative

/-! Intrinsic length of a local unstable plaque, as used in Proposition 4.7. -/

open Set Filter Topology Metric Manifold MeasureTheory Bundle
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

set_option synthInstance.maxHeartbeats 150000 in
/-- Local unstable plaques of the manifold charts lie in the intrinsic
balls of the assembled leaves. The uniform path lift applies because
every point along the graph segment contracts at the same backward rate. -/
theorem localUnstable_subset_leafBall_of_pathLift {β : ℝ} (T : Pesin.C1PlusHolderDiffeo I M β)
    (μ : Measure M) (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → ∀ τ > 0, ∃ Θ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ z ∈ C.pesinSet τ, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ y ∈ C.localUnstable z ρ,
        ∀ L : Pesin.ImmersedLeaf I M β, L.param 0 = y →
        UniformUnstablePathLift I T.toHomeomorph y (lam / 4) L.param →
        C.localUnstable z ρ ⊆ L.ball (Θ * ρ) := by
  let F := T.toHomeomorph
  obtain ⟨d₁, hd₁, hGraph⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  obtain ⟨d₂, hd₂, hCon⟩ := unstable_contraction_small (M := M) lam hlam
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro δ hδ du ds C hA τ hτ
  refine ⟨2 * τ⁻¹, Real.exp (-δ) * τ, mul_pos (Real.exp_pos _) hτ, ?_⟩
  intro z hz ρ hρ hρ₀ y hy L hCenter hLift w hw
  have hzR := C.rad_pos z hz.1
  have hcut : ρ ≤ Real.exp (-δ) * C.rad z :=
    hρ₀.trans (mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le)
  have hρrad : ρ ≤ C.rad z :=
    hcut.trans (mul_le_of_le_one_left hzR.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ.1.le)))
  obtain ⟨_, _, _, h⟩ := hGraph δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ F μ du ds C
  obtain ⟨g, hG, hg₀, _, hgLip, hg, _⟩ := h z hz.1
  obtain ⟨c, A, hφ⟩ := hA z hz.1
  let φ := C.chart z
  let G (a : Eu du) : Coord du ds := (a, g a)
  have hGnorm (a b : Eu du) : ‖G a - G b‖ = ‖a - b‖ := by
    change max ‖a - b‖ ‖g a - g b‖ = _
    apply max_eq_left
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hgLip.dist_le_mul a b
  have hGzero : G 0 = 0 := Prod.ext rfl hg₀
  have hGball (a : Eu du) (ha : a ∈ ball 0 ρ) : G a ∈ ball 0 (C.rad z) := by
    rw [mem_ball_zero_iff] at ha ⊢
    rw [← sub_zero (G a), ← hGzero, hGnorm, sub_zero]
    exact ha.trans_le hρrad
  have hGdisc (a : Eu du) (ha : a ∈ ball 0 ρ) : φ (G a) ∈ C.localUnstable z ρ := by
    refine ⟨G a, ⟨?_, mem_ball_zero_iff.mp ha⟩, rfl⟩
    rw [hG]
    rfl
  have hParam {v : M} (hv : v ∈ C.localUnstable z ρ) :
      ∃ a ∈ ball 0 ρ, φ (G a) = v := by
    rcases hv with ⟨p, ⟨hp, hpNorm⟩, rfl⟩
    have hgEq : p.2 = g p.1 := by rw [hG] at hp; exact hp
    exact ⟨p.1, mem_ball_zero_iff.mpr hpNorm, congrArg φ (Prod.ext rfl hgEq.symm)⟩
  obtain ⟨a, ha, haEq⟩ := hParam hy
  obtain ⟨b, hb, hbEq⟩ := hParam hw
  let seg := ContinuousAffineMap.lineMap (R := ℝ) a b
  let Γ := G ∘ seg
  let γ := φ ∘ Γ
  have hSeg (t : ℝ) (ht : t ∈ Icc 0 1) : seg t ∈ ball 0 ρ := by
    simpa only [seg, ContinuousAffineMap.coe_lineMap_eq] using (convex_ball _ _).lineMap_mem ha hb ht
  have hγDisc (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ C.localUnstable z ρ := hGdisc _ (hSeg t ht)
  have hΓ (t : ℝ) (ht : t ∈ Icc 0 1) : Γ t ∈ ball 0 (C.rad z) := hGball _ (hSeg t ht)
  have hGc : ContDiff ℝ 1 G := contDiff_id.prodMk hg.1
  have hΓc : ContDiff ℝ 1 Γ := hGc.comp seg.contDiff
  have hφc (p : Coord du ds) (hp : p ∈ ball 0 (C.rad z)) :
      ContMDiffAt 𝓘(ℝ, Coord du ds) I 1 φ p := by
    have hsrc := C.ball_subset_source z hz.1 hp
    change p ∈ φ.source at hsrc
    rw [show φ = _ from hφ] at hsrc ⊢
    exact (Charts.contMDiffAt_affineChart hsrc).of_le (by simp)
  have hγc : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) := fun t ht =>
    ((hφc _ (hΓ t ht)).comp t (contMDiffAt_iff_contDiffAt.mpr hΓc.contDiffAt)).contMDiffWithinAt
  have he₀ : γ 0 = y := by
    simpa only [γ, Γ, seg, Function.comp_apply, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_zero] using haEq
  have he₁ : γ 1 = w := by
    simpa only [γ, Γ, seg, Function.comp_apply, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_one] using hbEq
  have hLocalBound {v : M} (hv : v ∈ C.localUnstable z ρ) : dist z v ≤ (C.rad z)⁻¹ * ρ := by
    obtain ⟨u, hu, rfl⟩ := hParam hv
    have hD := C.dist_chart_le z hz.1 0 (mem_ball_self hzR) (G u) (hGball u hu)
    have hDist : dist (0 : Coord du ds) (G u) = ‖u‖ := by
      rw [dist_comm, dist_eq_norm, ← hGzero, hGnorm, sub_zero]
    rw [C.chart_zero z hz.1, hDist] at hD
    exact hD.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (inv_nonneg.mpr hzR.le))
  have hBack {v : M} (hv : v ∈ C.localUnstable z ρ) (n : ℕ) :
      dist ((⇑F.symm)^[n] z) ((⇑F.symm)^[n] v) ≤
        ((C.rad z)⁻¹ ^ 3 * ρ) * Real.exp (-(lam / 2 * n)) := by
    have hvInner : v ∈ C.localUnstable z (Real.exp (-δ) * C.rad z) :=
      (image_mono (fun _ hp => ⟨hp.1, lt_of_lt_of_le hp.2 hcut⟩) :
        C.localUnstable z ρ ⊆ C.localUnstable z (Real.exp (-δ) * C.rad z)) hv
    have hh := hCon δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ F μ du ds C z hz.1 v hvInner n
    refine hh.trans ?_
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLocalBound hv)
        (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      _ = _ := by rw [neg_mul]; ring
  have hRate : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((⇑F.symm)^[n] y) ((⇑F.symm)^[n] (γ t)) ≤ Real.exp (-(lam / 4 * n)) := by
    filter_upwards [eventually_mul_exp_le (C := 2 * ((C.rad z)⁻¹ ^ 3 * ρ)) (half_pos hlam)]
      with n hn t ht
    have hy' := hBack hy n
    have ht' := hBack (hγDisc t ht) n
    have hh := (dist_triangle ((⇑F.symm)^[n] y) ((⇑F.symm)^[n] z) ((⇑F.symm)^[n] (γ t))).trans
      (add_le_add ((dist_comm _ _).le.trans hy') ht')
    rw [← add_mul, ← two_mul] at hh
    exact hh.trans (by convert hn using 2; ring)
  obtain ⟨l, hl, hlEq⟩ := hLift hγc hRate
  have hl₀ : l 0 = 0 := L.injective ((hlEq (left_mem_Icc.mpr zero_le_one)).trans (he₀.trans hCenter.symm))
  have hl₁ : L.param (l 1) = w := (hlEq (right_mem_Icc.mpr zero_le_one)).trans he₁
  have hLength : pathELength I γ 0 1 ≤ ENNReal.ofReal ((C.rad z)⁻¹ * ‖b - a‖) := by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    have hPoint (p : Coord du ds) (hp : p ∈ ball 0 (C.rad z)) :
        ‖(mfderiv 𝓘(ℝ, Coord du ds) I φ p).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap‖ ≤ (C.rad z)⁻¹ := by
      have hBall : ∀ᶠ q in 𝓝 p, q ∈ ball 0 (C.rad z) := isOpen_ball.mem_nhds hp
      exact RenormalisationCLT.Manifold.norm_mfderiv_le_of_eventually_dist_le
        ((hφc p hp).mdifferentiableAt one_ne_zero) (inv_nonneg.mpr hzR.le)
        (hBall.mono (fun q hq => by simpa only [dist_eq_norm] using C.dist_chart_le z hz.1 q hq p hp))
    have hGLip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul (fun u v => by
      simp only [dist_eq_norm, hGnorm, NNReal.coe_one, one_mul, le_rfl])
    refine (setLIntegral_mono' measurableSet_Icc ?_ :
      (∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1‖ₑ) ≤
        ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((C.rad z)⁻¹ * ‖b - a‖)).trans_eq (by simp)
    intro t ht
    have hU : UniqueMDiffWithinAt 𝓘(ℝ) (Icc 0 1) t := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
    have hD := (hφc _ (hΓ t ht)).mdifferentiableAt one_ne_zero
    have hMD : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Coord du ds) 1 Γ := contMDiff_iff_contDiff.mpr hΓc
    rw [mfderiv_comp_mfderivWithin t hD (hMD.mdifferentiableWithinAt one_ne_zero) hU,
      ContinuousLinearMap.comp_apply, mfderivWithin_eq_fderivWithin,
      fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht) (hΓc.differentiable one_ne_zero t)]
    let D := (mfderiv 𝓘(ℝ, Coord du ds) I φ (Γ t)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Γ t)).symm.toContinuousLinearMap
    change ‖D (fderiv ℝ Γ t 1)‖ₑ ≤ _
    have hDer : fderiv ℝ Γ t 1 = fderiv ℝ G (seg t) (b - a) := by
      rw [show Γ = G ∘ seg from rfl, fderiv_comp t (hGc.differentiable one_ne_zero _)
        seg.differentiableAt, ContinuousLinearMap.comp_apply]
      simp [seg]
    rw [hDer, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hGbound : ‖fderiv ℝ G (seg t) (b - a)‖ ≤ ‖b - a‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [NNReal.coe_one, one_mul] using mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lipschitz ℝ (x₀ := seg t) hGLip) (norm_nonneg (b - a)))
    exact (D.le_opNorm _).trans (mul_le_mul (hPoint _ (hΓ t ht)) hGbound
      (norm_nonneg _) (inv_nonneg.mpr hzR.le))
  refine ⟨l 1, ?_, hl₁⟩
  have hPull := Pesin.pullEDist_le_pathELength L.contMDiff_param
    (contMDiffOn_iff_contDiffOn.mpr hl) hl₀ rfl zero_le_one
  have hlenEq : pathELength I (L.param ∘ l) 0 1 = pathELength I γ 0 1 := pathELength_congr hlEq
  rw [hlenEq] at hPull
  refine (hPull.trans hLength).trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  have ha' := mem_ball_zero_iff.mp ha
  have hb' := mem_ball_zero_iff.mp hb
  have hDist : ‖b - a‖ < 2 * ρ := (norm_sub_le _ _).trans_lt (by linarith)
  calc
    _ < (C.rad z)⁻¹ * (2 * ρ) := mul_lt_mul_of_pos_left hDist (inv_pos.mpr hzR)
    _ ≤ _ := by
      have hi := inv_anti₀ hτ hz.2
      nlinarith only [mul_le_mul_of_nonneg_right hi hρ.le]

end RenormalisationCLT.Pesin.Maldonado
