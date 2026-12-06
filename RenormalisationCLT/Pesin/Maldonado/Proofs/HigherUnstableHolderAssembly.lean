import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherUnstableAssembly
import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherCutoffHolder
import RenormalisationCLT.Pesin.Unstable.LeafParamHigherHolder

/-! Fractional regularity of the global unstable parametrization. -/

open Set Filter Topology Metric MeasureTheory Bundle
open scoped ContDiff Manifold NNReal

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore PesinCore.DominatedSystem PesinUnstable PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The fractional regularity of the dynamics and of the rescaled cut-off
remainders lifts to the same global parametrization as in the integer case. -/
theorem exists_globalUnstable_of_higherHolderAffineCharts {k : ℕ} (hk : 2 ≤ k) {β : ℝ}
    (F : M ≃ₘ^1⟮I, I⟯ M) (hFHolder : Pesin.IsContMDiffHolder I I k β F)
    (hβ : β ∈ Ioc (0 : ℝ) 1) (C : LyapunovCharts F.toHomeomorph μ lam δ du ds)
    (hA : ∀ z ∈ C.reg, ∃ (c : M) (L : Coord du ds ≃L[ℝ] E), C.chart z = affineChart I c z L)
    {a H : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hH : 0 ≤ H)
    (hLoc : ∀ z ∈ C.reg, ∀ p ∈ closedBall (0 : Coord du ds) (2 * (a * C.rad z)),
      ContDiffAt ℝ k (fun v => C.fext z v - C.lin z v) p ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ k →
          ‖iteratedFDeriv ℝ j (fun v => C.fext z v - C.lin z v) p‖ ≤ H * (C.rad z)⁻¹)
    (hCut : ∀ z ∈ C.reg, ∀ p,
      ContDiffLocHolderAt k β (smoothCutoff (a * C.rad z) (fun v => C.fext z v - C.lin z v)) p)
    (hScaled : ∀ x ∈ C.reg, ∀ n : ℤ,
      let f (i : ℕ) := smoothCutoff (a * C.rad (intOrbit F.toHomeomorph x (n - i - 1)))
        (fun v => C.fext (intOrbit F.toHomeomorph x (n - i - 1)) v -
          C.lin (intOrbit F.toHomeomorph x (n - i - 1)) v)
      let g (i : ℕ) (v : Coord du ds) :=
        Real.exp ((3 * lam / 4) * i) • f i (Real.exp (-((3 * lam / 4) * (i + 1))) • v)
      ∀ R > 0, ∃ B ≥ (0 : ℝ), ∀ i, HolderOn (iteratedFDeriv ℝ k (g i)) (ball 0 R) B β)
    {x : M} (hx : x ∈ C.reg) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hδsmall : δ < lam / 16)
    (hTemp : ((k : ℝ) + 1) * δ < 3 * lam / 4)
    (hs : Real.exp δ + (1 + 2 * bumpC1 (Coord du ds)) * δ < Real.exp (lam / 8))
    (hu : Real.exp (lam / 8 - (lam - δ)) +
      (1 + 2 * bumpC1 (Coord du ds)) * δ * Real.exp (-(lam / 8)) < 1)
    (hgap : Real.exp δ + 3 * ((1 + 2 * bumpC1 (Coord du ds)) * δ) < Real.exp (lam - δ))
    (hfast : Real.exp (3 * lam / 4 - (lam - δ)) +
      (1 + 2 * bumpC1 (Coord du ds)) * δ * Real.exp (-(3 * lam / 4)) < 1)
    (hRate : ∀ y ∈ Pesin.globalUnstable F.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
      dist ((⇑F.toHomeomorph.symm)^[n] x) ((⇑F.toHomeomorph.symm)^[n] y) ≤
        Real.exp (-(lam / 4 * n))) :
    ∃ P : Eu du → M,
      P 0 = x ∧ range P = Pesin.globalUnstable F.toHomeomorph x ∧ Function.Injective P ∧
      Pesin.IsContMDiffHolder 𝓘(ℝ, Eu du) I k β P ∧
      (∀ u, Function.Injective (mfderiv 𝓘(ℝ, Eu du) I P u)) ∧
      (∀ u ∈ closedBall 0 (a * unstableRadii C x 0 / 2), C.rad x * ‖u‖ ≤ dist x (P u)) ∧
      ∀ u, ‖u‖ < a * unstableRadii C x 0 → ∀ i : ℕ,
        dist ((⇑F.toHomeomorph.symm)^[i] x) ((⇑F.toHomeomorph.symm)^[i] (P u)) ≤
          (C.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hj : 1 ≤ j := by omega
  have ha₁ : a ≤ 1 := ha.2.le.trans (by norm_num)
  obtain ⟨S, hSa, hSb, hSδ, hS, hF⟩ := exists_cutoff_dominatedSystem_along_orbit hx ha.1
  have hSδ' : (S.δ : ℝ) = (1 + 2 * bumpC1 (Coord du ds)) * δ := by
    rw [hSδ]
    push_cast
    rw [Real.coe_toNNReal _ hδ, coe_bumpC1nn]
  let r₀ : S.Rate := ⟨lam / 8, by rw [hSb, hSδ']; exact hs, by rw [hSa, hSδ']; exact hu⟩
  let r : S.Rate := ⟨3 * lam / 4,
    by rw [hSb, hSδ']; exact hs.trans (Real.exp_lt_exp.mpr (by linarith)),
    by rw [hSa, hSδ']; exact hfast⟩
  have hr : δ < r.γ := by dsimp [r]; linarith
  have hθ : S.theta < 1 := theta_lt_one r (by rw [hSa, hSb, hSδ']; exact hgap)
  have hTempered := higherCutoff_remainders_tempered hk hδ C hx ha hH hLoc
  simp only [← hS] at hTempered
  obtain ⟨hC, hD₀, hB⟩ := hTempered
  have hCHolder (n : ℤ) (p : Coord du ds) : ContDiffLocHolderAt (j + 1) β (S.h n) p := by
    rw [hS]
    exact hCut _ (intOrbit_mem_reg_higher hx n) p
  have hG (n : ℤ) (u : Eu du) : ContDiffLocHolderAt (j + 1) β (graphMap r n) u := by
    refine contDiffLocHolderAt_graphMap_of_scaledHolder hj r n (by dsimp [r]; positivity)
      hTemp ⟨hβ.1.le, hβ.2⟩ hC hD₀ ?_ ?_ u
    · intro R _
      obtain ⟨K, hK, hKbound⟩ := hB n
      exact ⟨fun _ => K, fun _ => hK, fun m _ hm i p _ => hKbound m hm i p⟩
    · intro R hR
      obtain ⟨B, hB, hHolder⟩ := hScaled x hx n R hR
      refine ⟨B, hB, fun i => ?_⟩
      have hEq : scaledH (sys := S) r.γ n i = fun v =>
          Real.exp ((3 * lam / 4) * i) •
            smoothCutoff (a * C.rad (intOrbit F.toHomeomorph x (n - i - 1)))
              (fun w => C.fext (intOrbit F.toHomeomorph x (n - i - 1)) w -
                C.lin (intOrbit F.toHomeomorph x (n - i - 1)) w)
              (Real.exp (-((3 * lam / 4) * (i + 1))) • v) := by
        funext v
        unfold scaledH
        rw [hS]
      rw [hEq]
      exact hHolder i
  let Φ (n : ℤ) : Coord du ds → M := C.chart (intOrbit F.toHomeomorph x n)
  let ρ (n : ℕ) := a * unstableRadii C x n
  let P := leafParamOnRadii r F.toEquiv Φ ρ
  have hρ : 0 < ρ 0 := mul_pos ha.1 (unstableRadii_pos hx 0)
  have hslow := cutoff_unstableRadii_slow ha.1.le hx
  have hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ := realizes_cutoff_unstableRadii hδ hx ha₁ r hF
  have hΦ := cutoff_affineCharts hA hx hδ ha₁
  have hC₁ (n : ℤ) : ContDiff ℝ 1 (S.h n) := (hC n).of_le (by exact_mod_cast (by omega : 1 ≤ j + 1))
  obtain ⟨h0, hRange, hInj, hImm, hLow, hExp⟩ :=
    cutoff_leafParam_geometry F C hA ha hx hlam hδ hδsmall r₀ r rfl rfl hθ hC₁ hF hRate
  exact ⟨P, h0, hRange, hInj,
    leafParamOnRadii_isContMDiffHolder_of_graph (by omega) hβ r hCHolder hG
      F.toHomeomorph hFHolder hslow hR hr hρ hΦ,
    hImm, hLow, hExp⟩

end RenormalisationCLT.Pesin.Maldonado
