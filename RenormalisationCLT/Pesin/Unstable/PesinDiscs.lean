import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableAssembly
import RenormalisationCLT.Pesin.Unstable.LeafMetricBlocks
import RenormalisationCLT.Pesin.Charts.PesinSets
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Uniform embedded intrinsic disks obtained from radial chart bounds. -/

open Set Filter Topology Manifold Metric MeasureTheory Bundle
open scoped ContDiff Manifold Topology ENNReal

namespace RenormalisationCLT.Pesin

open Maldonado PesinCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Radial comparison and contraction on a fixed fraction of the Lyapunov
radius suffice to form compact Pesin blocks with uniform intrinsic disks. -/
theorem exists_compact_pesin_discs_of_radial
    {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam δ β α : ℝ} {du ds : ℕ}
    (A : LyapunovCharts T μ lam δ du ds) (hδ : 0 ≤ δ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (L : M → ImmersedLeaf I M β) {G : M → Prop} (hG : ∀ᵐ x ∂μ, G x)
    (hGR : ∀ x, G x → x ∈ A.reg)
    (hL : ∀ x, G x → IsUnstableLeaf I M T x (L x) ∧
      (∀ u ∈ closedBall 0 (α * unstableRadii A x 0 / 2),
        A.rad x * ‖u‖ ≤ dist x ((L x).param u)) ∧
      ∀ u, ‖u‖ < α * unstableRadii A x 0 → ∀ i : ℕ,
        dist ((⇑T.symm)^[i] x) ((⇑T.symm)^[i] ((L x).param u)) ≤
          (A.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i))) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ (P : ℝ → Set M) (ξ C : ℝ → ℝ),
      (∀ τ ∈ Ioo 0 τ₀, IsCompact (P τ) ∧ 0 < ξ τ) ∧
      (∀ τ τ', 0 < τ' → τ' < τ → τ < τ₀ → P τ ⊆ P τ') ∧
      Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ,
        IsUnstableLeaf I M T x (L x) ∧ (L x).IsEmbeddedDisc (ξ τ)) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, ∀ y ∈ (L x).ball (ξ τ), ∀ i : ℕ,
        dist ((⇑T.symm)^[i] x) ((⇑T.symm)^[i] y) ≤ C τ * Real.exp (-lam * i / 2)) := by
  classical
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := ⟨g, hg.continuous, hmetric⟩
  let R (x : M) := α * unstableRadii A x 0 / 2
  obtain ⟨Λ, hΛc, hΛmono, hΛ, hΛlim⟩ := exists_compact_pesin_sets A.measurable_rad.inv hG
  let f (τ : ℝ) := ⌊τ⁻¹⌋₊
  let ξ (τ : ℝ) := α * Real.exp (-δ) / (4 * ((f τ : ℝ) + 1) ^ 2)
  have hξ (τ : ℝ) : 0 < ξ τ := by dsimp [ξ]; positivity
  have hBlock (τ : ℝ) (x : M) (hx : x ∈ Λ (f τ)) :
      G x ∧ 0 < R x ∧ ξ τ < A.rad x * R x := by
    have hxG := (hΛ _ _ hx).2
    have hxR := hGR _ hxG
    have hpos := A.rad_pos x hxR
    have hrad : ((f τ : ℝ) + 1)⁻¹ ≤ A.rad x := by
      rw [← inv_inv (A.rad x)]
      exact inv_anti₀ (inv_pos.mpr hpos) ((hΛ _ _ hx).1.trans (by linarith))
    refine ⟨hxG, half_pos (mul_pos hα (unstableRadii_pos hxR 0)), ?_⟩
    have hSq := pow_le_pow_left₀ (show 0 ≤ ((f τ : ℝ) + 1)⁻¹ by positivity) hrad 2
    change α * Real.exp (-δ) / (4 * ((f τ : ℝ) + 1) ^ 2) <
      A.rad x * (α * (Real.exp (-δ) * A.rad x) / 2)
    have he : α * Real.exp (-δ) / (4 * ((f τ : ℝ) + 1) ^ 2) =
        (α * Real.exp (-δ) / 4) * (((f τ : ℝ) + 1)⁻¹) ^ 2 := by
      have hne : (f τ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [he]
    grw [hSq]
    nlinarith only [mul_pos (mul_pos hα (Real.exp_pos (-δ))) (pow_pos hpos 2)]
  refine ⟨1, one_pos, (fun τ => Λ (f τ)), ξ, (fun _ => 1),
    fun τ _ => ⟨hΛc _, hξ τ⟩, ?_, ?_, ?_, ?_⟩
  · intro τ τ' hτ' hτ _
    exact hΛmono (Nat.floor_mono (inv_anti₀ hτ' hτ.le))
  · simpa only [measure_univ, Function.comp_def, f] using
      hΛlim.comp (tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  · intro τ _ x hx
    obtain ⟨hxG, hR, hr⟩ := hBlock τ x hx
    obtain ⟨hxL, hLower, _⟩ := hL x hxG
    refine ⟨hxL, ?_⟩
    have hLow : ∀ u ∈ closedBall 0 (R x), A.rad x * ‖u‖ ≤ dist ((L x).param 0) ((L x).param u) :=
      fun u hu => by rw [show (L x).param 0 = x from hxL.1]; exact hLower u hu
    obtain ⟨K, hUpper⟩ := (L x).exists_norm_mfderiv_bound_on_closedBall (R x)
    exact (L x).isEmbeddedDisc_of_radial (A.rad_pos x (hGR x hxG)) hR (hξ τ).le hLow hUpper hr
  · intro τ _ x hx y hy i
    obtain ⟨hxG, hR, hr⟩ := hBlock τ x hx
    obtain ⟨hxL, hLower, hExp⟩ := hL x hxG
    have hxR := hGR x hxG
    have hpos := A.rad_pos x hxR
    have hLow : ∀ u ∈ closedBall 0 (R x), A.rad x * ‖u‖ ≤ dist ((L x).param 0) ((L x).param u) :=
      fun u hu => by rw [show (L x).param 0 = x from hxL.1]; exact hLower u hu
    obtain ⟨u, hu, rfl⟩ := (L x).ball_subset_image_of_radial hpos hR.le hLow hr.le hy
    have huR : ‖u‖ < R x :=
      (mem_ball_zero_iff.mp hu).trans_le ((div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hr.le))
    have hRt : R x < α * unstableRadii A x 0 := half_lt_self (mul_pos hα (unstableRadii_pos hxR 0))
    refine (hExp u (huR.trans hRt) i).trans ?_
    have hBound : (A.rad x)⁻¹ * ‖u‖ ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hpos]
      exact (huR.trans hRt).le.trans ((mul_le_of_le_one_left (unstableRadii_pos hxR 0).le hα₁).trans
        (unstableRadii_le_rad hδ hxR 0))
    simpa only [one_mul, show -(lam / 2 * (i : ℝ)) = -lam * i / 2 by ring] using
      mul_le_mul_of_nonneg_right hBound (Real.exp_pos (-(lam / 2 * i))).le

end RenormalisationCLT.Pesin
