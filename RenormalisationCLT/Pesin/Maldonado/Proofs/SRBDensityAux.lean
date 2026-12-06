import Mathlib

/-!
# Abstract measure-theoretic helpers for `srb_condMeasure_approx` (a14)

* `approxMul_of_density_ratio` — the last step of Maldonado's Lemma `SRBdensityHol`: a
  probability `κ = ρ · m|_W` whose density has oscillation ratio `≤ a` on `W` satisfies
  `κ(A) ∼_{a²} m(A ∩ W)/m(W)`.
* `compProd_eq_map_of_plaque_disintegration`, `kernel_ae_eq_of_plaque_disintegration` —
  uniqueness (mod `ν`) of a disintegration along a family of disjoint plaques *with a measurable
  index map*, via Mathlib's `Kernel.ae_eq_of_compProd_eq`.
* `summable_abs_tsum_le_of_geom` — the distortion bound for the Ledrappier–Young cocycle
  `log Δ(z, y) = ∑_{n ≥ 1} (log J^u(T^{-n} z) - log J^u(T^{-n} y))` (Lemma `JuHol`,
  Corollary `JacHolderCor`), in abstract form.

(Only `ApproxMul` is needed from the Maldonado development; it is restated here as a local
abbreviation-free inequality to keep this file independent of the manifold setting.)
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

/-! ## Bounded density ratio gives the `∼` estimate -/

theorem density_ratio_bounds {X : Type*} [MeasurableSpace X] (m : Measure X) (W : Set X)
    (hW : NullMeasurableSet W m) (κ : Measure X) [IsProbabilityMeasure κ] (ρ : X → ℝ≥0∞)
    (hκ : κ = (m.restrict W).withDensity ρ) {a : ℝ} (ha : 0 ≤ a)
    (hρ : ∀ y ∈ W, ∀ z ∈ W, ρ y ≤ ENNReal.ofReal a * ρ z) {A : Set X} (hA : MeasurableSet A) :
    κ A ≤ ENNReal.ofReal (a ^ 2) * (m (A ∩ W) / m W) ∧
      m (A ∩ W) / m W ≤ ENNReal.ofReal (a ^ 2) * κ A := by
  set oa := ENNReal.ofReal a with hoa
  have hoa_top : oa ≠ ∞ := ENNReal.ofReal_ne_top
  have hsq : ENNReal.ofReal (a ^ 2) = oa * oa := by
    rw [pow_two, ENNReal.ofReal_mul ha]
  -- integral formula
  have hint : ∀ B : Set X, MeasurableSet B → κ B = ∫⁻ y in B ∩ W, ρ y ∂m := by
    intro B hB
    rw [hκ, withDensity_apply _ hB, Measure.restrict_restrict hB]
  -- nonempty
  obtain ⟨z, hz⟩ : W.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have := hint univ MeasurableSet.univ
    simp at this
  set r := ρ z
  have hup : ∀ B : Set X, MeasurableSet B → κ B ≤ oa * r * m (B ∩ W) := by
    intro B hB
    rw [hint B hB, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem₀ (hB.nullMeasurableSet.inter hW)] with y hy
    exact hρ y hy.2 z hz
  have hlo : ∀ B : Set X, MeasurableSet B → r * m (B ∩ W) ≤ oa * κ B := by
    intro B hB
    rw [hint B hB, ← lintegral_const_mul' _ _ hoa_top, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem₀ (hB.nullMeasurableSet.inter hW)] with y hy
    exact hρ z hz y hy.2
  have h1 : (1 : ℝ≥0∞) ≤ oa * r * m W := by
    have := hup univ MeasurableSet.univ
    rwa [measure_univ, univ_inter] at this
  have h2 : r * m W ≤ oa := by
    have := hlo univ MeasurableSet.univ
    rwa [measure_univ, univ_inter, mul_one] at this
  have hmW0 : m W ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact absurd h1 (by simp)
  have hr0 : r ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at h1; exact absurd h1 (by simp)
  have hmWtop : m W ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top hr0] at h2
    exact hoa_top (top_le_iff.mp h2)
  rw [hsq]
  constructor
  · rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hmW0) (Or.inl hmWtop)]
    calc κ A * m W ≤ oa * r * m (A ∩ W) * m W := by gcongr; exact hup A hA
      _ = oa * m (A ∩ W) * (r * m W) := by ring
      _ ≤ oa * m (A ∩ W) * oa := by gcongr
      _ = oa * oa * m (A ∩ W) := by ring
  · refine ENNReal.div_le_of_le_mul ?_
    calc m (A ∩ W) ≤ oa * r * m W * m (A ∩ W) := le_mul_of_one_le_left' h1
      _ = oa * m W * (r * m (A ∩ W)) := by ring
      _ ≤ oa * m W * (oa * κ A) := mul_le_mul_right (hlo A hA) _
      _ = oa * oa * κ A * m W := by ring

/-! ## Uniqueness of disintegrations along plaques with a measurable index map -/

section Unique

variable {M Ξ : Type*} [MeasurableSpace M] [MeasurableSpace Ξ]

theorem kernel_apply_preimage_inter (plaque : Ξ → Set M) (π : M → Ξ)
    (hπW : ∀ w, ∀ y ∈ plaque w, π y = w) (κ : Kernel Ξ M)
    (hκW : ∀ w, ∀ᵐ y ∂(κ w), y ∈ plaque w) (B : Set Ξ) (S : Set M)
    (w : Ξ) : κ w (π ⁻¹' B ∩ S) = B.indicator (fun w => κ w S) w := by
  classical
  by_cases hw : w ∈ B
  · rw [indicator_of_mem hw]
    refine measure_congr ?_
    filter_upwards [hκW w] with y hy
    have : y ∈ π ⁻¹' B := by simp [hπW w y hy, hw]
    simp [this]
  · rw [indicator_of_notMem hw]
    refine measure_mono_null (t := {y | π y ∈ B}) (fun y hy => hy.1) ?_
    have : ∀ᵐ y ∂(κ w), π y ∉ B := by
      filter_upwards [hκW w] with y hy
      rw [hπW w y hy]; exact hw
    simpa [ae_iff] using this

theorem compProd_eq_map_of_plaque_disintegration (μ : Measure M) [IsFiniteMeasure μ] (X : Set M)
    (plaque : Ξ → Set M) (π : M → Ξ) (hπ : Measurable π)
    (hπW : ∀ w, ∀ y ∈ plaque w, π y = w) (ν : Measure Ξ) (κ : Kernel Ξ M) [IsMarkovKernel κ]
    (hκW : ∀ w, ∀ᵐ y ∂(κ w), y ∈ plaque w)
    (hdis : ∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ w S ∂ν) :
    (μ.restrict X).map (fun y => (π y, y)) = ν ⊗ₘ κ := by
  have hf : Measurable fun y => (π y, y) := hπ.prodMk measurable_id
  have : IsFiniteMeasure ν := by
    constructor
    have := hdis univ MeasurableSet.univ
    simp only [measure_univ, lintegral_const, one_mul] at this
    rw [← this]; exact measure_lt_top _ _
  have hrect : ∀ B : Set Ξ, MeasurableSet B → ∀ S : Set M, MeasurableSet S →
      (μ.restrict X).map (fun y => (π y, y)) (B ×ˢ S) = (ν ⊗ₘ κ) (B ×ˢ S) := by
    intro B hB S hS
    rw [Measure.map_apply hf (hB.prod hS), Measure.restrict_apply (hf (hB.prod hS)),
      Measure.compProd_apply_prod hB hS]
    have hpre : (fun y => (π y, y)) ⁻¹' (B ×ˢ S) = π ⁻¹' B ∩ S := by ext y; simp
    rw [hpre, hdis _ ((hπ hB).inter hS)]
    simp_rw [kernel_apply_preimage_inter plaque π hπW κ hκW B S]
    rw [lintegral_indicator hB]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨B, hB, S, hS, rfl⟩
    exact hrect B hB S hS
  · simpa [univ_prod_univ] using hrect univ MeasurableSet.univ univ MeasurableSet.univ

theorem kernel_ae_eq_of_plaque_disintegration [MeasurableSpace.CountablyGenerated M]
    (μ : Measure M) [IsFiniteMeasure μ] (X : Set M)
    (plaque : Ξ → Set M) (π : M → Ξ) (hπ : Measurable π)
    (hπW : ∀ w, ∀ y ∈ plaque w, π y = w) (ν : Measure Ξ) (κ κ' : Kernel Ξ M) [IsMarkovKernel κ]
    [IsMarkovKernel κ']
    (hκW : ∀ w, ∀ᵐ y ∂(κ w), y ∈ plaque w) (hκW' : ∀ w, ∀ᵐ y ∂(κ' w), y ∈ plaque w)
    (hdis : ∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ w S ∂ν)
    (hdis' : ∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ' w S ∂ν) :
    κ =ᵐ[ν] κ' := by
  have : IsFiniteMeasure ν := by
    constructor
    have := hdis univ MeasurableSet.univ
    simp only [measure_univ, lintegral_const, one_mul] at this
    rw [← this]; exact measure_lt_top _ _
  refine Kernel.ae_eq_of_compProd_eq ?_
  rw [← compProd_eq_map_of_plaque_disintegration μ X plaque π hπ hπW ν κ hκW hdis,
    compProd_eq_map_of_plaque_disintegration μ X plaque π hπ hπW ν κ' hκW' hdis']

end Unique

/-! ## Geometric distortion bound for the Jacobian cocycle -/

theorem summable_abs_tsum_le_of_geom {f : ℕ → ℝ} {K ζ D : ℝ} (hζ : 0 < ζ)
    (hf : ∀ n : ℕ, |f n| ≤ K * Real.exp (-ζ * n) * D) :
    Summable f ∧ |∑' n, f n| ≤ K * D / (1 - Real.exp (-ζ)) := by
  set q := Real.exp (-ζ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by simpa [q] using Real.exp_lt_exp.2 (show -ζ < 0 by linarith)
  have hexp : ∀ n : ℕ, Real.exp (-ζ * n) = q ^ n := by
    intro n; rw [← Real.exp_nat_mul]; ring_nf
  have hg : Summable fun n : ℕ => K * D * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hb : ∀ n, ‖f n‖ ≤ K * D * q ^ n := by
    intro n; rw [Real.norm_eq_abs, ← hexp]; linarith [hf n, show K * Real.exp (-ζ * n) * D =
      K * D * Real.exp (-ζ * n) by ring]
  have hs : Summable f := Summable.of_norm_bounded hg hb
  refine ⟨hs, ?_⟩
  calc |∑' n, f n| = ‖∑' n, f n‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, K * D * q ^ n := tsum_of_norm_bounded hg.hasSum hb
    _ = K * D / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
