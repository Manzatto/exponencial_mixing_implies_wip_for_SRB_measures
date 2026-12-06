import RenormalisationCLT.Pesin.Maldonado.Basic

open Set MeasureTheory Filter
open scoped ENNReal

namespace RenormalisationCLT.Pesin.Maldonado

/-- Successive comparisons multiply their relative error factors. -/
theorem ApproxMul.trans_factor {A B : ℝ} {x y z : ℝ≥0∞} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hxy : ApproxMul A x y) (hyz : ApproxMul B y z) :
    ApproxMul (A * B) x z := by
  constructor
  · calc
      x ≤ ENNReal.ofReal A * y := hxy.1
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B * z) := mul_le_mul_right hyz.1 _
      _ = ENNReal.ofReal (A * B) * z := by rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
  · calc
      z ≤ ENNReal.ofReal B * y := hyz.2
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal A * x) := mul_le_mul_right hxy.2 _
      _ = ENNReal.ofReal (A * B) * x := by rw [← mul_assoc, ← ENNReal.ofReal_mul hB, mul_comm B A]

/-- Averaging section masses preserves their comparison to a common value. -/
theorem approxMul_normalized_lintegral_of_ae {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (hν : ν univ ≠ 0) {A : ℝ} {f : X → ℝ≥0∞} {z : ℝ≥0∞}
    (h : ∀ᵐ y ∂ν, ApproxMul A z (f y)) :
    ApproxMul A ((∫⁻ y, f y ∂ν) / ν univ) z := by
  constructor
  · apply ENNReal.div_le_of_le_mul
    rw [← lintegral_const]
    exact lintegral_mono_ae (h.mono fun _ hy => hy.2)
  · rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hν) (Or.inl (measure_ne_top ν _)),
      ← lintegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (h.mono fun _ hy => hy.1)

/-- If sections of a measurable saturated set have comparable mass in almost
every pair of conditionals, their normalized average is comparable to almost
every conditional with the same factor. -/
theorem approxMul_normalized_lintegral_of_ae_pairs {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (hν : ν univ ≠ 0) {A : ℝ} {f : X → ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ApproxMul A (f x) (f y)) :
    ∀ᵐ x ∂ν, ApproxMul A ((∫⁻ y, f y ∂ν) / ν univ) (f x) := by
  exact h.mono fun _ hx => approxMul_normalized_lintegral_of_ae ν hν hx

/-- Fubini transfers a uniform comparison of horizontal slices to the
normalized product reference measure of the box. -/
theorem approxMul_normalized_prod_of_ae_sections {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (ν : Measure X) [IsFiniteMeasure ν] (hν : ν univ ≠ 0)
    (θ : Measure Y) [SFinite θ] {S : Set (X × Y)} (hS : MeasurableSet S)
    {A : ℝ} {z : ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, ApproxMul A z (θ (Prod.mk x ⁻¹' S))) :
    ApproxMul A ((ν.prod θ) S / ν univ) z := by
  rw [Measure.prod_apply hS]
  exact approxMul_normalized_lintegral_of_ae ν hν h

/-- Matching a saturated set by the holonomy identifies its two horizontal
sections. The resulting estimate applies to both unstable plaques and flat slices. -/
theorem approxMul_horizontal_sections_of_holonomy {du ds : ℕ} {𝓛 : Set (Set (Coord du ds))}
    {ε ξ : ℝ} {c : Coord du ds} {h₁ h₂ : Eu du → Eu ds}
    (hHol : HolonomyJacClose 𝓛 ε c ξ h₁ h₂)
    (hh₁ : Continuous h₁) {A : Set (Coord du ds)} (hA : MeasurableSet A) (hCover : A ⊆ ⋃₀ 𝓛)
    (hSat : ∀ L ∈ 𝓛, ∀ p ∈ L, ∀ q ∈ L, p ∈ A → q ∈ A)
    (hCross₁ : ∀ L ∈ 𝓛, ∃ a ∈ chartCube c.1 ξ, (a, h₁ a) ∈ L)
    (hCross₂ : ∀ L ∈ 𝓛, ∃ a ∈ chartCube c.1 ξ, (a, h₂ a) ∈ L) :
    ApproxMul (1 + ε) (volume {a | a ∈ chartCube c.1 ξ ∧ (a, h₁ a) ∈ A})
      (volume {a | a ∈ chartCube c.1 ξ ∧ (a, h₂ a) ∈ A}) := by
  let D : Set (Eu du) := {a | a ∈ chartCube c.1 ξ ∧ (a, h₁ a) ∈ A}
  have hD : MeasurableSet D := (isOpen_chartCube _ _).measurableSet.inter
    ((continuous_id.prodMk hh₁).measurable hA)
  have hReach : ∀ a ∈ D, ∃ L ∈ 𝓛, (a, h₁ a) ∈ L ∧
      ∃ a' ∈ chartCube c.1 ξ, (a', h₂ a') ∈ L := by
    intro a ha
    obtain ⟨L, hL, haL⟩ := mem_sUnion.mp (hCover ha.2)
    exact ⟨L, hL, haL, hCross₂ L hL⟩
  let D' : Set (Eu du) := {a' | a' ∈ chartCube c.1 ξ ∧
    ∃ a ∈ D, ∃ L ∈ 𝓛, (a, h₁ a) ∈ L ∧ (a', h₂ a') ∈ L}
  have hEq : D' = {a | a ∈ chartCube c.1 ξ ∧ (a, h₂ a) ∈ A} := by
    ext a'
    constructor
    · rintro ⟨ha', a, ha, L, hL, h₁L, h₂L⟩
      exact ⟨ha', hSat L hL _ h₁L _ h₂L ha.2⟩
    · rintro ⟨ha', h₂A⟩
      obtain ⟨L, hL, h₂L⟩ := mem_sUnion.mp (hCover h₂A)
      obtain ⟨a, ha, h₁L⟩ := hCross₁ L hL
      exact ⟨ha', a, ⟨ha, hSat L hL _ h₂L _ h₁L h₂A⟩, L, hL, h₁L, h₂L⟩
  rw [← hEq]
  exact hHol D hD (fun _ ha => ha.1) hReach

/-- Passing from the regular points of a box to a compact set of centers
costs at most one additional relative error. -/
theorem exists_compact_centers_of_small_loss {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    {Q G : Set X} (hG : MeasurableSet G) {e : ℝ≥0∞} (he : e ≠ 0) (hQ : μ Q ≠ 0)
    (hLoss : μ (Q \ G) ≤ e * μ Q) :
    ∃ K ⊆ G, IsCompact K ∧ μ (Q \ K) ≤ (e + e) * μ Q := by
  obtain ⟨K, hKG, hK, hLK⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top μ G) (mul_ne_zero he hQ)
  refine ⟨K, hKG, hK, ?_⟩
  have hSub : Q \ K ⊆ (Q \ G) ∪ (G \ K) := by
    intro x hx
    by_cases h : x ∈ G
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  calc
    _ ≤ μ (Q \ G) + μ (G \ K) := (measure_mono hSub).trans (measure_union_le _ _)
    _ ≤ e * μ Q + e * μ Q := add_le_add hLoss hLK.le
    _ = _ := (add_mul e e (μ Q)).symm

end RenormalisationCLT.Pesin.Maldonado
