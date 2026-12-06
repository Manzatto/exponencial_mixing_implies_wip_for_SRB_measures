import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDisintegration
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesProduct

/-! The ambient SRB comparison in the product estimate for a good box. -/

open MeasureTheory ProbabilityTheory Filter Set Metric Topology
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem approxMul_div_common {c : ℝ} {x y : ℝ≥0∞} (h : ApproxMul c x y) (d : ℝ≥0∞) :
    ApproxMul c (x / d) (y / d) := by
  constructor
  · simpa only [div_eq_mul_inv, mul_assoc] using mul_le_mul_left h.1 d⁻¹
  · simpa only [div_eq_mul_inv, mul_assoc] using mul_le_mul_left h.2 d⁻¹

private theorem approxMul_le_factor {c d : ℝ} {x y : ℝ≥0∞} (h : ApproxMul c x y) (hcd : c ≤ d) :
    ApproxMul d x y :=
  ⟨h.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcd) _),
    h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcd) _)⟩

/-- The same internal accuracy can be used for the five comparisons that
enter the SRB part of the product estimate. -/
theorem exists_srbProduct_accuracy {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, (1 + η) ^ 5 ≤ 1 + ε := by
  have hcont : ContinuousAt (fun η : ℝ => (1 + η) ^ 5) 0 :=
    (continuous_const.add continuous_id |>.pow 5).continuousAt
  have hnear : ∀ᶠ η : ℝ in 𝓝 0, (1 + η) ^ 5 < 1 + ε :=
    hcont.eventually_lt_const (by simpa using lt_add_of_pos_right (1 : ℝ) hε)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hnear
  have hη : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hη, (hs ?_).le⟩
  rw [mem_ball, Real.dist_eq, sub_zero]
  change |δ / 2| < δ
  rw [abs_of_pos hη]
  exact half_lt_self hδ

/-- A horizontal graph that stays in the vertical base on the whole closed
horizontal cube meets every vertical crossing graph at a unique point. -/
theorem existsUnique_hGraph_inter_vGraph_of_mapsTo_closure {du ds : ℕ}
    {c : Coord du ds} {ξ r : ℝ} (hξ : 0 < ξ) {g : Eu du → Eu ds} {v : Eu ds → Eu du}
    {k : ℝ≥0} (hk : k < 1) (hg : LipschitzOnWith k g (closure (chartCube c.1 ξ)))
    (hv : LipschitzWith 1 v)
    (hG : MapsTo g (closure (chartCube c.1 ξ)) (chartCube c.2 r))
    (hV : MapsTo v (chartCube c.2 r) (chartCube c.1 ξ)) :
    ∃! p, p ∈ hGraph c ξ g ∩ vGraph c r v := by
  let U := chartCube c.1 ξ
  let F := v ∘ g
  have hF : MapsTo F (closure U) (closure U) := fun _ ha => subset_closure (hV (hG ha))
  have hCon : ContractingWith k (hF.restrict F (closure U) (closure U)) := by
    refine ⟨hk, fun a b => ?_⟩
    change edist (v (g a)) (v (g b)) ≤ (k : ℝ≥0∞) * edist (a : Eu du) (b : Eu du)
    exact (hv (g a) (g b)).trans (by simpa only [ENNReal.coe_one, one_mul] using hg a.2 b.2)
  obtain ⟨a, ha, haF, _, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closure.isComplete hF hCon
    (subset_closure (mem_chartCube_self c.1 hξ)) (edist_ne_top _ _)
  have haU : a ∈ U := haF ▸ hV (hG ha)
  refine ⟨(a, g a), ⟨⟨haU, rfl⟩, ⟨hG ha, haF.symm⟩⟩, ?_⟩
  rintro ⟨b, b'⟩ ⟨hbH, hbV⟩
  have hbF : Function.IsFixedPt F b := by
    change v (g b) = b
    exact (congrArg v hbH.2).symm.trans hbV.2.symm
  let a' : closure U := ⟨a, ha⟩
  let b'' : closure U := ⟨b, subset_closure hbH.1⟩
  have hFixedA : Function.IsFixedPt (hF.restrict F (closure U) (closure U)) a' := Subtype.ext haF
  have hFixedB : Function.IsFixedPt (hF.restrict F (closure U) (closure U)) b'' := Subtype.ext hbF
  have he : b'' = a' := (hCon.eq_or_edist_eq_top_of_fixedPoints hFixedB hFixedA).resolve_right
    (edist_ne_top _ _)
  have hab : b = a := congrArg Subtype.val he
  exact Prod.ext hab (hbH.2.trans (congrArg g hab))

namespace BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}

/-- Read a Borel subset of a box in the box chart. -/
theorem measurableSet_in_boxChart {i : Fin B.N} {A : Set M}
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hA : MeasurableSet A) (hABox : A ⊆ B.box C ξ r i) :
    MeasurableSet ((C.chart (B.z i)).symm '' A) := by
  let e := C.chart (B.z i)
  have ht : A ⊆ e.target := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := hABox hw
    exact e.map_source (hSrc hp)
  have he : Measurable (fun p : e.source => e p) :=
    (continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable
  have hSet : e.symm '' A = (Subtype.val : e.source → Coord du ds) '' ((fun p : e.source => e p) ⁻¹' A) := by
    rw [e.symm_image_eq_source_inter_preimage ht]
    ext p
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨⟨p, hp⟩, h, rfl⟩
    · rintro ⟨p, h, rfl⟩
      exact ⟨p.property, h⟩
  rw [hSet]
  exact (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image.mpr (he hA)

omit [BorelSpace M] in
/-- Coverage and saturation by leaves are preserved when a box and its
leaves are read in the box chart. -/
theorem saturated_in_boxChart {i : Fin B.N} {A : Set M} {𝓛 : Set (Set M)}
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source) (hABox : A ⊆ B.box C ξ r i)
    (hLeafBox : ∀ L ∈ 𝓛, L ⊆ B.box C ξ r i) (hCover : A ⊆ ⋃₀ 𝓛)
    (hSat : ∀ L ∈ 𝓛, ∀ y ∈ L, ∀ z ∈ L, y ∈ A → z ∈ A) :
    let Ac := (C.chart (B.z i)).symm '' A
    let Ls := B.inChart C i 𝓛
    Ac ⊆ ⋃₀ Ls ∧ ∀ L ∈ Ls, ∀ p ∈ L, ∀ p' ∈ L, p ∈ Ac → p' ∈ Ac := by
  let e := C.chart (B.z i)
  have hTarget {z : M} (hz : z ∈ B.box C ξ r i) : z ∈ e.target := by
    obtain ⟨p, hp, rfl⟩ := hz
    exact e.map_source (hSrc hp)
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨L, hL, hwL⟩ := mem_sUnion.mp (hCover hw)
    exact mem_sUnion.mpr ⟨e.symm '' L, mem_image_of_mem _ hL, mem_image_of_mem _ hwL⟩
  · rintro _ ⟨L, hL, rfl⟩ _ ⟨w, hw, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨v, hv, he⟩
    have hvw := e.symm.injOn (hTarget (hABox hv)) (hTarget (hLeafBox L hL hw)) he
    exact mem_image_of_mem e.symm (hSat L hL w hw z hz (hvw ▸ hv))

/-- The SRB probability of a saturated set in the plaque union is comparable
to its conditional probability. The hypotheses supply normalized leaf
volume comparison, the geometric comparison to horizontal volumes, and
holonomy at the finer accuracy `η`. -/
theorem PlaqueDisintegration.approxMul_srbProduct
    (P : PlaqueDisintegration C B ξ r l τ)
    (hDisj : Pairwise (Function.onFun Disjoint (B.box C ξ r))) (i : Fin B.N)
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source) (hBox : MeasurableSet (B.box C ξ r i))
    {η ε : ℝ} (hη : 0 < η) (hBudget : (1 + η) ^ 5 ≤ 1 + ε)
    {A : Set M} (hA : MeasurableSet A) (hABox : A ⊆ B.box C ξ r i)
    {𝓛 : Set (Set M)} (hLeafBox : ∀ L ∈ 𝓛, L ⊆ B.box C ξ r i) (hCover : A ⊆ ⋃₀ 𝓛)
    (hSat : ∀ L ∈ 𝓛, ∀ y ∈ L, ∀ z ∈ L, y ∈ A → z ∈ A)
    (g : P.Ξ → Eu du → Eu ds) (hCont : ∀ w, P.boxIndex w = i → Continuous (g w))
    (hCross : ∀ w, P.boxIndex w = i → ∀ L ∈ B.inChart C i 𝓛,
      ∃ a ∈ chartCube (B.c i).1 ξ, (a, g w a) ∈ L)
    (hHol : ∀ w, P.boxIndex w = i → ∀ w', P.boxIndex w' = i →
      HolonomyJacClose (B.inChart C i 𝓛) η (B.c i) ξ (g w) (g w'))
    (hDensity : ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η) (P.kernel w A)
      (μH[(du : ℝ)] (A ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w))))
    (hGeometry : ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η)
      (μH[(du : ℝ)] (A ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w)))
      (volume {a | a ∈ chartCube (B.c i).1 ξ ∧ (a, g w a) ∈ (C.chart (B.z i)).symm '' A} /
        volume (chartCube (B.c i).1 ξ))) :
    ∀ᵐ w ∂P.quotient, P.boxIndex w = i →
      ApproxMul (1 + ε) (μ (A ∩ B.plaqueUnion C ξ r l τ i) / μ (B.plaqueUnion C ξ r l τ i)) (P.kernel w A) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsFiniteMeasure P.quotient := P.isFiniteMeasure_quotient
  let e := C.chart (B.z i)
  let Ls := B.inChart C i 𝓛
  let Ac := e.symm '' A
  let U := chartCube (B.c i).1 ξ
  let J := P.boxIndex ⁻¹' {i}
  let ν := P.quotient.restrict J
  let f (w : P.Ξ) := P.kernel w A
  let q (w : P.Ξ) := volume {a | a ∈ U ∧ (a, g w a) ∈ Ac} / volume U
  let k := 1 + η
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hJ : MeasurableSet J := P.measurable_boxIndex (measurableSet_singleton _)
  have hAc : MeasurableSet Ac := measurableSet_in_boxChart hSrc hA hABox
  obtain ⟨hCov, hSat'⟩ := saturated_in_boxChart hSrc hABox hLeafBox hCover hSat
  have hSame (w w' : P.Ξ) (hw : w ∈ J) (hw' : w' ∈ J) : ApproxMul k (q w) (q w') :=
    approxMul_div_common
      (approxMul_horizontal_sections_of_holonomy (hHol w hw w' hw') (hCont w hw)
        hAc hCov hSat' (hCross w hw) (hCross w' hw')) (volume U)
  have hLocal : ∀ᵐ w ∂ν, w ∈ J ∧ ApproxMul (k * k) (f w) (q w) := by
    have h := (ae_restrict_iff' hJ).mpr (hDensity.and hGeometry |>.mono fun _ ha hw =>
      (ha.1 hw).trans_factor hk hk (ha.2 hw))
    exact (ae_restrict_mem hJ).and h
  have hPairs : ∀ᵐ w ∂ν, ∀ᵐ w' ∂ν, ApproxMul (1 + ε) (f w) (f w') := by
    filter_upwards [hLocal] with w hw
    filter_upwards [hLocal] with w' hw'
    have h₁ := hw.2.trans_factor (mul_nonneg hk hk) hk (hSame w w' hw.1 hw'.1)
    have h₂ := h₁.trans_factor (mul_nonneg (mul_nonneg hk hk) hk) (mul_nonneg hk hk) ⟨hw'.2.2, hw'.2.1⟩
    apply approxMul_le_factor h₂
    exact (show (k * k * k) * (k * k) = (1 + η) ^ 5 by dsimp [k]; ring).trans_le hBudget
  have hN := P.measure_inter_plaqueUnion_eq_lintegral hDisj i hA hABox
  have hMass : ν univ = μ (B.plaqueUnion C ξ r l τ i) := by
    change P.quotient.restrict J univ = _
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact P.quotient_boxIndex_eq hDisj i hBox
  apply (ae_restrict_iff' hJ).mp
  rw [hN, ← hMass]
  change ∀ᵐ w ∂ν, ApproxMul (1 + ε) ((∫⁻ a, f a ∂ν) / ν univ) (f w)
  by_cases hν : ν univ = 0
  · have he : ν = 0 := Measure.measure_univ_eq_zero.mp hν
    rw [he]
    simp
  · exact approxMul_normalized_lintegral_of_ae_pairs ν hν hPairs

/-- Fubini compares the normalized volume in the coordinate rectangle to
the normalized section of a horizontal graph by averaging its holonomy
with each flat horizontal slice. -/
theorem approxMul_normalized_coordinateVolume_of_holonomy {c : Coord du ds} {ξ r η : ℝ}
    (hr : 0 < r) {A : Set (Coord du ds)} (hA : MeasurableSet A) (hBox : A ⊆ boxSet c ξ r)
    {𝓛 : Set (Set (Coord du ds))} (hCover : A ⊆ ⋃₀ 𝓛)
    (hSat : ∀ L ∈ 𝓛, ∀ p ∈ L, ∀ q ∈ L, p ∈ A → q ∈ A)
    {g : Eu du → Eu ds} (hg : Continuous g)
    (hCross : ∀ L ∈ 𝓛, ∃ a ∈ chartCube c.1 ξ, (a, g a) ∈ L)
    (hCrossFlat : ∀ b ∈ chartCube c.2 r, ∀ L ∈ 𝓛, ∃ a ∈ chartCube c.1 ξ, (a, b) ∈ L)
    (hHol : ∀ b ∈ chartCube c.2 r, HolonomyJacClose 𝓛 η c ξ g (fun _ => b)) :
    ApproxMul (1 + η)
      (((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) A /
        ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) (boxSet c ξ r))
      (volume {a | a ∈ chartCube c.1 ξ ∧ (a, g a) ∈ A} / volume (chartCube c.1 ξ)) := by
  let U := chartCube c.1 ξ
  let V := chartCube c.2 r
  let mU : Measure (Eu du) := volume.restrict U
  let mV : Measure (Eu ds) := volume.restrict V
  have hVU : mV univ = volume V := Measure.restrict_apply_univ V
  have hUUniv : mU univ = volume U := Measure.restrict_apply_univ U
  have hVFinite : mV univ < ∞ := by
    rw [hVU]
    exact (measure_mono (chartCube_subset_ball c.2 hr)).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure mV := ⟨hVFinite⟩
  have hVPos : mV univ ≠ 0 := by
    rw [hVU]
    exact ((isOpen_chartCube _ _).measure_pos volume ⟨c.2, mem_chartCube_self _ hr⟩).ne'
  have hSection (b : Eu ds) : mU ((fun a => (a, b)) ⁻¹' A) = volume {a | a ∈ U ∧ (a, b) ∈ A} := by
    rw [Measure.restrict_apply (measurable_prodMk_right hA)]
    congr 1
    ext a
    exact and_comm
  have hCrossSec : ∀ᵐ b ∂mV,
      ApproxMul (1 + η) (volume {a | a ∈ U ∧ (a, g a) ∈ A}) (mU ((fun a => (a, b)) ⁻¹' A)) :=
    (ae_restrict_mem (isOpen_chartCube _ _).measurableSet).mono fun b hb => by
      rw [hSection]
      exact approxMul_horizontal_sections_of_holonomy (hHol b hb) hg hA hCover hSat hCross (hCrossFlat b hb)
  have hAverage := approxMul_div_common
    (approxMul_normalized_lintegral_of_ae mV hVPos hCrossSec) (mU univ)
  have hNum : (mU.prod mV) A = ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) A := by
    rw [Measure.prod_restrict, Measure.restrict_apply hA, inter_eq_left.mpr (show A ⊆ U ×ˢ V from hBox)]
  have hDen : mV univ * mU univ =
      ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) (boxSet c ξ r) := by
    rw [hVU, hUUniv, boxSet, Measure.prod_prod, mul_comm]
  have hDivide (x : ℝ≥0∞) : x / mV univ / mU univ = x / (mV univ * mU univ) := by
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hVPos) (Or.inl hVFinite.ne), mul_assoc]
  rw [← Measure.prod_apply_symm hA, hNum, hDivide, hDen, hUUniv] at hAverage
  exact hAverage

/-- The ambient Riemannian probability is compared to each unstable
conditional through coordinate volume, Fubini, and normalized leaf volume.
The geometric input compares normalized ambient volume with the normalized
product volume in the box chart. -/
theorem PlaqueDisintegration.approxMul_ambientProduct
    (P : PlaqueDisintegration C B ξ r l τ) (i : Fin B.N)
    (hr : 0 < r) (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    {η ε : ℝ} (hη : 0 < η) (hBudget : (1 + η) ^ 5 ≤ 1 + ε)
    {A : Set M} (hA : MeasurableSet A) (hABox : A ⊆ B.box C ξ r i)
    {𝓛 : Set (Set M)} (hLeafBox : ∀ L ∈ 𝓛, L ⊆ B.box C ξ r i) (hCover : A ⊆ ⋃₀ 𝓛)
    (hSat : ∀ L ∈ 𝓛, ∀ y ∈ L, ∀ z ∈ L, y ∈ A → z ∈ A)
    (g : P.Ξ → Eu du → Eu ds) (hCont : ∀ w, P.boxIndex w = i → Continuous (g w))
    (hCross : ∀ w, P.boxIndex w = i → ∀ L ∈ B.inChart C i 𝓛,
      ∃ a ∈ chartCube (B.c i).1 ξ, (a, g w a) ∈ L)
    (hCrossFlat : ∀ b ∈ chartCube (B.c i).2 r, ∀ L ∈ B.inChart C i 𝓛,
      ∃ a ∈ chartCube (B.c i).1 ξ, (a, b) ∈ L)
    (hHol : ∀ w, P.boxIndex w = i → ∀ b ∈ chartCube (B.c i).2 r,
      HolonomyJacClose (B.inChart C i 𝓛) η (B.c i) ξ (g w) (fun _ => b))
    (hDensity : ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η) (P.kernel w A)
      (μH[(du : ℝ)] (A ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w))))
    (hGeometry : ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η)
      (μH[(du : ℝ)] (A ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w)))
      (volume {a | a ∈ chartCube (B.c i).1 ξ ∧ (a, g w a) ∈ (C.chart (B.z i)).symm '' A} /
        volume (chartCube (B.c i).1 ξ)))
    {d : ℕ} (hAmbient : ApproxMul (1 + η) (μH[(d : ℝ)] A / μH[(d : ℝ)] (B.box C ξ r i))
      (((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) ((C.chart (B.z i)).symm '' A) /
        ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) (B.hat ξ r i))) :
    ∀ᵐ w ∂P.quotient, P.boxIndex w = i →
      ApproxMul (1 + ε) (μH[(d : ℝ)] A / μH[(d : ℝ)] (B.box C ξ r i)) (P.kernel w A) := by
  let e := C.chart (B.z i)
  let Ac := e.symm '' A
  let k := 1 + η
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hk₀ := zero_le_one.trans hk
  have hAc : MeasurableSet Ac := measurableSet_in_boxChart hSrc hA hABox
  have hAcBox : Ac ⊆ boxSet (B.c i) ξ r := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hABox hw
    rwa [e.left_inv (hSrc hp)]
  obtain ⟨hCov, hSat'⟩ := saturated_in_boxChart hSrc hABox hLeafBox hCover hSat
  filter_upwards [hDensity, hGeometry] with w hd hg hw
  have hFlat := approxMul_normalized_coordinateVolume_of_holonomy hr hAc hAcBox
    hCov hSat' (hCont w hw) (hCross w hw) hCrossFlat (hHol w hw)
  have hA' := hAmbient.trans_factor hk₀ hk₀ hFlat
  have hB := (hd hw).trans_factor hk₀ hk₀ (hg hw)
  have h := hA'.trans_factor (mul_nonneg hk₀ hk₀) (mul_nonneg hk₀ hk₀) ⟨hB.2, hB.1⟩
  apply approxMul_le_factor h
  exact ((show (k * k) * (k * k) = k ^ 4 by ring).trans_le
    (pow_le_pow_right₀ hk (by decide : (4 : ℕ) ≤ 5))).trans hBudget

end BoxFamily

end RenormalisationCLT.Pesin.Maldonado
