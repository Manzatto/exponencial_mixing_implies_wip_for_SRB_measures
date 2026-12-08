import RenormalisationCLT.Section6Ident
import RenormalisationCLT.Section5ProdSum

/-! The manuscript's space of continuous paths starting at zero. -/

open MeasureTheory Filter Topology Set
open scoped NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

/-- The space `𝒞₀⁰` with the uniform metric. -/
abbrev ZeroStartPath := {w : PathSpace // w 0 = 0}

/-- **Lemma 2.3.** The dyadic increments determine a probability on paths starting at zero. -/
theorem eq_of_zeroStart_dyadicIncrements (P Q : ProbabilityMeasure ZeroStartPath)
    (h : ∀ r : ℕ, (P : Measure ZeroStartPath).map (fun w => dyadicIncrements r w.val) =
      (Q : Measure ZeroStartPath).map (fun w => dyadicIncrements r w.val)) : P = Q := by
  have hClosed : IsClosed {w : PathSpace | w 0 = 0} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  let val : ZeroStartPath → PathSpace := Subtype.val
  have hv : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hClosed.measurableSet
  have hZero (R : ProbabilityMeasure ZeroStartPath) :
      ∀ᵐ w ∂(R : Measure ZeroStartPath).map val, w 0 = 0 :=
    (ae_map_iff hv.measurable.aemeasurable hClosed.measurableSet).mpr
      (Eventually.of_forall fun w => w.property)
  apply ProbabilityMeasure.toMeasure_injective
  apply hv.map_injective
  apply Lemma_2_3
  intro r
  rw [ident_map_dyadicGrid_eq_cumsum r _ (hZero P), ident_map_dyadicGrid_eq_cumsum r _ (hZero Q),
    Measure.map_map (ident_measurable_dyadicIncrements r) hv.measurable,
    Measure.map_map (ident_measurable_dyadicIncrements r) hv.measurable]
  exact congrArg (fun R : Measure (Fin (2 ^ r) → ℝ) => R.map (ident_cumsum r)) (h r)

private def zeroStart (w : PathSpace) : ZeroStartPath :=
  ⟨w - ContinuousMap.const _ (w 0), by simp⟩

private theorem zeroStart_lipschitz : LipschitzWith 2 zeroStart := by
  refine LipschitzWith.of_dist_le_mul fun w v => ?_
  change dist (zeroStart w).val (zeroStart v).val ≤ (2 : ℝ≥0) * dist w v
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist (w t - w 0) (v t - v 0) ≤ (2 : ℝ≥0) * dist w v
  have ht := ContinuousMap.dist_apply_le_dist (f := w) (g := v) t
  have h0 := ContinuousMap.dist_apply_le_dist (f := w) (g := v) 0
  simp only [Real.dist_eq, NNReal.coe_ofNat] at ht h0 ⊢
  rw [show w t - w 0 - (v t - v 0) = (w t - v t) + (v 0 - w 0) by ring]
  calc
    _ ≤ |w t - v t| + |v 0 - w 0| := abs_add_le _ _
    _ ≤ 2 * dist w v := by
      rw [abs_sub_comm (v 0) (w 0)]
      linarith only [ht, h0]

private theorem zeroStart_val_of_zero {w : PathSpace} (hw : w 0 = 0) :
    (zeroStart w).val = w := by simp [zeroStart, hw]

/-- The polygonal interpolation viewed in the space of paths starting at zero. -/
def polygonalZeroStart {M : Type*} (T : M → M) (f : M → ℝ) (n : ℕ) (x : M) : ZeroStartPath :=
  ⟨polygonal T f n x, polygonal_zero T f n x⟩

private theorem zeroStart_polygonal {M : Type*} (T : M → M) (f : M → ℝ) (n : ℕ) (x : M) :
    zeroStart (polygonal T f n x) = polygonalZeroStart T f n x :=
  Subtype.ext (zeroStart_val_of_zero (polygonal_zero T f n x))

private theorem map_law_of_measurable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    (law μ f).map g = law μ (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- The law of a scaled Brownian motion on the zero-start path space. -/
def IsBrownianLawZeroStart (s : ℝ) (P : Measure ZeroStartPath) : Prop :=
  IsBrownianLaw s (P.map Subtype.val)

theorem wip_zeroStart_iff_of_scale (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ] (f : M → ℝ)
    (hT : Continuous T) (hf : Continuous f) (s : ℝ) :
    (∃ Q : ProbabilityMeasure ZeroStartPath,
      IsBrownianLawZeroStart s (Q : Measure ZeroStartPath) ∧
      Tendsto (fun n : ℕ => law μ (polygonalZeroStart T f n)) atTop (𝓝 Q)) ↔
    (∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw s (P : Measure PathSpace) ∧
      Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 P)) := by
  have hZeroStart := zeroStart_lipschitz.continuous
  have hVal : Continuous (Subtype.val : ZeroStartPath → PathSpace) := continuous_subtype_val
  have hPoly (n : ℕ) := continuous_polygonal T f hT hf n
  have hPolyZero (n : ℕ) : Continuous (polygonalZeroStart T f n) := by
    simpa only [Function.comp_def, zeroStart_polygonal] using hZeroStart.comp (hPoly n)
  constructor
  · rintro ⟨Q, hQ, hConv⟩
    refine ⟨Q.map Subtype.val, hQ, ?_⟩
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hConv hVal).congr fun n => ?_
    exact map_law_of_measurable μ (hPolyZero n).measurable hVal.measurable
  · rintro ⟨P, hP, hConv⟩
    refine ⟨P.map zeroStart, ?_, ?_⟩
    · unfold IsBrownianLawZeroStart
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hVal.measurable hZeroStart.measurable]
      have hId : (Subtype.val ∘ zeroStart) =ᵐ[(P : Measure PathSpace)] id :=
        (ident_ae_zero_of_isBrownianLaw hP).mono fun _ hw => zeroStart_val_of_zero hw
      rw [Measure.map_congr hId, Measure.map_id]
      exact hP
    · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hConv hZeroStart).congr
        fun n => ?_
      simpa only [Function.comp_def, zeroStart_polygonal] using
        map_law_of_measurable μ (hPoly n).measurable hZeroStart.measurable

theorem wip_zeroStart_iff (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ] (f : M → ℝ)
    (hT : Continuous T) (hf : Continuous f) :
    (∃ Q : ProbabilityMeasure ZeroStartPath,
      IsBrownianLawZeroStart (Real.sqrt (greenKubo T μ f)) (Q : Measure ZeroStartPath) ∧
      Tendsto (fun n : ℕ => law μ (polygonalZeroStart T f n)) atTop (𝓝 Q)) ↔
    (∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (P : Measure PathSpace) ∧
      Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 P)) :=
  wip_zeroStart_iff_of_scale T μ f hT hf _

private theorem dBLProdSum_map_le_two {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [OpensMeasurableSpace (Y × Y)]
    {g : X → Y} (hg : LipschitzWith 2 g) (P Q : Measure (X × X))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dBLProdSum (P.map (Prod.map g g)) (Q.map (Prod.map g g)) ≤ 2 * dBLProdSum P Q := by
  have hmap : Measurable (Prod.map g g) := hg.continuous.measurable.prodMap hg.continuous.measurable
  let : Nonempty (BLProdSumNormOne Y Y) := ⟨⟨0, 0, by simp, by simp⟩⟩
  have hBound : BddAbove (range fun F : BLProdSumNormOne X X =>
      |∫ z, (F : X × X → ℝ) z ∂P - ∫ z, (F : X × X → ℝ) z ∂Q|) := by
    refine ⟨P.real univ + Q.real univ, ?_⟩
    rintro _ ⟨⟨F, L, hNorm, _⟩, rfl⟩
    have hF (x : X × X) : ‖F x‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right L.coe_nonneg).trans (hNorm x)
    simpa only [one_mul, Real.norm_eq_abs] using
      (norm_sub_le (∫ x, F x ∂P) (∫ x, F x ∂Q)).trans
        (add_le_add (norm_integral_le_of_norm_le_const (Eventually.of_forall hF))
          (norm_integral_le_of_norm_le_const (Eventually.of_forall hF)))
  refine ciSup_le fun ⟨F, L, hNorm, hLip⟩ => ?_
  let G (z : X × X) := F (Prod.map g g z) / 2
  have hG : G ∈ BLProdSumNormOne X X := by
    refine ⟨L, fun z => ?_, fun z z' => ?_⟩
    · dsimp [G]
      rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      linarith [hNorm (Prod.map g g z), abs_nonneg (F (Prod.map g g z))]
    · dsimp [G]
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)),
        div_le_iff₀ (by norm_num : 0 < (2 : ℝ))]
      refine (hLip (Prod.map g g z) (Prod.map g g z')).trans ?_
      have hd := add_le_add (hg.dist_le_mul z.1 z'.1) (hg.dist_le_mul z.2 z'.2)
      exact (mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_eq (by push_cast; ring)
  have hF : Continuous F := (LipschitzWith.of_dist_le_mul (K := 2 * L) fun a b => by
    rw [Real.dist_eq, Prod.dist_eq]
    have hd := add_le_add (le_max_left (dist a.1 b.1) (dist a.2 b.2))
      (le_max_right (dist a.1 b.1) (dist a.2 b.2))
    exact (hLip a b).trans ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_eq (by push_cast; ring))
    ).continuous
  rw [integral_map hmap.aemeasurable hF.aestronglyMeasurable,
    integral_map hmap.aemeasurable hF.aestronglyMeasurable]
  have h := le_ciSup hBound ⟨G, hG⟩
  change |∫ z, G z ∂P - ∫ z, G z ∂Q| ≤ dBLProdSum P Q at h
  simp only [G, integral_div, ← sub_div, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at h
  linarith only [h]

/-- Asymptotic independence in the manuscript's path space is equivalent to
asymptotic independence in the ambient continuous path space. -/
theorem asymptoticIndependence_zeroStart_iff [BorelSpace M] (T : M ≃ₜ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (f : M → ℝ) (hf : Continuous f) :
    let W := polygonalZeroStart T f
    let V := polygonal T f
    (Tendsto (fun m : ℕ => dBLProdSum (μ.map fun x => (W m (T.symm^[m] x), W m x))
      ((μ.map (W m)).prod (μ.map (W m)))) atTop (𝓝 0)) ↔
    (Tendsto (fun m : ℕ => dBLProdSum (μ.map fun x => (V m (T.symm^[m] x), V m x))
      ((μ.map (V m)).prod (μ.map (V m)))) atTop (𝓝 0)) := by
  intro W V
  let P (m : ℕ) := μ.map (fun x => (V m (T.symm^[m] x), V m x))
  let Q (m : ℕ) := (μ.map (V m)).prod (μ.map (V m))
  let P₀ (m : ℕ) := μ.map (fun x => (W m (T.symm^[m] x), W m x))
  let Q₀ (m : ℕ) := (μ.map (W m)).prod (μ.map (W m))
  have hR := zeroStart_lipschitz.continuous.measurable
  have hVal : LipschitzWith 2 (Subtype.val : ZeroStartPath → PathSpace) := by
    refine LipschitzWith.of_dist_le_mul fun w v => ?_
    change dist w.val v.val ≤ 2 * dist w.val v.val
    linarith only [dist_nonneg (x := w.val) (y := v.val)]
  have hI := hVal.continuous.measurable
  have hV (m : ℕ) : Measurable (V m) := (continuous_polygonal T f T.continuous hf m).measurable
  have hW (m : ℕ) : Measurable (W m) := by
    simpa only [W, V, Function.comp_def, zeroStart_polygonal] using hR.comp (hV m)
  have hT (m : ℕ) := T.symm.continuous.measurable.iterate m
  have hPair (m : ℕ) : Measurable (fun x => (V m (T.symm^[m] x), V m x)) :=
    ((hV m).comp (hT m)).prodMk (hV m)
  have hPair₀ (m : ℕ) : Measurable (fun x => (W m (T.symm^[m] x), W m x)) :=
    ((hW m).comp (hT m)).prodMk (hW m)
  have hP₀ (m : ℕ) : (P m).map (Prod.map zeroStart zeroStart) = P₀ m := by
    dsimp only [P, P₀]
    rw [Measure.map_map (hR.prodMap hR) (hPair m)]
    simp only [V, W, Function.comp_def, Prod.map_apply, zeroStart_polygonal]
  have hQ₀ (m : ℕ) : (Q m).map (Prod.map zeroStart zeroStart) = Q₀ m := by
    dsimp only [Q, Q₀]
    rw [← Measure.map_prod_map _ _ hR hR, Measure.map_map hR (hV m)]
    simp only [V, W, Function.comp_def, zeroStart_polygonal]
  have hP (m : ℕ) : (P₀ m).map (Prod.map Subtype.val Subtype.val) = P m := by
    dsimp only [P₀, P]
    rw [Measure.map_map (hI.prodMap hI) (hPair₀ m)]
    rfl
  have hQ (m : ℕ) : (Q₀ m).map (Prod.map Subtype.val Subtype.val) = Q m := by
    dsimp only [Q₀, Q]
    rw [← Measure.map_prod_map _ _ hI hI, Measure.map_map hI (hW m)]
    rfl
  change Tendsto (fun m => dBLProdSum (P₀ m) (Q₀ m)) atTop (𝓝 0) ↔
    Tendsto (fun m => dBLProdSum (P m) (Q m)) atTop (𝓝 0)
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul (2 : ℝ))
      (fun m => Real.iSup_nonneg fun _ => abs_nonneg _) (fun m => ?_)
    simpa only [hP m, hQ m] using dBLProdSum_map_le_two hVal (P₀ m) (Q₀ m)
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul (2 : ℝ))
      (fun m => Real.iSup_nonneg fun _ => abs_nonneg _) (fun m => ?_)
    simpa only [hP₀ m, hQ₀ m] using dBLProdSum_map_le_two zeroStart_lipschitz (P m) (Q m)

end RenormalisationCLT
