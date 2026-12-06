import RenormalisationCLT.Pesin.PlaqueDisintegration
import RenormalisationCLT.Pesin.Unstable.LeafMetric
import RenormalisationCLT.Pesin.UnstableHolonomyPartitionGlue

/-! Subordination and conditional measures on a countable compact plaque cover. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {β : ℝ}

/-- Intersecting an intrinsic neighborhood with an ambient open neighborhood
of the same point retains an intrinsic neighborhood. -/
theorem ImmersedLeaf.isIntrinsicNhd_inter_open (L : ImmersedLeaf I M β)
    {S U : Set M} (hS : L.IsIntrinsicNhd S) (hU : IsOpen U) (hy : L.center ∈ U) :
    L.IsIntrinsicNhd (S ∩ U) := by
  obtain ⟨r, hr, hBall⟩ := hS
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU L.center hy
  refine ⟨min r s, lt_min hr hs, fun x hx => ⟨hBall (L.ball_mono (min_le_left _ _) hx), ?_⟩⟩
  obtain ⟨a, ha, rfl⟩ := hx
  apply hsU
  have hDist : ENNReal.ofReal (dist (L.param 0) (L.param a)) < ENNReal.ofReal s :=
    ((L.ofReal_dist_param_le 0 a).trans_lt ha).trans_le
      (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  exact mem_ball.mpr (by rw [dist_comm]; exact (ENNReal.ofReal_lt_ofReal_iff hs).mp hDist)

variable [MeasurableSpace M] [BorelSpace M]

/-- Restrict each local partition to the points assigned to its compact
family. Removing the earlier compact families is an open restriction, so
the local intrinsic neighborhoods still give a subordinate partition. -/
theorem MeasurablePartition.isSubordinate_of_disjointed_compact_cover
    (T : M ≃ₜ M) (μ : Measure M) (L : M → ImmersedLeaf I M β) (K : ℕ → Set M)
    (hK : ∀ n, IsCompact (K n)) (hCover : ∀ᵐ x ∂μ, x ∈ ⋃ n, K n)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T x (L x))
    (P : MeasurablePartition M) (P₀ : ℕ → MeasurablePartition M)
    (hAtom : ∀ n, ∀ x ∈ disjointed K n, P.atom x = disjointed K n ∩ (P₀ n).atom x)
    (hLocal : ∀ n, ∀ᵐ x ∂μ.restrict (K n), (K n ∩ (P₀ n).atom x) ⊆ globalUnstable T x ∧
      (L x).IsIntrinsicNhd (K n ∩ (P₀ n).atom x)) : IsSubordinate I T μ L P := by
  have hEach : ∀ᵐ x ∂μ, ∀ n, x ∈ K n → (K n ∩ (P₀ n).atom x) ⊆ globalUnstable T x ∧
      (L x).IsIntrinsicNhd (K n ∩ (P₀ n).atom x) :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' (hK n).measurableSet).mp (hLocal n)
  filter_upwards [hCover, hL, hEach] with x hx hLeaf hLocal'
  have hx' : x ∈ ⋃ n, disjointed K n := by rwa [iUnion_disjointed]
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
  have hxK := disjointed_subset K n hn
  let U := ⋂ j < n, (K j)ᶜ
  have hU : IsOpen U := by
    change IsOpen (⋂ j ∈ Iio n, (K j)ᶜ)
    rw [← compl_iUnion₂]
    exact ((Set.finite_Iio n).isClosed_biUnion (fun j _ => (hK j).isClosed)).isOpen_compl
  have hxU : x ∈ U := by
    exact (disjointed_eq_inter_compl K n ▸ hn).2
  have hEq : P.atom x = (K n ∩ (P₀ n).atom x) ∩ U := by
    rw [hAtom n x hn, disjointed_eq_inter_compl]
    ext y
    simp only [U, mem_inter_iff, mem_iInter, mem_compl_iff]
    tauto
  obtain ⟨hLeafSub, hNhd⟩ := hLocal' n hxK
  rw [hEq]
  exact ⟨hLeaf, inter_subset_left.trans hLeafSub,
    (L x).isIntrinsicNhd_inter_open hNhd hU (by rwa [show (L x).center = x from hLeaf.1])⟩

/-- A countable compact plaque cover gives a subordinate partition with
absolutely continuous conditionals when each local measure is dominated by
a plaque product and its horizontal slices are dominated by leaf volume. -/
theorem MeasurablePartition.exists_subordinate_compact_plaque_partition_of_domination
    [StandardBorelSpace M] [Nonempty M]
    {A U : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, Nonempty (A n)]
    [∀ n, MeasurableSpace (U n)]
    (T : M ≃ₜ M) (μ : Measure M) [IsFiniteMeasure μ]
    (L : M → ImmersedLeaf I M β) (K : ℕ → Set M)
    (hK : ∀ n, IsCompact (K n)) (hCover : ∀ᵐ x ∂μ, x ∈ ⋃ n, K n)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T x (L x))
    (P₀ : ℕ → MeasurablePartition M)
    (hLocal : ∀ n, ∀ᵐ x ∂μ.restrict (K n), (K n ∩ (P₀ n).atom x) ⊆ globalUnstable T x ∧
      (L x).IsIntrinsicNhd (K n ∩ (P₀ n).atom x))
    (θ : ∀ n, Measure (A n)) (ν : ∀ n, Measure (U n))
    [∀ n, IsFiniteMeasure (θ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (φ : ∀ n, A n × U n → M) (hφ : ∀ n, Measurable (φ n))
    (key₀ : ∀ n, A n → ℕ → Bool) (hKey₀ : ∀ n, MeasurableEmbedding (key₀ n))
    (label : ∀ n, M → A n)
    (hLabel : ∀ n x, x ∈ K n → (P₀ n).index x = key₀ n (label n x))
    (hParamIndex : ∀ n a b, φ n (a, b) ∈ K n → (P₀ n).index (φ n (a, b)) = key₀ n a)
    (hDom : ∀ n, μ.restrict (K n) ≪ ((θ n).prod (ν n)).map (φ n))
    (hVolume : ∀ n, ∀ᵐ x ∂μ.restrict (K n),
      (ν n).map (fun b => φ n (label n x, b)) ≪ (L x).volume) :
    ∃ P, IsSubordinate I T μ L P ∧ ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume := by
  classical
  let S := disjointed K
  have hS (n : ℕ) : MeasurableSet (S n) := by
    change MeasurableSet (disjointed K n)
    rw [disjointed_eq_inter_compl]
    exact (hK n).measurableSet.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hK j).measurableSet.compl)
  obtain ⟨P, key, hKey, hTag, hEq⟩ :=
    exists_glued_indices S hS (disjoint_disjointed K) P₀
  refine ⟨P, isSubordinate_of_disjointed_compact_cover T μ L K hK hCover hL P P₀
      (fun n x hx => (hEq n x hx).2) hLocal, ?_⟩
  apply P.ae_condMeasure_of_countable_cover μ (fun n => range (key n))
    (fun n => (hKey n).measurableSet_range) (Q := fun x ρ => ρ ≪ (L x).volume)
  · filter_upwards [hCover] with x hx
    have hx' : x ∈ ⋃ n, S n := by
      change x ∈ ⋃ n, disjointed K n
      rwa [iUnion_disjointed]
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
    refine ⟨n, ?_⟩
    change x ∈ P.index ⁻¹' range (key n)
    rwa [hTag n]
  intro n
  rw [hTag n]
  let k := key n ∘ key₀ n
  have hk : MeasurableEmbedding k := (hKey n).comp (hKey₀ n)
  have hIndex (a : A n) (b : U n) (hx : φ n (a, b) ∈ S n) :
      P.index (φ n (a, b)) = k a := by
    rw [(hEq n _ hx).1, hParamIndex n a b (disjointed_subset K n hx)]
    rfl
  have hAC : μ.restrict (S n) ≪ μ.restrict (K n) :=
    (Measure.restrict_mono (disjointed_subset K n) le_rfl).absolutelyContinuous
  have hMem : ∀ᵐ x ∂μ.restrict (S n), x ∈ S n := ae_restrict_mem (hS n)
  filter_upwards [P.ae_condMeasure_absolutelyContinuous_of_map_prod (θ n) (ν n)
      (hφ n) hk (hS n) hIndex (hAC.trans (hDom n)) hMem, hAC.ae_le (hVolume n), hMem]
    with x hCond hVol hx
  have hLabel' : P.index x = k (label n x) := by
    rw [(hEq n x hx).1, hLabel n x (disjointed_subset K n hx)]
    rfl
  rw [hLabel', hk.leftInverse_invFun (label n x)] at hCond
  exact hCond.trans hVol

/-- Compact product plaque charts determine their local partitions by the
first coordinate of the measurable inverse. -/
theorem MeasurablePartition.exists_subordinate_of_compact_product_charts
    [StandardBorelSpace M] [Nonempty M]
    {A U : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (U n)]
    [∀ n, StandardBorelSpace (A n)] [∀ n, Nonempty (A n)] [∀ n, Nonempty (U n)]
    (T : M ≃ₜ M) (μ : Measure M) [IsFiniteMeasure μ] (L : M → ImmersedLeaf I M β)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T x (L x))
    (θ : ∀ n, Measure (A n)) (ν : ∀ n, Measure (U n))
    [∀ n, IsFiniteMeasure (θ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (φ : ∀ n, A n × U n → M) (hφ : ∀ n, MeasurableEmbedding (φ n))
    (hK : ∀ n, IsCompact (range (φ n))) (hCover : ∀ᵐ x ∂μ, x ∈ ⋃ n, range (φ n))
    (hDom : ∀ n, μ.restrict (range (φ n)) ≪ ((θ n).prod (ν n)).map (φ n))
    (hLocal : ∀ n, ∀ᵐ x ∂μ.restrict (range (φ n)), ∀ a b, φ n (a, b) = x →
      range (fun u => φ n (a, u)) ⊆ globalUnstable T x ∧
      (L x).IsIntrinsicNhd (range (fun u => φ n (a, u))) ∧
      (ν n).map (fun u => φ n (a, u)) ≪ (L x).volume) :
    ∃ P, IsSubordinate I T μ L P ∧ ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume := by
  let label (n : ℕ) (x : M) : A n := ((hφ n).invFun x).1
  have hLabel (n : ℕ) : Measurable (label n) := measurable_fst.comp (hφ n).measurable_invFun
  let P₀ (n : ℕ) : MeasurablePartition M := ofIndex (hLabel n)
  let key (n : ℕ) := MeasurableSpace.mapNatBool (A n)
  have hKey (n : ℕ) : MeasurableEmbedding (key n) :=
    (MeasurableSpace.measurable_mapNatBool (A n)).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool (A n))
  have hParam (n : ℕ) (a : A n) (b : U n) : label n (φ n (a, b)) = a := by
    simp only [label, (hφ n).leftInverse_invFun (a, b)]
  have hAtom (n : ℕ) (x : M) :
      range (φ n) ∩ (P₀ n).atom x = range (fun u => φ n (label n x, u)) := by
    rw [show (P₀ n).atom x = label n ⁻¹' {label n x} from atom_ofIndex (hLabel n) x]
    ext y
    constructor
    · rintro ⟨⟨⟨a, b⟩, rfl⟩, hy⟩
      change label n (φ n (a, b)) = label n x at hy
      rw [hParam] at hy
      exact ⟨b, hy ▸ rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨mem_range_self _, hParam n _ _⟩
  have hLocal' (n : ℕ) : ∀ᵐ x ∂μ.restrict (range (φ n)),
      range (fun u => φ n (label n x, u)) ⊆ globalUnstable T x ∧
      (L x).IsIntrinsicNhd (range (fun u => φ n (label n x, u))) ∧
      (ν n).map (fun u => φ n (label n x, u)) ≪ (L x).volume := by
    filter_upwards [hLocal n, ae_restrict_mem (hK n).measurableSet] with x hx hIn
    obtain ⟨⟨a, b⟩, rfl⟩ := hIn
    rw [hParam]
    exact hx a b rfl
  refine exists_subordinate_compact_plaque_partition_of_domination T μ L
    (fun n => range (φ n)) hK hCover hL P₀ ?_ θ ν φ (fun n => (hφ n).measurable)
    key hKey label (fun n x _ => index_ofIndex (hLabel n) x) ?_ hDom ?_
  · intro n
    filter_upwards [hLocal' n] with x hx
    rw [hAtom]
    exact ⟨hx.1, hx.2.1⟩
  · intro n a b _
    rw [show (P₀ n).index (φ n (a, b)) = key n (label n (φ n (a, b))) from
      index_ofIndex (hLabel n) _, hParam]
  · intro n
    exact (hLocal' n).mono fun _ hx => hx.2.2

end RenormalisationCLT.Pesin
