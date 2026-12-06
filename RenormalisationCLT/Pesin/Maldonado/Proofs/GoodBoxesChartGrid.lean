import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesGridCollars
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesCoarseCharts

open Set Metric MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {lam δ : ℝ} {du ds : ℕ}

/-- Run the shifting and pruning in one collared Lyapunov chart. Every
retained rectangle has definite mass and a center in the prescribed
regular set. The estimate measures the whole boundary band in the ambient
measure, and charges pruning to the regular-set complement in the atom. -/
theorem exists_chart_grid (C : LyapunovCharts T μ lam δ du ds)
    {z : M} (hz : z ∈ C.reg) {Q P : Set M} (hQ : IsOpen Q) (hP : MeasurableSet P)
    (hSub : Q ⊆ C.chart z '' ball (0 : Coord du ds) (C.rad z / 2))
    {s u v ε b : ℝ} (hs : 0 < s) (hsv : s < v) (hvu : v ≤ u)
    (hε : 0 < ε) (hε₁ : ε < 1) (hb : 0 < b) :
    let e := C.chart z
    let d := s + 2 * Real.sqrt ((max du ds : ℕ) + 1) * u
    let U := e.symm '' Q
    ∃ N : ℕ, ∃ c p : Fin N → Coord du ds,
      let R (i : Fin N) := euclideanRectangle (c i) u v
      Pairwise (Function.onFun Disjoint fun i => e '' R i) ∧
      (∀ i, e '' R i ⊆ Q ∧ R i ⊆ U ∧ p i ∈ R i ∧ e (p i) ∈ P ∧
        b ≤ μ.real (e '' R i) ∧
        μ.real (e '' thickening s (frontier (R i))) ≤ ε * μ.real (e '' R i) ∧
        μ.real ((e '' R i) ∩ Pᶜ) ≤ ε * μ.real (e '' R i)) ∧
      μ.real Q - 2 * μ.real (thickening ((C.rad z)⁻¹ * d) (frontier Q)) -
        (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real Q *
          (du * (s / (u - s)) + ds * (s / (v - s)))) -
        (volume.real U / ((2 * u) ^ du * (2 * v) ^ ds)) * b -
        μ.real (Q ∩ Pᶜ) / ε ≤ ∑ i, μ.real (e '' R i) := by
  classical
  let e := C.chart z
  let U := e.symm '' Q
  let ν := measureInChart e μ Q
  let : IsFiniteMeasure ν := by dsimp [ν, measureInChart]; infer_instance
  let d := s + 2 * Real.sqrt ((max du ds : ℕ) + 1) * u
  have hrad := C.rad_pos z hz
  obtain ⟨hU, hURad, hBdd, hRead, hTotal⟩ := coarse_chart_atom_coordinates C hz hQ hSub
  have hSrc : U ⊆ e.source :=
    hURad.trans ((ball_subset_ball (half_le_self hrad.le)).trans (C.ball_subset_source z hz))
  have hTgt : Q ⊆ e.target := by
    rintro y hy
    obtain ⟨p, hp, rfl⟩ := hSub hy
    exact e.map_source ((C.ball_subset_source z hz) (ball_subset_ball (half_le_self hrad.le) hp))
  have hImg : e '' U ⊆ Q := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [e.right_inv (hTgt hy)]
  have hν : ν.real univ = μ.real Q := by
    have hf : AEMeasurable e.symm (μ.restrict Q) :=
      (e.symm.continuousOn.mono hTgt).aemeasurable hQ.measurableSet
    simp [ν, measureInChart, measureReal_def, Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]
  change ν U = μ Q at hTotal
  obtain ⟨N, c, hDisj, hCell, hMass⟩ := exists_collared_euclideanRectangle_cover ν U hU hBdd
    hs hsv hvu hε hb.le
  let R (i : Fin N) := euclideanRectangle (c i) u v
  let Q' (i : Fin N) := e '' R i
  have hQ' (i : Fin N) : Q' i ⊆ Q := (image_mono (hCell i).1).trans hImg
  have hQR (i : Fin N) : ν.real (R i) = μ.real (Q' i) := by
    simp only [measureReal_def]
    rw [hRead _ (hCell i).1 (isOpen_euclideanRectangle _ _ _).measurableSet]
  have hBand (i : Fin N) :
      μ.real (e '' thickening s (frontier (R i))) ≤ ε * μ.real (Q' i) := by
    have h := (hCell i).2.2.2
    rw [hQR i] at h
    have hBandEq : ν.real (thickening s (frontier (R i))) =
        μ.real (e '' thickening s (frontier (R i))) := by
      simp only [measureReal_def]
      rw [hRead _ (hCell i).2.1 isOpen_thickening.measurableSet]
    rwa [← hBandEq]
  have hMeas (i : Fin N) : MeasurableSet (Q' i) :=
    (e.isOpen_image_of_subset_source (isOpen_euclideanRectangle _ _ _) ((hCell i).1.trans hSrc)).measurableSet
  have hPair : Pairwise (Function.onFun Disjoint Q') := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro q ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    have h : p' = p := e.injOn (hSrc ((hCell j).1 hp')) (hSrc ((hCell i).1 hp)) he
    exact (Set.disjoint_left.mp (hDisj hij)) hp (h ▸ hp')
  let Bad (i : Fin N) := Q' i ∩ Pᶜ
  obtain ⟨K, _, hK, hMassK⟩ := exists_cells_small_exceptional_fraction μ Finset.univ Q' Bad
    (Q ∩ Pᶜ) (hPair.set_pairwise _) (fun i _ => (hMeas i).inter hP.compl)
    (fun _ _ => inter_subset_left) (iUnion₂_subset fun i _ => inter_subset_inter_left _ (hQ' i)) hε
  have hHeavy (i : Fin N) : b ≤ μ.real (Q' i) := by
    rw [← hQR]; exact (hCell i).2.2.1
  have hSeed (i : K) : ∃ p ∈ R i, e p ∈ P := by
    by_contra h
    have hAll : Q' i ⊆ Pᶜ := by
      rintro _ ⟨p, hp, rfl⟩
      exact fun hPp => h ⟨p, hp, hPp⟩
    have hle := hK i i.2
    change μ.real (Q' i ∩ Pᶜ) ≤ _ at hle
    rw [inter_eq_left.mpr hAll] at hle
    nlinarith only [hle, mul_pos (sub_pos.mpr hε₁) (hb.trans_le (hHeavy i))]
  choose p hp hpP using hSeed
  let f : Fin K.card ≃ ↥K := K.equivFin.symm
  refine ⟨K.card, fun i => c (f i), fun i => p (f i), ?_, ?_, ?_⟩
  · intro i j hij
    exact hPair (fun h => hij (f.injective (Subtype.ext h)))
  · intro i
    exact ⟨hQ' (f i), (hCell (f i)).1, hp (f i), hpP (f i), hHeavy (f i), hBand (f i), hK (f i) (f i).2⟩
  · have hOld := ENNReal.toReal_mono (measure_ne_top μ _)
      (coarse_chart_atom_boundary C hz hQ hSub d)
    change ν.real (thickening d (frontier U)) ≤
      μ.real (thickening ((C.rad z)⁻¹ * d) (frontier Q)) at hOld
    have hUtotal : ν.real U = μ.real Q := congrArg ENNReal.toReal hTotal
    change μ.real Q - 2 * μ.real (thickening ((C.rad z)⁻¹ * d) (frontier Q)) -
        (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real Q *
          (du * (s / (u - s)) + ds * (s / (v - s)))) -
        (volume.real U / ((2 * u) ^ du * (2 * v) ^ ds)) * b -
        μ.real (Q ∩ Pᶜ) / ε ≤ ∑ i, μ.real (Q' (f i))
    rw [f.sum_comp (fun i : K => μ.real (Q' i)), Finset.sum_coe_sort K (fun i => μ.real (Q' i))]
    change ν.real U - 2 * ν.real (thickening d (frontier U)) - _ - _ ≤ ∑ i, ν.real (R i) at hMass
    simp only [hUtotal, hν, hQR] at hMass
    linarith only [hMass, hMassK, hOld]

end RenormalisationCLT.Pesin.Maldonado
