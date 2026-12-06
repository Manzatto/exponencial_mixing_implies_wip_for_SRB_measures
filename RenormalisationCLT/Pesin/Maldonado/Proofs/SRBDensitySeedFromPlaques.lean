import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedGeneration
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedGeometry
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedPartition
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedPatch

/-! Construct an increasing partition using one positive-mass plaque family. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M A : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M] [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
  [MeasurableSpace.SeparatesPoints A]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {du ds : ℕ} {lam δ γ κ τ ρ : ℝ}

include hRiem in
/-- One indexed family of plaques in an open box suffices to build a seed.
The increasing partition contains local unstable neighborhoods, lies in
global unstable sets, and has shrinking forward refinements almost everywhere. -/
theorem exists_backwardJoin_of_local_plaques
    (C : LyapunovCharts T μ lam δ du ds) (herg : Ergodic T μ)
    {B U : Set M} (hB : IsOpen B) (hU : MeasurableSet U) (hUB : U ⊆ B) (hMass : μ U ≠ 0)
    (L : A → Set M) (idx : U → A) (hIdx : Measurable idx)
    (hOwn : ∀ x : U, x.val ∈ L (idx x)) (hCarrier : ∀ a, L a ⊆ U)
    (hFiber : ∀ (a : A) (x : U), x.val ∈ L a → idx x = a)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρBound : ρ ≤ 5 / 7) (hρSmall : 2 * ρ < τ ^ 2 / 4)
    (hCenter : ∀ a, ∃ z ∈ C.pesinSet τ,
      L a = C.localUnstable z τ ∩ B ∧ L a ⊆ C.localUnstable z (ρ * C.rad z))
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hδκ : δ < κ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hMap : ∀ x ∈ C.reg, ∀ r ≤ C.rad x, ∀ n : ℕ,
      (⇑T.symm)^[n] '' C.localUnstable x r ⊆
        C.localUnstable ((⇑T.symm)^[n] x) (Real.exp (-κ * n) * r))
    (hPair : ∀ z ∈ C.reg, ∀ u ∈ C.localUnstable z (C.rad z),
      ∀ v ∈ C.localUnstable z (C.rad z), ∀ n : ℕ,
        dist ((⇑T.symm)^[n] u) ((⇑T.symm)^[n] v) ≤
          (C.rad z)⁻¹ ^ 2 * Real.exp (-κ * n) * dist u v) :
    ∃ (P : MeasurablePartition M) (c : M) (r : ℝ), let J := P.backwardJoin T.toMeasurableEquiv
      ball c r ⊆ B ∧ μ (U ∩ ball c r) ≠ 0 ∧
      (∀ x, P.index x 0 = true ↔ x ∈ U ∩ ball c r) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c r, P.atom x = L (idx ⟨x, hx.1⟩) ∩ ball c r) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c r,
        (fun n => P.index x (n + 1)) = MeasurableSpace.mapNatBool A (idx ⟨x, hx.1⟩)) ∧
      (∀ᵐ x ∂μ, J.atom x ⊆ globalUnstable T x ∧ ∃ r > 0, C.localUnstable x r ⊆ J.atom x) ∧
      (∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ,
        ((⇑T)^[n]) ⁻¹' J.atom ((⇑T)^[n] x) ⊆ ball x ε) ∧
      ∀ ε > 0, δ + ε ≤ κ → ∀ᵐ x ∂μ, ∃ A > 0, ∀ k : ℕ,
        C.localUnstable ((⇑T.symm)^[k] x) (A * Real.exp (-(δ + ε) * k)) ⊆
          J.atom ((⇑T.symm)^[k] x) := by
  let R (x y : M) := x ∈ C.reg ∧ y ∈ C.localUnstable x (ρ * C.rad x)
  have hLocal (x : M) (hxB : x ∈ B) (y : M) (hyB : y ∈ B) (h : R x y) (a : A) :
      x ∈ L a ↔ y ∈ L a := by
    obtain ⟨z, hz, hEq, hInside⟩ := hCenter a
    rw [hEq] at hInside ⊢
    exact localUnstable_inter_mem_iff_of_localUnstable_mul_rad (I := I)
      C hδ hGap hRate hNorm hBack hτ hρ.le hρBound hρSmall hz hInside h.1 hxB hyB h.2
  obtain ⟨P, c, r, w, K, hW, hw, hK, hSmall, hSpos, hAtom, _, hMark, hCode, hSeed⟩ :=
    exists_seed_partition_of_local_plaques hB hU hUB hMass L idx hIdx hOwn hCarrier hFiber R hLocal
  let S := U ∩ ball c r
  have hS : MeasurableSet S := hU.inter isOpen_ball.measurableSet
  have hReg : ∀ᵐ x ∂μ, x ∈ C.reg := ae_iff.mpr C.measure_reg_compl
  have hDisk : ∀ᵐ x ∂μ, C.localUnstable x (ρ * C.rad x) ∩ ball x (w x) ⊆ P.atom x := by
    filter_upwards [hReg] with x hx
    intro y hy
    exact hSeed x y ⟨hx, hy.1⟩ hy.2
  have hNhd := ae_exists_localUnstable_subset_backwardJoin_atom_of_seed_scale C
    herg.toMeasurePreserving P w hw hK hSmall ⟨hρ, hρBound.trans (by norm_num)⟩
      hδκ hNorm hMap hDisk
  have hLocalAtom (x : M) (hx : x ∈ S) :
      ∃ z ∈ C.pesinSet τ, P.atom x ⊆ C.localUnstable z (C.rad z) := by
    obtain ⟨z, hz, hEq, _⟩ := hCenter (idx ⟨x, hx.1⟩)
    refine ⟨z, hz, ?_⟩
    rw [hAtom x hx, hEq]
    intro y hy
    obtain ⟨p, hp, he⟩ := hy.1.1
    exact ⟨p, ⟨hp.1, hp.2.trans_le hz.2⟩, he⟩
  have hκ : 0 < κ := hδ.trans_lt hδκ
  have hGlobal (x : M) (hx : x ∈ S) : P.atom x ⊆ globalUnstable T x := by
    intro y hy
    obtain ⟨z, hz, hSub⟩ := hLocalAtom x hx
    let C₀ := (C.rad z)⁻¹ ^ 2 * dist x y
    refine ⟨κ / 2, half_pos hκ, ?_⟩
    filter_upwards [PesinUnstable.eventually_mul_exp_le (C := C₀) hκ] with n hn
    have hD := hPair z hz.1 _ (hSub (P.mem_atom_self _)) _ (hSub hy) n
    exact hD.trans (by simpa only [C₀, neg_mul, mul_right_comm] using hn)
  have hShrink := ae_pullback_seed_atoms_shrink_of_ergodic C herg P hS hSpos hτ hκ
    (D := diam (univ : Set M)) (fun x hx => by
      obtain ⟨z, hz, hSub⟩ := hLocalAtom x hx
      exact ⟨z, hz, hSub, fun y _ =>
        dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ x)⟩)
    hPair
  refine ⟨P, c, r, hW, hSpos, hMark, hAtom, hCode,
    (ae_backwardJoin_atom_subset_globalUnstable_of_return P herg hS hSpos hGlobal).and hNhd,
    hShrink.mono (fun x hx ε hε => ?_), fun ε hε hκε => ?_⟩
  · obtain ⟨n, hn⟩ := hx ε hε
    refine ⟨n, fun y hy => hn ?_⟩
    have h := (P.mem_backwardJoin_atom_iff T.toMeasurableEquiv _ _).mp hy 0
    exact h
  · exact ae_exists_tempered_localUnstable_subset_backwardJoin_atom C herg.toMeasurePreserving
      P w hw hK hSmall ⟨hρ, hρBound.trans (by norm_num)⟩ hε hκε hNorm hMap hDisk

end RenormalisationCLT.Pesin.Maldonado
