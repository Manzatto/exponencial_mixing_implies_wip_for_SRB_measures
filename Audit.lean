import Lean.Util.CollectAxioms
import ErgodicTheory.Vendor.BirkhoffIntegrable
import ErgodicTheory.Vendor.BirkhoffMaximal
import RenormalisationCLT
import RenormalisationCLT.MainTheoremsRiemannian
import RenormalisationCLT.MainTheoremsRiemannianHolder
import RenormalisationCLT.Pesin.Maldonado.All
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartB_A4
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCS
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Boundary
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52D1
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Reference
import RenormalisationCLT.Pesin.Unstable.SmoothCutoffDiscs
import RenormalisationCLT.Pesin.Maldonado.ChartLemmas
import RenormalisationCLT.Pesin.Maldonado.Preliminaries
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesMixing
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesComplete
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesSRB
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityJuHol
import RenormalisationCLT.Pesin.Maldonado.FakeCS
import RenormalisationCLT.Pesin.Maldonado.Lemma52Connected
import RenormalisationCLT.Pesin.Maldonado.Lemma52IntrinsicWhole
import RenormalisationCLT.Pesin.Maldonado.WholePiecesCouplings
import RenormalisationCLT.Pesin.Charts.All
import RenormalisationCLT.Pesin.Maldonado.Proofs.LocalCharts
import RenormalisationCLT.Pesin.Unstable.LeafNull
import RenormalisationCLT.Pesin.Unstable.PesinTheorem
import RenormalisationCLT.Pesin.Oseledets.ErgodicComponents

/-! Axiom audit for the full project. The named checks make the manuscript and cited
results easy to find in the output. The final command checks all declarations of both
local libraries and fails if a source module is missing or an extra axiom is found. -/

open RenormalisationCLT

#print axioms Theorem_A
#print axioms Theorem_B
#print axioms Theorem_C
#print axioms Remark_4_13
#print axioms Remark_4_14
#print axioms eq_of_zeroStart_dyadicIncrements
#print axioms SatisfiesWIP.tendsto_law_running_max
#print axioms ErgodicTheory.tendsto_birkhoffAverage_ae_integral
#print axioms Billingsley_Theorem_3_4
#print axioms Billingsley_Theorem_3_5
#print axioms Standing.isCompact_closure_range_P
#print axioms Manifold.exists_bump_radius
#print axioms Pesin.Maldonado.exists_lemma52_scaleData
#print axioms Pesin.Maldonado.eventually_effective_leaf_width
#print axioms Pesin.Maldonado.exists_equal_mass_small_cells
#print axioms Pesin.Maldonado.sharp_iterate_dist_of_saturation
#print axioms limitLaws_and_variance_of_srbMeasure
#print axioms srbMeasure_and_limitLaws_of_absolutelyContinuous
#print axioms asymptoticallyIndependent_iff_wip
#print axioms clt_of_asymptoticallyIndependent_prodSum
#print axioms Theorem_C_Riemannian
#print axioms Theorem_2_1
#print axioms Theorem_2_1_dBL
#print axioms Theorem_2_1_dBLNormOne
#print axioms dBLNormOne_triangle
#print axioms dBLNormOne_eq_zero_iff
#print axioms Lemma_2_2_a
#print axioms Lemma_2_2_b
#print axioms Lemma_2_2_c
#print axioms Lemma_2_2_c_extended
#print axioms dBLNormOne_bounds
#print axioms Lemma_2_2_d
#print axioms Lemma_2_2_e
#print axioms Lemma_2_3
#print axioms polygonal_dist_eq_max
#print axioms Lemma_2_4
#print axioms ExpMixing.holder_interpolate
#print axioms exists_smoothApprox_with_derivative_bounds
#print axioms Manifold.CompactChartCover.exists_smooth_approximation
#print axioms Manifold.CompactChartCover.expMixing_higherOrder_iff_holder
#print axioms Manifold.CompactChartCover.expMixingReal_iff_holder
#print axioms Manifold.CompactChartCover.exists_normLE_iff_isContMDiffReal
#print axioms Manifold.pathConnectedSpace_of_riemannian_metric
#print axioms Lemma_2_6
#print axioms Theorem_2_7
#print axioms Proposition_2_8
#print axioms Theorem_3_1
#print axioms CitedProofs.Theorem_3_1
#print axioms Lemma_3_2
#print axioms Corollary_3_3
#print axioms Proposition_6_1
#print axioms Proposition_6_1_prodSum
#print axioms concat_norm_sub_le
#print axioms Lemma_4_1
#print axioms Lemma_4_1_law
#print axioms Lemma_4_2
#print axioms Lemma_4_3
#print axioms Theorem_4_4
#print axioms CitedProofs.Theorem_4_4
#print axioms Corollary_4_5
#print axioms Proposition_4_6
#print axioms Proposition_4_6_of_srbInput
#print axioms charFun_renorm
#print axioms Lemma_4_9_a
#print axioms Lemma_4_9_b
#print axioms Lemma_4_9_c
#print axioms Lemma_4_9_d
#print axioms Lemma_4_11
#print axioms Lemma_4_12
#print axioms Theorem_A_i_ii
#print axioms Lemma_7_2
#print axioms Lemma_7_3
#print axioms Proposition_7_4
#print axioms exists_macroscopic_ball_image
#print axioms mean_block_growth_lower
#print axioms Manifold.dist_map_le_of_norm_mfderiv_ball
#print axioms Manifold.continuous_norm_mfderiv
#print axioms hausdorffMeasure_univ_le_packing
#print axioms hasPositiveExponent_of_expMixing
#print axioms positive_exponent_and_variance_of_expMixing_ac
#print axioms Pesin.MeasurablePartition.ae_condMeasure_absolutelyContinuous
#print axioms Pesin.isSRB_of_absolutelyContinuous_restrict_reference
#print axioms Manifold.riemannianVolume_restrict_goodChart_absolutelyContinuous
#print axioms Manifold.map_hausdorff_restrict_absolutelyContinuous_of_antilipschitz
#print axioms Pesin.MeasurablePartition.ae_condMeasure_restrict_preimage
#print axioms Pesin.MeasurablePartition.ae_condMeasure_of_countable_cover
#print axioms Pesin.MeasurablePartition.ae_condMeasure_absolutelyContinuous_of_map_prod
#print axioms Pesin.absolutelyContinuous_prod_map_of_transverse
#print axioms Pesin.le_map_of_ae_tendsto
#print axioms Pesin.le_map_of_ae_tendsto_of_error
#print axioms Pesin.MeasurablePartition.atom_ofIndex
#print axioms Pesin.MeasurablePartition.exists_index_disintegration
#print axioms Pesin.measure_globalUnstable_eq_zero
#print axioms Pesin.Maldonado.tendsto_measure_pesinSet
#print axioms Pesin.Maldonado.unstable_manifold_theorem
#print axioms Pesin.Maldonado.unstable_contraction
#print axioms Pesin.Maldonado.graph_transform_cs
#print axioms Pesin.Maldonado.fakeLeaf_graph
#print axioms Pesin.Maldonado.subexp_chart
#print axioms Pesin.Maldonado.subexp_fakeLeaf
#print axioms Pesin.Maldonado.useful_jac
#print axioms PesinCore.exists_homeomorph_smoothCutoff
#print axioms Manifold.ball_subset_image_of_le_dist
#print axioms Pesin.Maldonado.goodBoxes_mixing
#print axioms Pesin.Maldonado.exists_goodBoxes_geometry_of_coherent
#print axioms Pesin.Maldonado.BoxFamily.exists_plaque_disintegration
#print axioms Pesin.Maldonado.exists_goodBoxes
#print axioms Pesin.Maldonado.exists_srbGoodBoxes
#print axioms Pesin.Maldonado.srb_ledrappierYoung_reference
#print axioms Pesin.Maldonado.srb_condMeasure_approx
#print axioms Pesin.Maldonado.maldonado_lemma52_effective
#print axioms Pesin.Maldonado.maldonado_lemma52_effective_whole
#print axioms Pesin.Maldonado.maldonado_lemma52_effective_whole_with_intrinsic_radius
#print axioms Pesin.Maldonado.maldonado_lemma52_effective_whole_with_intrinsic_radius_and_origin
#print axioms Pesin.Maldonado.maldonado_lemma52_effective_whole_subordinate
#print axioms Pesin.Maldonado.maldonado_lemma52_effective_whole_any_epsilon
#print axioms Pesin.Maldonado.Lemma52ArticleData.ae_subordinate
#print axioms Pesin.Maldonado.IsGoodBoxFamily.isPathConnected_preimage_plaque
#print axioms Pesin.Maldonado.conditional_couplings_of_lemma52
#print axioms Pesin.Maldonado.exists_connected_pieces_and_couplings
#print axioms Pesin.Maldonado.maldonado_effective_exponential_pieces
#print axioms Pesin.Maldonado.couple_effective_pieces_same_time
#print axioms Pesin.Maldonado.piecesData_at_effective_time
#print axioms Pesin.Maldonado.exists_fakeCSFoliation
#print axioms Pesin.Maldonado.maldonado_lemma51
#print axioms Pesin.Maldonado.SRBDensityAux.exists_backwardLogJac_holder_on_pesinSets
#print axioms Pesin.Maldonado.localUnstable_subset_globalUnstable
#print axioms Pesin.Maldonado.appendix_lemma

#print axioms PesinCharts.exists_manifold_lyapunov_linearData
#print axioms Pesin.exists_collaredTangentAtlas
#print axioms Pesin.CollaredTangentAtlas.exists_orbit_comparison
#print axioms PesinCharts.holder_projection_on_block
#print axioms PesinCharts.holder_lyapGram_on_block
#print axioms PesinCharts.inner_lyapGram_eq_lyapNorm_sq
#print axioms PesinCharts.gramSchmidtNormedWith_spec
#print axioms PesinCharts.exists_det_splitColumns_ge
#print axioms PesinCharts.exists_pivot_selection
#print axioms PesinCharts.exists_adapted_local_bounds
#print axioms PesinCharts.exists_tempered_smooth_extensions
#print axioms Pesin.Maldonado.exists_localLyapunovCharts
#print axioms Pesin.Maldonado.exists_lyapunovCharts
#print axioms Pesin.Maldonado.graph_change_coord
#print axioms Pesin.Maldonado.unstable_graph_in_chart
#print axioms Pesin.Maldonado.localUnstable_subset_leafBall
#print axioms Pesin.pesin_unstable
#print axioms Pesin.pesin_unstable_of_contMDiffNat
#print axioms Pesin.pesin_unstable_of_contMDiffHolder
#print axioms Pesin.pesin_unstable_of_contMDiffReal
#print axioms Pesin.mem_globalUnstable_iff_limsup_logDistance
#print axioms Pesin.Maldonado.cutoff_leafParam_geometry
#print axioms Pesin.Maldonado.exists_globalUnstable_of_higherHolderAffineCharts
#print axioms Pesin.Maldonado.exists_higher_cutoff_parameters
#print axioms PesinUnstable.leafParamOnRadii_isContMDiffHolder_of_graph
#print axioms Pesin.exists_ergodic_disintegration
#print axioms Pesin.ae_cocycle_vector_spectrum
#print axioms Pesin.oseledets_lyapunov_nonergodic
#print axioms Pesin.IsSRB.mono_exponent
#print axioms Pesin.C1PlusHolderDiffeo.ofContMDiffTwo

/-! The Riemannian endpoint still depends on Maldonado's construction. -/
#print axioms Theorem_A_Riemannian
#print axioms Theorem_A_Riemannian_all_holder
#print axioms Theorem_A_Riemannian_of_higherOrder_mixing
#print axioms Theorem_A_Riemannian_of_realRegularity
#print axioms Theorem_A_Riemannian_of_real_mixing
#print axioms Theorem_A_Riemannian_real
#print axioms Theorem_A_Riemannian_of_real_orders
#print axioms hasPositiveExponent_of_higherOrder_mixing
#print axioms Corollary_B_Riemannian_of_unstable_volume_conditionals
#print axioms Corollary_B_Riemannian
#print axioms Corollary_B_Riemannian_of_real_mixing
#print axioms Corollary_B_Riemannian_of_real_orders
#print axioms Pesin.Maldonado.exists_subordinate_partition_of_goodBox_product_covers

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := env.allImportedModuleNames
  let roots := [`RenormalisationCLT, `ErgodicTheory]
  let mut sourceCount : Nat := 1
  for root in roots do
    for path in ← liftIO ((System.FilePath.mk root.toString).walkDir) do
      if path.extension == some "lean" then
        let name := path.withExtension "" |>.components.foldl Name.str .anonymous
        unless modules.contains name do
          throwError "Audit is missing source module {name}"
        sourceCount := sourceCount + 1
  let localModules := modules.map fun name => roots.any (·.isPrefixOf name)
  let declarations := env.constants.fold (init := #[]) fun entries name info =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if localModules[idx.toNat]! then entries.push (name, info) else entries
    | none => entries
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theoremCount : Nat := 0
  let mut failed := false
  for (name, info) in declarations do
    let unexpected := (← collectAxioms name).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      failed := true
      logError m!"{name} depends on unexpected axioms {unexpected.toList}"
    if let .thmInfo _ := info then
      theoremCount := theoremCount + 1
  if failed then
    throwError "The axiom audit failed"
  logInfo m!"Audited {theoremCount} theorems and {declarations.size} declarations across {sourceCount} source modules."
