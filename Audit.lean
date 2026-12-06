import RenormalisationCLT
import RenormalisationCLT.MainTheoremsRiemannian
import RenormalisationCLT.MainTheoremsRiemannianHolder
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

/-! Axiom audit for the abstract results, the geometric development and the Riemannian endpoint.
Completed results use only `propext`, `Classical.choice` and `Quot.sound`. -/

open RenormalisationCLT

#print axioms Theorem_A
#print axioms Theorem_B
#print axioms Theorem_C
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
#print axioms eq_2_4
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
#print axioms Proposition_5_1
#print axioms Proposition_5_1_prodSum
#print axioms eq_6_1
#print axioms Lemma_6_1
#print axioms Lemma_6_1_law
#print axioms Lemma_6_2
#print axioms Lemma_6_3
#print axioms Theorem_6_4
#print axioms CitedProofs.Theorem_6_4
#print axioms Corollary_6_5
#print axioms Proposition_6_6
#print axioms eq_6_4
#print axioms Lemma_6_7_a
#print axioms Lemma_6_7_b
#print axioms Lemma_6_7_c
#print axioms Lemma_6_7_d
#print axioms Lemma_6_8
#print axioms Lemma_6_9
#print axioms Theorem_A_i_ii
#print axioms Lemma_7_1
#print axioms Lemma_7_2
#print axioms Proposition_7_3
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
