/-
公理审计入口：有限 Dirichlet 和的导子实现与 `Ω` 权重反例。
-/
import FormalDerivativeRiemann

open FormalDerivativeRiemann

#print axioms dirichletWeight_mul
#print axioms dirichletDerivation_leibniz
#print axioms dirichletEval_derivation
#print axioms dirichletEval_derivation_single
#print axioms omegaWeight_mul
#print axioms omegaDerivation_leibniz
#print axioms primeCount_two
#print axioms primeCount_three
#print axioms primeCount_four
#print axioms no_constant_scale_omega_log
#print axioms eulerOp_C_mul_X_pow
#print axioms eulerOp_iter_C_mul_X_pow
#print axioms derivative_iter_C_mul_X_pow
#print axioms hasVanishingOrder_eulerOp_iter
#print axioms eulerOp_iter_not_lower_order
#print axioms hasVanishingOrder_derivative_iter
#print axioms hasVanishingOrder_derivative_iter_self
#print axioms hasDerivAt_thetaTerm
#print axioms hasDerivAt_thetaLift
#print axioms thetaDefect_single
#print axioms thetaLift_two_ne_zero
#print axioms thetaDefect_two_ne_zero
#print axioms thetaWeight_not_additive
#print axioms no_constant_scale_log_theta
#print axioms abs_det_le_factorial_mul_pow
#print axioms linearIndependent_of_gram_det_ne_zero
#print axioms zero_family_not_linearIndependent
#print axioms repeated_pair_not_linearIndependent
#print axioms one_le_intNormSq_of_ne_zero
#print axioms intNormSq_le
#print axioms one_le_abs_det_of_ne_zero
#print axioms rat_denominator_lower_bound
#print axioms no_uniform_rat_lower_bound
#print axioms one_le_factorial_mul_pow_of_det_ne_zero
#print axioms bound_ne_zero_of_det_ne_zero
#print axioms one_le_rank_mul_bound_sq
#print axioms geomTrunc_eq_sum_pow
#print axioms localFactor_mul_geomTrunc
#print axioms mul_geomTrunc_eq_sum
#print axioms coeff_logDeriv_trunc
#print axioms powerSum_norm_le
#print axioms powerSum_norm_le_sqrt
#print axioms norm_pairedRoots
#print axioms powerSum_paired_one
#print axioms exists_paired_roots_large_first_moment_zero
#print axioms no_uniform_power_sum_bound
#print axioms weil_bound_not_automatic
#print axioms eta3_zero
#print axioms eta3_one
#print axioms eta3_two
#print axioms eta3_sum
#print axioms sum_eta3_prod
#print axioms modulus3_eval_zero
#print axioms modulus3_eval_one
#print axioms modulus3_eval_two
#print axioms quadChar_mul_modulus_add
#print axioms quadChar_remain
#print axioms sum_quadChar_remain
#print axioms coeff_monicOf
#print axioms natDegree_monicOf
#print axioms monic_monicOf
#print axioms eq_monicOf
#print axioms monicOf_injective
#print axioms monic_modulus3
#print axioms natDegree_modulus3
#print axioms natDegree_highPart
#print axioms monic_highPart
#print axioms natDegree_lowPart_le
#print axioms natDegree_monicDeg
#print axioms monic_monicDeg
#print axioms quadChar_monicDeg
#print axioms valueMap3_zero
#print axioms valueMap3_one
#print axioms valueMap3_two
#print axioms valueMap3_bijective
#print axioms fin3ArrowEquiv
#print axioms quadChar_lowPart
#print axioms sum_quadChar_lowPart
#print axioms sum_quadChar_monic
#print axioms modByMonic_monicDeg
#print axioms monicDeg_injective
#print axioms monicDeg_surjective
#print axioms quadChar_linear
#print axioms firstReading
#print axioms irreducible_monicQuad
#print axioms quadReading_eq_three
#print axioms secondReading_eq_six
#print axioms coeff_one_mul
#print axioms coeff_two_mul
#print axioms deriv_Lpoly
#print axioms coeff_X_deriv_one
#print axioms coeff_X_deriv_two
#print axioms L_coeff_from_readings
#print axioms sq_i_div_sqrt3
#print axioms roots_one_add_three
#print axioms norm_root
#print axioms norm_neg_root
#print axioms critical_line
#print axioms familyL_root_normSq
#print axioms frobeniusDegreeForm_nonneg_iff
#print axioms hasse_of_degree_nonneg
#print axioms degree_nonneg_of_hasse
#print axioms abs_le_two_sqrt
#print axioms familyL_root_conj
#print axioms familyL_functional
#print axioms familyL_root_reciprocal
#print axioms familyL_critical_line
#print axioms frobeniusDegreeFormMN_nonneg_iff
#print axioms hasse_of_frobenius_degree
#print axioms familyL_reading
#print axioms coeff_lowPart
#print axioms monicDegM_injective
#print axioms monicDegM_surjective
#print axioms sum_chi_monicDegM
#print axioms chiBZ_mul
#print axioms chiCZ_mul
#print axioms sum_chiBZ
#print axioms sum_chiCZ
#print axioms chiMB_one
#print axioms chiMC_one
#print axioms sum_chiMB_monic
#print axioms sum_chiMC_monic
#print axioms readingsB
#print axioms readingsC
#print axioms critical_line_B
#print axioms critical_line_C
#print axioms dedekindLocal_eq_splittingLocalFactor
#print axioms localSeries_one
#print axioms localSeries_neg_one
#print axioms localSeries_zero
#print axioms localSeries_matches_idealCount
#print axioms dedekindEulerProduct
#print axioms dedekindEulerProduct_eq
#print axioms eta3_mul
#print axioms quadChar_mul
#print axioms delta_symbol
#print axioms charCoeff_zero
#print axioms charCoeff_one
#print axioms charCoeff_two
#print axioms charCoeff_ge_three
#print axioms sum_monicOf_eq_sum_monicDeg
#print axioms primeReading1_eq
#print axioms primeReading1sq_eq
#print axioms primeReading2_eq
#print axioms readings_match_coeff
#print axioms logDeriv_coeff_of_readings
#print axioms Lchi_eq_poly
#print axioms Lchi_zero_critical
#print axioms linSum5_eq
#print axioms linSqSum5_eq
#print axioms irrSum5_eq
#print axioms quadSum5_eq
#print axioms r2_correct
#print axioms r2_wrong
#print axioms readings_agree
#print axioms wrong_formula_contradicts
#print axioms chi5_linear
#print axioms chi5_monicQuad
#print axioms critical_line_F5
#print axioms euler_second_from_split
#print axioms c2_3_eq_irr
#print axioms pairSum3_eq
#print axioms diagSum3_eq
#print axioms c2_3_from_readings
#print axioms class5
#print axioms pair5
#print axioms c2_5_from_readings
#print axioms monicDegMG_injective
#print axioms monicDegMG_surjective
#print axioms sum_monicOfG_eq_sum_monicDegG
#print axioms sum_chi_monicDegMG
#print axioms sum_chi5Res
#print axioms sum_chi5M_monic
#print axioms chi5M_linear
#print axioms chi5M_quad
#print axioms charCoeff5_zero
#print axioms charCoeff5_one
#print axioms charCoeff5_two
#print axioms charCoeff5_ge_three
#print axioms Lchi5_eq_poly
#print axioms Lchi5_zero_critical
#print axioms sumEtaM3
#print axioms affine_M3
#print axioms point_M3
#print axioms trace_M3
#print axioms trace_negM3
#print axioms reading_trace
#print axioms sign_discriminated
#print axioms hasse_derivative_five
#print axioms P1_on_curve
#print axioms P1_tangent
#print axioms P2_on_curve
#print axioms P2_tangent
#print axioms P2_second
#print axioms F_P1_value
#print axioms F_P1_deriv
#print axioms F_P2_value
#print axioms F_P2_deriv
#print axioms F_P2_second
#print axioms normF_natDegree_le
#print axioms stepanov_page
#print axioms normF_factor
#print axioms normF_root_zero
#print axioms normF_root_three
#print axioms evalF_conj_P1
#print axioms evalF_conj_P2
#print axioms F_order_P1
#print axioms F_order_P2
#print axioms fiber2_card_le_two
#print axioms fiber2_card_one_of_root
#print axioms roots2_card
#print axioms affine_card_eq_sum
#print axioms affine_point_bound
#print axioms monic_M2P
#print axioms natDegree_M2P
#print axioms CurveFun.norm_natDegree_le_poleBudget
#print axioms CurveFun.norm_eval_eq_mul
#print axioms CurveFun.norm_eval_zero_of_evalAt_zero
#print axioms sum_rootMultiplicity_le_natDegree
#print axioms zero_budget
#print axioms fiberZ_card_le_two
#print axioms fiberZ_card_le_rootMultiplicity
#print axioms natDegree_Bpoly
#print axioms Fbase_norm_ne_zero
#print axioms poleBudget_Fbase
#print axioms affine_card_eq_sum_fiberZ
#print axioms baseline_point_bound
#print axioms projective_point_bound
#print axioms y1_spec
#print axioms y2_spec
#print axioms order_one_of_Floc0_Floc1
#print axioms order_two_of_Floc0_Floc1_Floc2
#print axioms M_eval_zero_of_mem_roots
#print axioms M_hasse_one_ne_zero_of_mem_roots
#print axioms branch_b_eq_zero
#print axioms c2_spec
#print axioms branch_order_one
#print axioms branch_order_two
#print axioms family_count_bound
#print axioms baseline_poleBudget
#print axioms baseline_no_strict_improvement
#print axioms baseline_dimSpace
#print axioms two_mul_hHalf
#print axioms Ptangent_natDegree
#print axioms Ptangent_ne_zero
#print axioms Ptangent_eval_eq_zero_of_square
#print axioms Ptangent_derivative_eval_eq_zero_of_square
#print axioms Ptangent_eval_eq_zero_of_root
#print axioms Ptangent_derivative_eval_ne_zero_of_root
#print axioms fiberAll_card_le_mult
#print axioms fixed_ratio_bound
#print axioms fixed_ratio_bound_quarter
#print axioms eta5Z_mul
#print axioms chi5M_eq_eval
#print axioms chi5M_mul
#print axioms sum_monicFinset_eq_charCoeff5
#print axioms pow_dvd_iff_le_count
#print axioms sum_degrees_eq_deg
#print axioms fiber_sum
#print axioms double_counting
#print axioms B5_one
#print axioms B5_two
#print axioms BZ5_recurrence
#print axioms etaK_eq_eta5Z_norm
#print axioms etaK_mul
#print axioms norm_powerBasis_sub
#print axioms norm_algebraMap_sub
#print axioms norm_sub_algebraMap
#print axioms norm_M2P_eval
#print axioms etaK_M2P_eval
#print axioms minpoly_natDegree_dvd
#print axioms card_minpoly_fiber
#print axioms sum_etaK_M2P_eq_B5
#print axioms E5_eq_sum_eta
#print axioms E5_eq_BZ5
#print axioms E5_recurrence
#print axioms E5_exact
#print axioms Naff5_exact
#print axioms Naff5_one
#print axioms Naff5_two
#print axioms Naff5_three
#print axioms E5_sq_bound
#print axioms BZ5_eq_self_add
#print axioms dvd_le_half
#print axioms card_irrMonicFinset_mul_le
#print axioms remainder_bound
#print axioms abs_BZ5_le
#print axioms Delta5_bound
#print axioms Sdeg_one_two
#print axioms Delta5_two
#print axioms BZ5_two_regression
#print axioms Sq_eq_zero_of_mod_four_three
#print axioms card_curve_aff
#print axioms sum_comp_sq
#print axioms Sq_sq_le_of_mod_four_one
#print axioms Sq_sq_le
#print axioms chiQ_mul
#print axioms quadraticChar_norm
#print axioms norm_algebraMap_sub_gen
#print axioms norm_M_gen
#print axioms minpoly_natDegree_dvd_gen
#print axioms quadraticChar_M_eq_chiQ
#print axioms splits_X_pow_card_sub_X_map
#print axioms card_minpoly_fiber_gen
#print axioms double_countingQ
#print axioms sum_quadraticChar_M_eq_BQ
#print axioms Sq_eq_BQ
#print axioms Naff_M_sub_card_eq_BQ
#print axioms Sq_five
#print axioms Sq_three
#print axioms etaC_sq_eq_one
#print axioms sum_etaC_sq
#print axioms jacobiSum_etaC_self
#print axioms sum_etaC_mul_etaC_sub_ne_zero
#print axioms sum_etaC_mul_etaC_sub_zero
#print axioms chiQC_monicOfG_two
#print axioms AQ_two
#print axioms chiQC_monicOfG_one
#print axioms AQ_one
#print axioms AQ_one_five
#print axioms monic_MMod
#print axioms natDegree_MMod
#print axioms sum_eta_three_coords
#print axioms sum_monicFinsetQ_eq
#print axioms AQ_eq_zero
#print axioms AQ_zero
#print axioms BQ_one
#print axioms BQ_two
#print axioms BQ_recurrence
#print axioms BQ_closed_form
#print axioms BQ_three_five
#print axioms psiQuartic_sq
#print axioms conj_rho
#print axioms rho_mul_conj
#print axioms rho_add_conj
#print axioms rho_root
#print axioms BQ_eq_rho

#print axioms card_irrMonicFinsetQ_mul_le
#print axioms BQ_eq_self_add
#print axioms norm_BQ_le
#print axioms norm_rest_le
#print axioms DeltaQ_bound_general
#print axioms DeltaQ_bound
#print axioms DeltaQ_bound_three
#print axioms card_monicFinsetQ
#print axioms card_irrMonicFinsetQ_one
#print axioms isCoprime_of_mem_irrMonicFinsetQ
#print axioms three_add_mul_card_le
#print axioms geom_three_Icc_eq
#print axioms geom_three_Icc_le
#print axioms three_numeric_even
#print axioms three_numeric_odd
#print axioms norm_rest_le_three
#print axioms DeltaQ_bound_three_weak

#print axioms LQ_eq_poly
#print axioms LQ_eq_familyL
#print axioms LQ_root_normSq
#print axioms LQ_critical_line
#print axioms BQ_eq_supersingular
#print axioms BQ_supersingular_odd
#print axioms BQ_supersingular_even
#print axioms Naff_M_eq_card_sub_rho

#print axioms NaffM_eq_card_add_Sq
#print axioms abs_Sq_le
#print axioms hasse_affine
#print axioms hasse_projective
#print axioms hasse_affine_cubic
#print axioms NaffM_eq_card_add_BQ
#print axioms LQ_functional
#print axioms LQ_root_reciprocal
#print axioms LQ_conj
#print axioms LQ_root_conj
#print axioms functionField_RH

#print axioms two_mul_card_div_two
#print axioms card_div_two_pos
#print axioms quadraticChar_eq_indicator
#print axioms sum_quadraticChar_eq_rootCount_sub
#print axioms rootCount_partition
#print axioms abs_sub_le_of_rootCount_bounds
#print axioms abs_sum_quadraticChar_le_of_rootCount
#print axioms rootCount_le_natDegree
#print axioms rootCount_cubic_le

#print axioms blockMon_injective
#print axioms blockMon_linearIndependent
#print axioms finrank_blockSpace
#print axioms blockSpace_natDegree_le
#print axioms X_pow_mul_mod
#print axioms blockMon_mod
#print axioms modByMonic_add_eq
#print axioms modByMonic_smul_eq
#print axioms blockSpace_mod_natDegree_le

#print axioms pow_dvd_of_hasseDeriv_eval_eq_zero
#print axioms mul_rootCount_le_natDegree_of_hasse

#print axioms blockSpace_mono_width
#print axioms X_pow_mul_mem_blockSpace
#print axioms mul_mem_blockSpace_of_natDegree_le
#print axioms derivative_mem_blockSpace
#print axioms iterate_derivative_main
#print axioms stepPair_mem_blockSpace
#print axioms stepIterLin_eq
#print axioms blockSpace_coeff_mod
#print axioms vanishFun_mem_degreeLT
#print axioms finrank_system_codomain
#print axioms finrank_system_domain
#print axioms exists_vanish_solution
#print axioms vanish_condition_of_solution
#print axioms stepIter_natDegree_le
#print axioms gU_add_V_ne_zero
#print axioms degree_r_le
#print axioms root_count_bound_of_solution
#print axioms rootCount_le_sqrt
#print axioms rootCount_plus_one_le
#print axioms stepanov_character_sum_bound

#print axioms Nproj_eq
#print axioms rhoC_root
#print axioms rhoC_add_rho2C
#print axioms rhoC_mul_rho2C
#print axioms BQ_eq_rhoC
#print axioms Nproj_eq_rhoC
#print axioms NaffM_add_one_eq_Nproj

#print axioms coeff_Sprime
#print axioms derivative_Sser
#print axioms derivative_ZCser
#print axioms derivative_Zrat
#print axioms eq_of_derivative_eq_mul
#print axioms ZCser_eq_ratio
#print axioms ZCser_mul_denom
#print axioms ZCser_eq_div
#print axioms ZC_numerator_roots
#print axioms isUnit_ZCser
#print axioms X_mul_derivative_ZCser_mul_inv
#print axioms coeff_logDeriv_ZCser

#print axioms cubic_affine_pointCount_bound
#print axioms cubic_projective_pointCount_bound

#print axioms BQ_norm_le
#print axioms tower_pointCount_bound
#print axioms tower_numerator_roots

#print axioms norm_eq_sqrt_of_uniform_powerSum
#print axioms familyL_root_normSq_of_uniform_powerSum
#print axioms familyL_critical_line_of_uniform_powerSum

#print axioms chiQabc_mul
#print axioms chiQCabc_mul
#print axioms sum_etaC_mul_etaC_add
#print axioms eval_quad_third
#print axioms eval3LM_eq_zero
#print axioms sum_eta_eval3
#print axioms AQabc_eq_zero
#print axioms AQabc_zero
#print axioms AQabc_one
#print axioms AQabc_two
#print axioms LQabc_eq_poly
#print axioms LQabc_eq_familyL
#print axioms LQabc_root_normSq
#print axioms LQabc_critical_line
#print axioms LQabc_root_normSq_of_uniform_powerSum

#print axioms norm_fabc_gen
#print axioms quadraticChar_fabc_eq_chiQabc
#print axioms sum_quadraticChar_f_eq_BQ
#print axioms card_pts_fabc
#print axioms Naff_fabc_sub_card_eq_BQ
#print axioms BQabc_one
#print axioms BQabc_two
#print axioms BQabc_recurrence

#print axioms Ngen_eq
#print axioms coeff_LserG_ge_three
#print axioms TserG_mul_LserG
#print axioms TserG_eq_deriv_mul_inv
#print axioms coeff_SprimeG
#print axioms derivative_SserG
#print axioms derivative_ZserG
#print axioms derivative_ZratG
#print axioms ZserG_eq_ratio
#print axioms ZserG_mul_denom
#print axioms ZserG_numerator_roots

#print axioms chiResC_one
#print axioms chiResC_mul
#print axioms resultant_split
#print axioms chiResC_split

#print axioms resultant_eq_sign_mul_resultant_mod
#print axioms chiResC_eq_sign_mul_eta_resultant_mod
#print axioms lowPartG_smul
#print axioms sum_etaC_resultant_lowPart
#print axioms AQ_zero_of_cubic
#print axioms AQ_one_of_cubic
#print axioms AQ_eq_zero_of_cubic

#print axioms algebraMap_resultant_eq_prod_aroots
#print axioms algHom_gen_eq_aroot
#print axioms prod_embeddings_eq_prod_aroots
#print axioms norm_aeval_gen_eq_resultant

#print axioms norm_aeval_resultant
#print axioms quadraticChar_aeval_eq_chiResGen
#print axioms sum_quadraticChar_aeval_eq_BQ
#print axioms Naff_aeval_sub_card_eq_BQ

#print axioms BQ_gen_one
#print axioms BQ_gen_two
#print axioms BQ_gen_recurrence
#print axioms TserGen_mul_LserGen
#print axioms ZserGen_eq_ratio
#print axioms ZserGen_mul_denom

#print axioms splits_cubic_map
#print axioms exists_roots_cubic
#print axioms AQ_two_of_splits_cubic
#print axioms card_pts_map_ringEquiv
#print axioms card_pts_tower_eq
#print axioms BQ_tower_eq
#print axioms AQ_chiResC_int
#print axioms BQ_two_split_of_cubic
#print axioms A2_cube_eq
#print axioms A2_eq_card

#print axioms AQ_irred_two
#print axioms LQirred_eq_poly
#print axioms ZserGen_eq_Lirred_ratio
#print axioms Lirred_root_normSq
#print axioms Lirred_critical_line

#print axioms chiResC_mixed_factor
#print axioms AQ_two_mixed_factor
#print axioms chiResC_quadratic_eq_etaK
#print axioms chiResC_mixed_eq_eta_etaK
#print axioms AQ_two_mixed_eq_eta_sum

#print axioms sum_etaC_sq_sub
#print axioms sum_etaC_quadratic
#print axioms norm_root_linear
#print axioms card_adjoinRoot_quadratic
#print axioms etaC_aeval_root_linear
#print axioms sum_etaC_norm_line
#print axioms sum_fin2_reindex
#print axioms sum_etaC_erase_eq_neg
#print axioms A2_mixed_eq_card
#print axioms AQ_mixed_two
#print axioms LQmixed_eq_poly
#print axioms LserGen_eq_LmixedSer
#print axioms ZserGen_eq_Lmixed_ratio
#print axioms Lmixed_root_normSq
#print axioms Lmixed_critical_line
#print axioms BQ_eq_neg_powerSum
#print axioms Lmixed_root_normSq_of_tower_bound
#print axioms Lmixed_critical_line_of_tower_bound

#print axioms CFunc.natDegree_normPoly_le
#print axioms CFunc.poleOrder_add_le
#print axioms CFunc.poleOrder_mul_le
#print axioms CFunc.poleOrder_mul_eq
#print axioms CFunc.poleOrder_add_of_gt
#print axioms CFunc.normPoly_powFrob
#print axioms CFunc.poleOrder_powFrob_le
#print axioms CFunc.eval_mul
#print axioms CFunc.eval_powFrob
#print axioms CFunc.eval_add
#print axioms CFunc.eval_normPoly_eq
#print axioms CFunc.poleOrder_powFrob_eq
#print axioms CFunc.powFrob_add
#print axioms CFunc.powFrob_mul
#print axioms CFunc.fiberZeros_card_le_two
#print axioms CFunc.fiberZeros_card_le_rootMultiplicity
#print axioms CFunc.vanishCount_le_natDegree

#print axioms CFunc.poleOrder_smono
#print axioms CFunc.normPoly_smono_odd
#print axioms CFunc.normPoly_smono_even
#print axioms Param.card_param
#print axioms CFunc.poleOrder_Wof_le
#print axioms CFunc.poleOrder_delta_le
#print axioms CFunc.eval_Wof_cOf_eq_zero
#print axioms CFunc.Wof_cOf_ne_zero
#print axioms CFunc.exists_auxiliary
#print axioms CFunc.affCount_le_of_aux
#print axioms CFunc.affCount_le_sqrt
#print axioms CFunc.affCount_abs_le_sqrt

#print axioms BQ_two_mul_le_of_bombieri
#print axioms norm_eq_sqrt_of_even_powerSum
#print axioms quadratic_root_normSq_of_even_powerSum
#print axioms critical_line_of_root_normSq
#print axioms Lmixed_root_normSq_of_bombieri
#print axioms Lmixed_critical_line_of_bombieri

#print axioms exists_reciprocal_roots
#print axioms Lmixed_root_normSq_of_A2
#print axioms Lmixed_critical_line_of_A2
#print axioms LQirred_root_normSq_of_bombieri
#print axioms LQirred_critical_line_of_bombieri
#print axioms LQmixed_root_normSq_of_bombieri
#print axioms LQmixed_critical_line_of_bombieri
#print axioms LQsplit_root_normSq_of_bombieri
#print axioms LQsplit_critical_line_of_bombieri

#print axioms BQ_two_mul_le_of_bombieri_pow
#print axioms norm_eq_sqrt_of_eventual_powerSum
#print axioms norm_eq_sqrt_of_eventual_even_powerSum
#print axioms quadratic_root_normSq_of_eventual_even_powerSum
#print axioms Lmixed_root_normSq_of_eventual_bombieri
#print axioms Lmixed_critical_line_of_eventual_bombieri
#print axioms Lmixed_root_normSq_of_bombieri_odd
#print axioms Lmixed_critical_line_of_bombieri_odd

#print axioms LQcubic_root_normSq
#print axioms LQcubic_critical_line
#print axioms cubic_functionField_RH

#print axioms CFunc.natDegree_f_mul_sq_gen
#print axioms CFunc.normPoly_eq_zero_iff_gen
#print axioms CFunc.natDegree_normPoly_le_gen
#print axioms CFunc.poleOrder_le_of_deg_le_gen
#print axioms CFunc.two_mul_natDegree_le_poleOrder_gen
#print axioms CFunc.natDegree_B_add_le_poleOrder_gen
#print axioms CFunc.poleOrder_add_le_gen
#print axioms CFunc.poleOrder_add_of_gt_gen
#print axioms CFunc.poleOrder_sum_le_of_forall_le_gen
#print axioms CFunc.poleOrder_sum_eq_of_dominant_gen

#print axioms ParamG.card_paramG
#print axioms CFunc.poleOrder_smonoG
#print axioms poleOrder_deltaG_le
#print axioms poleOrder_WofG_le
#print axioms eval_WofG_eq_zero
#print axioms WofG_ne_zero

#print axioms aux_dim_lt
#print axioms aux_poleBound
#print axioms exists_auxiliary_gen
#print axioms CFunc.fiberZeros_card_le_rootMultiplicity_gen
#print axioms CFunc.vanishCount_le_natDegree_gen
#print axioms CFunc.affCount_le_of_aux_gen
#print axioms CFunc.affCount_le_sqrt_gen
#print axioms CFunc.affCount_abs_le_sqrt_gen

#print axioms BQ_two_mul_le_of_bombieri_gen_pow
#print axioms BQ_two_mul_le_of_bombieri_gen
#print axioms BQ_two_mul_le_of_bombieri_gen_eventual

#print axioms norm_sum_range_geom_le
#print axioms norm_le_sqrt_of_powerSum_bound
#print axioms norm_le_sqrt_of_even_powerSum_bound

#print axioms resultant_add_mul_of_monic
#print axioms card_monic_natDegree
#print axioms monic_divByMonic
#print axioms monic_add_mul_monic
#print axioms natDegree_add_mul_monic
#print axioms monicParamEquiv
#print axioms scaleEquiv
#print axioms sum_quadChar_resultant_eq_zero
#print axioms sum_quadChar_resultant_eq_zero_genus

#print axioms sum_monicFinsetQ
#print axioms AQ_chiResC_eq
#print axioms AQ_chiResC_eq_zero
#print axioms coeff_LPoly
#print axioms natDegree_LPoly_le
#print axioms coeff_zero_LPoly
#print axioms coeff_RPoly
#print axioms natDegree_RPoly
#print axioms monic_RPoly
#print axioms reverse_RPoly
#print axioms reverse_X_sub_C
#print axioms reverse_prod_X_sub_C
#print axioms card_roots_RPoly
#print axioms reverse_RPoly_eq_prod
#print axioms LPoly_eq_prod_roots
#print axioms coeff_Lser
#print axioms coe_prod_one_sub
#print axioms Lser_eq_Lprod_roots
#print axioms coeff_Pser
#print axioms Lprod_mul_Pser
#print axioms sum_range_succ_eq_sum_Icc
#print axioms sum_antidiag_eq_sum_Icc
#print axioms Lser_mul_Bser
#print axioms Pser_roots_eq
#print axioms sum_pow_roots
#print axioms coeff_Lser_gen
#print axioms Lser_mul_Bser_gen
#print axioms Pser_roots_eq_gen
#print axioms sum_pow_roots_gen

#print axioms list_sum_get_eq_multiset_sum
#print axioms sum_alphaFam_pow
#print axioms norm_powerSum_alphaFam_le
#print axioms norm_alphaFam_le_sqrt
#print axioms LPoly_eval_eq_prod
#print axioms LPoly_root_norm_ge
#print axioms roots_prod_eq

#print axioms norm_multiset_prod
#print axioms prod_norm_alphaFam
#print axioms prod_le_pow_card_real
#print axioms eq_of_prod_eq_pow_of_le
#print axioms norm_alphaFam_eq_sqrt_of_prod
#print axioms norm_roots_prod_eq
#print axioms LPoly_root_normSq_eq
#print axioms LPoly_critical_line
#print axioms LPoly_critical_line_of_AQ

#print axioms etaQ_mul
#print axioms etaQ_sq
#print axioms quadraticChar_inv
#print axioms sum_etaQ_eq_zero
#print axioms sum_etaQ_erase_zero
#print axioms qGauss_zero
#print axioms qGauss_eq_eta_mul
#print axioms sum_psi_erase_zero
#print axioms qGauss_sq

#print axioms coeff_finset_sum
#print axioms coeff_interpolate_top
#print axioms coeff_top_eq_sum_lagWeight
#print axioms coeff_top_eq_one_iff
#print axioms evalEquiv
#print axioms resultant_split_prod

#print axioms AddChar.map_finset_sum
#print axioms delta_sum
#print axioms sum_hyperplane_prod_eta
#print axioms etaQ_prod
#print axioms etaQ_neg
#print axioms etaQ_pow
#print axioms etaQ_pow_of_odd
#print axioms qGauss_one_eq_sum_erase
#print axioms sum_psi_neg_mul_eta
#print axioms sum_psi_gauss_prod
#print axioms sum_hyperplane_value

#print axioms monicEquivHyperplane
#print axioms AQ_split_eq
#print axioms norm_etaQ_of_ne_zero
#print axioms AQ_split_abs

#print axioms etaQ_pow_of_even
#print axioms sum_etaQ_pow
#print axioms sum_psi_gauss_prod_even
#print axioms sum_hyperplane_value_even

#print axioms AQ_split_eq_gen
#print axioms AQ_split_abs_even

#print axioms monicScaleEquiv
#print axioms resultant_C_mul_eq_pow
#print axioms sum_monic_etaQ_resultant
#print axioms sum_degreeLT_resultant_eq
#print axioms sum_degreeLT_resultant_eq'
#print axioms sum_degreeLT_resultant_eq_even

#print axioms resultant_add_mul_of_monic_even
#print axioms AQ_chiResC_eq_zero_of_even
#print axioms sum_AQ_eq_zero_of_even

#print axioms natDegree_lt_of_mem_degreeLT
#print axioms sum_degreeLT_eq_zero_of_witness
#print axioms AQ_chiResC_eq_zero_of_witness
#print axioms sum_AQ_eq_zero_of_witness

#print axioms exists_monic_irreducible_dvd
#print axioms quadraticChar_aeval_gen_eq_chiRes
#print axioms exists_chiRes_eq_neg_one
#print axioms exists_monic_chiRes_eq_neg_one
#print axioms resultant_mul_right_nat
#print axioms exists_witness_etaQ
#print axioms sum_AQ_eq_zero_of_squarefree_even

#print axioms card_pts_tower_eq_gen
#print axioms BQ_tower_eq_gen

#print axioms coeff_mul_P_eq
#print axioms eq_of_mul_P_eq
#print axioms coeff_zero_Lprod
#print axioms coeff_top_Lprod
#print axioms coeff_Pser_map_pow

#print axioms exists_addChar_ne_one
#print axioms coeff_top_Lprod_gen
#print axioms Pser_map_pow_eq_Pser_roots
#print axioms AQ_abs_of_split_extension

#print axioms norm_AQ_leading_of_squarefree
#print axioms AQ_split_abs_even
#print axioms sum_hyperplane_value_even
#print axioms Lser_mul_Pser_roots_gen
#print axioms Pser_map_pow_eq_Pser_roots_gen
#print axioms AQ_abs_of_split_extension_even
#print axioms norm_AQ_leading_of_squarefree_even
#print axioms eval_one_LPoly
#print axioms eval_one_RPoly
#print axioms eval_one_RPoly_eq_zero
#print axioms norm_multiset_prod_le_pow_card
#print axioms eq_of_multiset_prod_eq_pow_card
#print axioms norm_alphaFam_eq_sqrt_even
#print axioms LPoly_root_normSq_eq_even
#print axioms LPoly_critical_line_even
#print axioms sum_alphaFam_pow_two_mul
#print axioms norm_alphaFam_le_sqrt_even
#print axioms normSq_LPoly_root_general_even
#print axioms LPoly_critical_line_general_even
#print axioms affCount_comp_X_add_C
#print axioms normPoly_eq_zero_of_squarefree
#print axioms exists_card_eq_prime_pow
#print axioms normSq_LPoly_root_general
#print axioms LPoly_critical_line_general

#print axioms norm_le_sqrt_of_eventual_powerSum_bound
#print axioms norm_le_sqrt_of_eventual_even_powerSum_bound
#print axioms norm_powerSum_alphaFam_le_eventual
#print axioms norm_alphaFam_le_sqrt_uncond

#print axioms norm_BQ_le_gen
#print axioms hasseWeil_affine_gen
#print axioms hasseWeil_projective_gen
#print axioms hasseWeil_affine_base
#print axioms hasseWeil_projective_base

#print axioms geomOne_eq_inv
#print axioms geomGeom_eq_inv
#print axioms zeta_deriv_pointCount
#print axioms zeta_zero_RH
#print axioms zeta_critical_line

#print axioms coeff_one_eq_derivative_coeff_zero
#print axioms monic_comp_X_add_C
#print axioms natDegree_comp_X_add_C
#print axioms coeff_one_comp_X_add_C
#print axioms eval_invTrans_mul_pow
#print axioms eval_invTrans
#print axioms natDegree_invTrans
#print axioms coeff_zero_invTrans
#print axioms eval_zero_invTrans
#print axioms derivative_ne_zero_of_root_of_squarefree
#print axioms affCount_invTrans

#print axioms BQ_two_mul_le_of_bombieri_even

#print axioms norm_alphaFam_le_sqrt_uncond_even
#print axioms normSq_LPoly_root_uncond_even
#print axioms LPoly_critical_line_uncond_even
#print axioms BQ_two_mul_le_uncond_even

#print axioms normSq_LPoly_root_hyperelliptic
#print axioms LPoly_critical_line_hyperelliptic

-- 特征二 Artin–Schreier：迹判据与纤维计数（逻辑块 F1-a/F1-b）
#print axioms ArtinSchreier.sq_add_self_eq_zero_iff
#print axioms ArtinSchreier.sq_add_self_add
#print axioms ArtinSchreier.card_fiber
#print axioms ArtinSchreier.tr2_sq
#print axioms ArtinSchreier.tr2_self_add
#print axioms ArtinSchreier.ker_asLin
#print axioms ArtinSchreier.range_asLin_eq_ker_tr2
#print axioms ArtinSchreier.exists_sq_add_self_iff
#print axioms ArtinSchreier.card_fiber_tr2

-- 特征二 Artin–Schreier：Gauss 和平方根界（逻辑块 F1-c）
#print axioms ArtinSchreier.Qh_add
#print axioms ArtinSchreier.Bh_add_left
#print axioms ArtinSchreier.tr2_nondegenerate
#print axioms ArtinSchreier.radical_subset_root
#print axioms ArtinSchreier.root_card_le
#print axioms ArtinSchreier.inner_sum_eq
#print axioms ArtinSchreier.sq_sum_eq
#print axioms ArtinSchreier.gauss_sum_bound

-- 特征二 Artin–Schreier：点数公式与 Hasse–Weil 界（逻辑块 F1-d）
#print axioms ArtinSchreier.affine_card
#print axioms ArtinSchreier.hasseWeil_affine
#print axioms ArtinSchreier.hasseWeil_affine_two_g

-- 对角曲线 F2-b：Gauss/Jacobi 和模长
#print axioms norm_gaussSum
#print axioms norm_jacobiSum

-- 对角曲线 F2-a：F₇ 实算锚点
#print axioms DiagonalF7.cube_set_F7
#print axioms DiagonalF7.fiber_cube_F7
#print axioms DiagonalF7.card_affine_F7
#print axioms DiagonalF7.card_projective_F7

-- 对角曲线 F2-c1：三阶/四阶特征（逻辑块 CubicQuarticChar）
#print axioms exists_cubic_char
#print axioms exists_quartic_char
#print axioms cubic_char_pow_three
#print axioms quartic_char_pow_four
#print axioms cubic_geom_sum

-- 偶数次 Stepanov 单项式序列（逻辑块 HyperellipticEven）
#print axioms natDegree_X_pow_sub_even
#print axioms CFunc.normPoly_shift
#print axioms CFunc.poleOrder_smonoE
#print axioms CFunc.poleOrder_smonoE_strictMono
#print axioms CFunc.normPoly_smonoE_ne_zero

-- Kummer 纤维计数（逻辑块 G3a）
#print axioms Kummer.card_ker_powEnd
#print axioms Kummer.card_pow_eq_a
#print axioms Kummer.card_kummer_fiber

-- Kummer 特征和恒等式（逻辑块 G3b）
#print axioms Kummer.sum_subgroup_eq_zero
#print axioms Kummer.card_Xm
#print axioms Kummer.mem_range_powEnd_iff_forall_Xm
#print axioms Kummer.kummer_fiber_char_sum

-- Kummer 覆盖点数分解（逻辑块 G4）
#print axioms Kummer.kummer_affine_decomp

-- Kummer 平凡项消去（逻辑块 G4b）
#print axioms Kummer.charSum_one
#print axioms Kummer.kummer_affine_decomp'
#print axioms Kummer.zeroCount_le_degree

-- 对角曲线特征纤维恒等式（逻辑块 F2-c2）
#print axioms Diagonal.ne_one_of_orderOf_eq_three
#print axioms Diagonal.apply_eq_one_of_cube
#print axioms Diagonal.cube_of_apply_eq_one
#print axioms Diagonal.fiber_cube_char

-- 对角曲线的 Jacobi 展开（逻辑块 F2-c3）
#print axioms Diagonal.quartic_geom_sum
#print axioms Diagonal.orderOf_toUnitHom_eq_of_generator
#print axioms Diagonal.fiber_fourth_char
#print axioms Diagonal.sum_cubic_fourth_jacobi

-- 对角曲线仿射点数 Weil 界（逻辑块 F2-c4）
#print axioms Diagonal.exists_addChar_ne_one
#print axioms Diagonal.apply_neg_one_eq_one_of_orderOf_three
#print axioms Diagonal.orderOf_sq_of_orderOf_three
#print axioms Diagonal.sum_cubic_x4_sub_one
#print axioms Diagonal.norm_jacobiSum_pow
#print axioms Diagonal.diagonal_affine_bound

-- 对角曲线射影装配与存在性（逻辑块 F2-d）
#print axioms Diagonal.diagonal_projective_bound
#print axioms Diagonal.exists_diagonal_bound

-- 二次特征与平方纤维（逻辑块 F2-e1）
#print axioms Diagonal.quadCharC_apply
#print axioms Diagonal.quadCharC_neg_one
#print axioms Diagonal.two_ne_zero_of_not_isSquare_neg_one
#print axioms Diagonal.card_sq_eq

-- 四次纤维计数（逻辑块 F2-e2a）
#print axioms Diagonal.ringChar_ne_two_of_two_ne_zero
#print axioms Diagonal.natCard_eq_filter_card
#print axioms Diagonal.card_x4_eq

-- q ≡ 3 (mod 4) 情形的 2√q 界（逻辑块 F2-e2b）
#print axioms Diagonal.quadCharC_mul_self
#print axioms Diagonal.quadCharC_ne_one
#print axioms Diagonal.mul_quadCharC_ne_one
#print axioms Diagonal.sum_cubic_x4_sub_one_quad
#print axioms Diagonal.diagonal_affine_bound_quad

-- 3 ∤ q−1 情形的精确点数（逻辑块 F2-f）
#print axioms Diagonal.gcd_three_card_sub_one
#print axioms Diagonal.cube_injective_units
#print axioms Diagonal.card_cube_eq_one
#print axioms Diagonal.sum_cube_fiber_eq_card
#print axioms Diagonal.diagonal_projective_bound_of_three_not_dvd

-- −1 平方性与统一界（逻辑块 F2-g）
#print axioms Diagonal.four_dvd_of_isSquare_neg_one
#print axioms Diagonal.isSquare_neg_one_of_four_dvd
#print axioms Diagonal.isSquare_neg_one_iff_four_dvd
#print axioms Diagonal.diagonal_projective_bound_odd_char

-- 特征 2 情形与全有限域统一界（逻辑块 F2-h）
#print axioms Diagonal.four_injective_of_char_two
#print axioms Diagonal.sum_cubic_x4_sub_one_eq_zero_of_char_two
#print axioms Diagonal.diagonal_affine_eq_card_of_char_two
#print axioms Diagonal.diagonal_projective_bound_all

-- 一般次幂纤维与几何和（逻辑块 F3-a）
#print axioms PowerFiber.geom_sum_range_eq_zero
#print axioms PowerFiber.geom_sum_range_dichotomy
#print axioms PowerFiber.apply_eq_one_of_pow
#print axioms PowerFiber.pow_of_apply_eq_one
#print axioms PowerFiber.fiber_pow_char

-- Fermat 型 Jacobi 展开（逻辑块 F3-b）
#print axioms PowerFiber.Icc_one_pred_eq_erase_range
#print axioms PowerFiber.sum_pow_sub_jacobi

-- Fermat 曲线 Weil 界（逻辑块 F3-c）
#print axioms PowerFiber.apply_ne_zero
#print axioms PowerFiber.norm_apply_eq_one
#print axioms PowerFiber.norm_sum_pow_sub_le
#print axioms PowerFiber.fermat_affine_bound

-- Kummer 扭特征的欧拉系数读数（逻辑块 G5a）
#print axioms Kummer.kummerChar_apply_unit
#print axioms Kummer.kummerChar_zero
#print axioms Kummer.kummerRes_one
#print axioms Kummer.kummerRes_mul
#print axioms Kummer.kummerChar_norm_eq_res_pow
#print axioms Kummer.sum_kummerChar_norm_eq_BQ

-- 扭子群的范数提升双射与特征和桥（逻辑块 G5b）
#print axioms Kummer.compNorm_pow
#print axioms Kummer.compNorm_injective
#print axioms Kummer.card_Xm_of_card_pow
#print axioms Kummer.XmNormEquiv_apply
#print axioms Kummer.sum_Xm_eq_sum_compNorm
#print axioms Kummer.sum_charSumK_eq_sum_BQ

-- Kummer 点数误差的 Euler 系数表达式（逻辑块 G5c）
#print axioms Kummer.kummerChar_one
#print axioms Kummer.eval_map_eq_aeval
#print axioms Kummer.charSum_eq_sum_charAt
#print axioms Kummer.charAt_one_eq
#print axioms Kummer.kummer_pointError_eq_sum_BQ

-- 三点覆盖的 L 因子线性化（逻辑块 K1）
#print axioms Kummer.resultant_x_mul_x_sub_one
#print axioms Kummer.kummerRes_threePoint
#print axioms Kummer.monicFinsetQ_add_low
#print axioms Kummer.AQ_threePoint_eq_zero
#print axioms Kummer.AQ_zero
#print axioms Kummer.BQ_of_AQ_zero

-- 三点覆盖的分子零点与 ζ 形式 RH（逻辑块 K2a）
#print axioms Kummer.AQ_one_threePoint_eq
#print axioms Kummer.pow_two_ne_one_of_Xm
#print axioms Kummer.kummerChar_sq_ne_one
#print axioms Kummer.norm_AQ_one_threePoint
#print axioms Kummer.LKpoly_eval_zero_normSq
#print axioms Kummer.zetaFunK_eq_zero_iff
#print axioms Kummer.zetaFunK_zero_RH
#print axioms Kummer.zetaFunK_critical_line

-- 三点覆盖的 zeta 闭式（逻辑块 K2b）
#print axioms Kummer.derivative_prod_eq_mul_sum
#print axioms Kummer.derivative_linear
#print axioms Kummer.derivative_linear_eq_mul
#print axioms Kummer.derivative_LKser
#print axioms Kummer.BQ_threePoint_eq
#print axioms Kummer.SKderiv_eq
#print axioms Kummer.derivative_SSKser
#print axioms Kummer.derivative_ZKser
#print axioms Kummer.derivative_ZratK
#print axioms Kummer.ZKser_eq_ratio
#print axioms Kummer.ZKser_mul_denom

-- 三点覆盖：zeta 系数的逐层点数解释（逻辑块 K3）
#print axioms Kummer.NaffK_eq_NK

-- 一般三点指数：结式与读数（逻辑块 K4a）
#print axioms Kummer.resultant_X_pow
#print axioms Kummer.resultant_X_sub_one_pow
#print axioms Kummer.resultant_x_pow_mul_x_sub_one_pow
#print axioms Kummer.kummerRes_x_pow

-- 一般三点指数：A_n 消失与 A_1 模长（逻辑块 K4b）
#print axioms Kummer.kummerChar_pow_ne_one
#print axioms Kummer.pow_ne_one_of_coprime
#print axioms Kummer.AQ_x_pow_eq_zero
#print axioms Kummer.AQ_one_x_pow_eq
#print axioms Kummer.norm_AQ_one_x_pow

-- 参数化三点覆盖与一般指数族 RH（逻辑块 K5a）
#print axioms Kummer.LKpolyG_eval_zero_normSq
#print axioms Kummer.zetaFunG_eq_zero_iff
#print axioms Kummer.zetaFunG_zero_RH
#print axioms Kummer.zetaFunG_critical_line
#print axioms Kummer.threePoint_general_hnorm
#print axioms Kummer.threePoint_general_zeta_zero_RH
#print axioms Kummer.threePoint_general_critical_line

-- 参数化 zeta 闭式与逐层点数（逻辑块 K5b）
#print axioms Kummer.derivative_LKserG
#print axioms Kummer.BQG_eq
#print axioms Kummer.SKderivG_eq
#print axioms Kummer.ZKserG_eq_ratio
#print axioms Kummer.ZKserG_mul_denom
#print axioms Kummer.NaffK_eq_NKG
#print axioms Kummer.threePoint_general_AQ_zero
#print axioms Kummer.threePoint_general_ZKser_eq_ratio

-- 有理函数域 P^1 的 Euler 乘积（逻辑块 E1）
#print axioms AQ_one_eq
#print axioms BQ_one_eq
#print axioms sum_divisors_irrMonic_card

-- 一般乘法特征的 Euler 乘积（逻辑块 E2）
#print axioms AQ_zero_eq_one
#print axioms derivative_Lser
#print axioms derivative_Bser
#print axioms derivative_expBser
#print axioms constantCoeff_expBser
#print axioms constantCoeff_Lser
#print axioms Lser_eq_exp_Bser

-- 三点覆盖 zeta 的显式 Euler 乘积（逻辑块 E3）
#print axioms Kummer.Lfactor_eulerProduct
#print axioms Kummer.BcharSer_one_eq
#print axioms Kummer.SSKserG_eq_euler
#print axioms Kummer.ZKserG_eq_eulerProduct

-- 基本特征的 Euler 乘积实例（逻辑块 E4）
#print axioms P1_zeta_eulerProduct
#print axioms chiQC_eulerProduct

-- 分裂情形的结构引理 S1
#print axioms Kummer.resultant_prod_X_sub_C
#print axioms Kummer.kummerChar_resultant_prod

-- 分裂模的 Euler 系数消失（逻辑块 S2）
#print axioms Kummer.monicFinsetQ_add_C_mul
#print axioms Kummer.sum_prod_eval_eq_zero
#print axioms Kummer.AQ_kummer_split_eq_zero

-- r=3,m=3 恒等式基础件（逻辑块 S3）
#print axioms Kummer.kummerChar_scale_prod_three
#print axioms Kummer.poly_eq_zero_of_three_roots

-- r=3,m=3 分裂三次的 Jacobi 恒等式（逻辑块 S4）
#print axioms Kummer.kummerChar_pow_three
#print axioms Kummer.kummerChar_neg_one_eq_one_of_pow_three
#print axioms Kummer.AQ_one_split_cubic_eq_sum
#print axioms Kummer.one_add_AQ_one_split_cubic_eq_jacobi
#print axioms Kummer.norm_one_add_AQ_one_split_cubic

-- r=3,m=3 的 Vandermonde 求值双射（逻辑块 S5a）
#print axioms Kummer.kummerChar_cube_eq_one
#print axioms Kummer.kummerChar_scale_prod_finset
#print axioms Kummer.kummerChar_ne_one
#print axioms Kummer.sum_degreeLT_split_eq_zero

-- r=3,m=3 的缩放轨道分解（逻辑块 S5b-1）
#print axioms Kummer.sigmaMonicEquiv
#print axioms Kummer.scaleMap_injective
#print axioms Kummer.scaleMap_surjective
#print axioms Kummer.scaleEquiv
#print axioms Kummer.sum_scale_orbit

-- r=3,m=3 的 A_0+A_1+A_2=0（逻辑块 S5b-2）
#print axioms Kummer.sigmaMonicEquiv_snd
#print axioms Kummer.sum_MonicLt3_eq_AQ
#print axioms Kummer.AQ_zero_add_one_add_two_split

-- r=3,m=3 的仿射 L 因子（逻辑块 S5c-1）
#print axioms Kummer.norm_one_add_AQ_one_split_cubic_finset
#print axioms Kummer.LaffSplit_factor
#print axioms Kummer.LaffSplit_root

-- 二次 L 因子的 zeta 闭式（逻辑块 S5c-2a）
#print axioms Kummer.BQ_quadratic_of_AQ_zero
#print axioms Kummer.coeff_LserQuad
#print axioms Kummer.LserQuad_mul_BserK
#print axioms Kummer.LserQuad
#print axioms Kummer.BserK
#print axioms Kummer.derivative_LKserQuad
#print axioms Kummer.SKderivG_eq_quad
#print axioms Kummer.derivative_ZratQuad
#print axioms Kummer.ZKserG_eq_ratio_quad

-- r=3 分裂三次的 zeta 闭式与临界线（逻辑块 S5c-2b）
#print axioms Kummer.AQ_split_cubic_eq_zero
#print axioms Kummer.ZKserG_split_cubic_eq_ratio
#print axioms Kummer.coe_LaffSplit_eq_LserQuad
#print axioms Kummer.coe_LKpolyQuad
#print axioms Kummer.ZKserG_split_cubic_eq_poly
#print axioms Kummer.LKpolyQuad_eval_zero_normSq
#print axioms Kummer.zetaFunQuad_eq_zero_iff
#print axioms Kummer.zetaFunQuad_zero_RH
#print axioms Kummer.zetaFunQuad_critical_line

-- 范数特征正交性（逻辑块 S5d-0）
#print axioms Kummer.kummerNormChar
#print axioms Kummer.kummerNormChar_apply_unit
#print axioms Kummer.kummerNormChar_ne_one
#print axioms Kummer.sum_kummerNormChar_eq_zero

-- 不可约三次的 Euler 系数消失（逻辑块 S5d-1）
#print axioms Kummer.kummerNormChar_apply
#print axioms Kummer.sum_degreeLT_resultant_cubic_eq_zero
#print axioms Kummer.AQ_cubic_irreducible_eq_zero

-- 一般三次的 A_0+A_1+A_2=0（逻辑块 S5d-2a）
#print axioms Kummer.kummerChar_resultant_comm_monic
#print axioms Kummer.kummerChar_resultant_scale
#print axioms Kummer.sum_MonicLt3_eq_AQ_gen
#print axioms Kummer.sum_scale_orbit_resultant
#print axioms Kummer.AQ_zero_add_one_add_two_of_sum_zero
#print axioms Kummer.sum_degreeLT_resultant_cubic_eq_zero_of_irreducible
#print axioms Kummer.AQ_zero_add_one_add_two_cubic_irreducible

-- 不可约三次的模长 ‖1+A_1‖=√q（逻辑块 S5d-2b）
#print axioms Kummer.kummerNormCharUnit
#print axioms Kummer.kummerChar_kummerNormCharUnit
#print axioms Kummer.kummerNormCharUnit_pow_three
#print axioms Kummer.kummerNormCharUnit_ne_one
#print axioms Kummer.AQ_one_map_eq_BQ_three
#print axioms Kummer.BQ_three_cubic_irreducible
#print axioms Kummer.norm_one_add_AQ_one_cubic_irreducible

-- 不可约三次的 zeta 闭式与临界线（逻辑块 S5d-3）
#print axioms Kummer.quad_factor_of_sum_zero
#print axioms Kummer.quad_factor_root
#print axioms Kummer.LKpolyCubic_factor
#print axioms Kummer.LKpolyCubic_eval_zero_normSq
#print axioms Kummer.coe_LKpolyCubic
#print axioms Kummer.ZKserG_cubic_irreducible_eq_ratio
#print axioms Kummer.ZKserG_cubic_irreducible_eq_poly
#print axioms Kummer.zetaFunCubic_eq_zero_iff
#print axioms Kummer.zetaFunCubic_zero_RH
#print axioms Kummer.zetaFunCubic_critical_line
-- 三次 L 因子的幂和机器与 zeta 闭式（逻辑块 S6a）
#print axioms Kummer.BQ_cubic_of_AQ_zero
#print axioms Kummer.coeff_LserCubic
#print axioms Kummer.LserCubic_mul_BserK
#print axioms Kummer.derivative_LKserCubic
#print axioms Kummer.SKderivG_eq_cubic
#print axioms Kummer.derivative_ZratCubic
#print axioms Kummer.ZKserG_eq_ratio_cubic

-- 三次 L 因子的临界线装配（逻辑块 S6b）
#print axioms cubicLp_root_normSq_of_prod
#print axioms cubicLp_root_normSq_of_leading
#print axioms cubicLp_critical_line

-- 分裂四次模的首项系数（逻辑块 S6c）
#print axioms Kummer.mulChar_prod
#print axioms Kummer.mulChar_inv_apply_eq_inv
#print axioms Kummer.sum_hyperplane_prod_mulChar
#print axioms Kummer.sum_mul_psi_eq_inv_mul_gaussSum
#print axioms Kummer.sum_psi_neg_mul_char
#print axioms Kummer.sum_psi_gauss_prod_quartic
#print axioms Kummer.AQ_split_eq_cubic
#print axioms Kummer.norm_AQ_three_split_quartic
#print axioms Kummer.cubicLp_root_normSq_split_quartic

-- 分裂四次的 Euler 系数消失与三次 L zeta 闭式（逻辑块 S6d）
#print axioms Kummer.AQ_quartic_split_eq_zero
#print axioms Kummer.ZKserG_eq_ratio_cubic_split_quartic

-- 分裂任意次数模的首项系数（逻辑块 S6e）
#print axioms Kummer.sum_psi_gauss_prod_gen
#print axioms Kummer.AQ_split_eq_gen
#print axioms Kummer.inv_mul_pow_sqrt_mul_sqrt
#print axioms Kummer.norm_AQ_leading_split_gen
#print axioms Kummer.kummerChar_pow_eq_self_of_mod
#print axioms Kummer.norm_AQ_leading_split_cubic
#print axioms normSq_eq_inv_of_split_prod

-- 任意次数 L 因子的 zeta 闭式（逻辑块 S6f）
#print axioms Kummer.coeff_LpolyGenR
#print axioms Kummer.coeff_LserGenR
#print axioms Kummer.LserGenR_mul_BserK
#print axioms Kummer.derivative_LKserGenR
#print axioms Kummer.derivative_ZratGenR
#print axioms Kummer.ZKserG_eq_ratio_gen
#print axioms Kummer.ZKserG_eq_ratio_split_gen

-- Kummer 扭 L 的逆序多项式与分裂覆盖条件 RH（逻辑块 S6g）
#print axioms Kummer.RpolyK
#print axioms Kummer.coeff_RpolyK
#print axioms Kummer.natDegree_RpolyK
#print axioms Kummer.monic_RpolyK
#print axioms Kummer.reverse_RpolyK
#print axioms Kummer.reverse_RpolyK_eq_prod
#print axioms Kummer.LpolyK_eval_eq_prod
#print axioms Kummer.roots_prod_eq_K
#print axioms Kummer.norm_roots_prod_K
#print axioms Kummer.prod_norm_alphaFamK
#print axioms Kummer.eval_eq_prod_alphaFamK
#print axioms Kummer.LpolyGenR_root_normSq_of_split_upper
#print axioms Kummer.LpolyGenR_critical_line_of_split_upper

-- 幂和桥与分裂覆盖根上界（逻辑块 S6h）
#print axioms Kummer.LpolyK_eq_prod
#print axioms Kummer.LserGenR_eq_Lprod_roots
#print axioms Kummer.Pser_roots_eq_K
#print axioms Kummer.sum_pow_roots_K
#print axioms Kummer.sum_pow_alphaFamK
#print axioms Kummer.norm_alphaFamK_le_sqrt_of_powerSum_bound
#print axioms Kummer.LpolyGenR_root_normSq_of_powerSum_bound_split
#print axioms Kummer.LpolyGenR_critical_line_of_powerSum_bound_split

-- 任意首一 D 的 Euler 系数消失（逻辑块 S7a）
#print axioms Kummer.scaleLT
#print axioms Kummer.resultant_C_mul_eq
#print axioms Kummer.sum_degreeLT_resultant_eq_zero_of_pow_ne_one
#print axioms Kummer.AQ_eq_zero_of_monic_of_pow_ne_one
#print axioms Kummer.AQ_eq_zero_of_monic_of_mod

-- 一般 m 在 gcd(m,d)=1 下的 Euler 系数消失（逻辑块 S90）
#print axioms Kummer.AQ_eq_zero_of_monic_of_coprime

-- 任意首一四次模的三次 L zeta 闭式（逻辑块 S7b）
#print axioms Kummer.ZKserG_eq_ratio_monic_of_mod
#print axioms Kummer.ZKserG_eq_ratio_monic_quartic

-- Kummer 扭特征的 Euler 系数塔对齐（逻辑块 S7c-1）
#print axioms Kummer.BQ_tower_eq_gen_kummer

-- 不可约四次首项系数的基变换下降（逻辑块 S7c-2）
#print axioms Kummer.kummerNormXm
#print axioms Kummer.Pser_map_pow_eq_Pser_roots_K
#print axioms Kummer.norm_AQ_three_of_base_change_quartic

-- 不可约四次的首项系数与条件 RH（逻辑块 S7d）
#print axioms Kummer.splits_quartic_map
#print axioms Kummer.exists_roots_quartic
#print axioms Kummer.norm_AQ_three_quartic_irreducible
#print axioms Kummer.LpolyGenR_root_normSq_of_quartic_upper
#print axioms Kummer.LpolyGenR_root_normSq_quartic_of_split_cert

-- 三次 Stepanov 基础设施：四分类与根计数归约（逻辑块 S8a）
#print axioms omega3_sq_add
#print axioms omega3_ne_one
#print axioms norm_omega3
#print axioms cube_root_trichotomy
#print axioms zeta_ne_zero
#print axioms zeta_sq_ne_one
#print axioms zeta_sq_ne_self
#print axioms sum_cubicChar_eq_rootCount
#print axioms cubic_rootCount_partition
#print axioms abs_cubic_sum_le
#print axioms abs_cubicChar_sum_le_of_rootCount

-- y³ = D(x) 的 Bombieri 基础模型（逻辑块 S8b-1）
#print axioms cube_prod_identity
#print axioms CFunc3.eval_mul_zeta
#print axioms CFunc3.eval_normPoly_eq_prod
#print axioms CFunc3.eval_normPoly_eq_zero
#print axioms CFunc3.natDegree_cube
#print axioms CFunc3.natDegree_D_mul_cube
#print axioms CFunc3.natDegree_D_sq_mul_cube
#print axioms CFunc3.cross_degree_lt
#print axioms CFunc3.natDegree_add_eq_max_of_ne
#print axioms CFunc3.natDegree_add_three_eq_max
#print axioms CFunc3.natDegree_normPoly_le
#print axioms CFunc3.poleOrder_le_of_deg_le
#print axioms CFunc3.natDegree_cross
#print axioms CFunc3.add_three_ne_zero_of_ne
#print axioms CFunc3.normPoly_eq_zero_iff
#print axioms CFunc3.fiberZeros_card_le_three

-- y³ = D(x) 的函数运算与极点阶乘法上界（逻辑块 S8b-2a）
#print axioms CFunc3.eval_add
#print axioms CFunc3.eval_neg
#print axioms CFunc3.eval_smul
#print axioms CFunc3.eval_mul
#print axioms CFunc3.normPoly_smul
#print axioms CFunc3.normPoly_mul
#print axioms CFunc3.poleOrder_smul_le
#print axioms CFunc3.poleOrder_mul_le

-- 极点阶加法上界与分量次数下界（逻辑块 S8b-2b）
#print axioms CFunc3.natDegree_cross_le
#print axioms CFunc3.poleOrder_eq_max_of_ne
#print axioms CFunc3.three_mul_natDegree_le_poleOrder
#print axioms CFunc3.four_add_three_mul_natDegree_le_poleOrder
#print axioms CFunc3.eight_add_three_mul_natDegree_le_poleOrder
#print axioms CFunc3.natDegree_mul_three_le
#print axioms CFunc3.natDegree_mul_four_le
#print axioms CFunc3.natDegree_three_mul_D_le
#print axioms CFunc3.natDegree_three_mul_D_sq_le
#print axioms CFunc3.normPoly_add
#print axioms CFunc3.poleOrder_add_le

-- Frobenius 扭幂的曲线读数与极点阶上界（逻辑块 S8b-2c）
#print axioms CFunc3.eval_powFrob
#print axioms CFunc3.poleOrder_powFrob_le

-- y³ = D(x) 的极点阶参数空间（逻辑块 S8b-3a）
#print axioms Param3.card_degreeLT
#print axioms Param3.dims_sum
#print axioms Param3.card_param3
#print axioms Param3.mem_a
#print axioms Param3.mem_b
#print axioms Param3.mem_c
#print axioms Param3.toCFunc_injective
#print axioms Param3.poleOrder_toCFunc_le
#print axioms Param3.toCFunc_ofCFunc

-- y³ = D(x) 的单项式基与极点阶（逻辑块 S8b-3b）
#print axioms CFunc3.smonoWeight_strictMono
#print axioms CFunc3.poleOrder_monoA
#print axioms CFunc3.poleOrder_monoB
#print axioms CFunc3.poleOrder_monoC
#print axioms CFunc3.poleOrder_smono3

-- 极点阶工具箱与单项式扭幂（逻辑块 S8b-3c1）
#print axioms CFunc3.normPoly_neg
#print axioms CFunc3.poleOrder_neg
#print axioms CFunc3.poleOrder_zero
#print axioms CFunc3.poleOrder_mul_eq
#print axioms CFunc3.poleOrder_sum_le_of_forall_le
#print axioms CFunc3.poleOrder_powFrob_monoA
#print axioms CFunc3.poleOrder_powFrob_monoB
#print axioms CFunc3.poleOrder_powFrob_monoC
#print axioms CFunc3.poleOrder_powFrob_smono3

-- δ 编码与辅助函数 W 的极点阶上界（逻辑块 S8b-3c2）
#print axioms CFunc3.smonoWeight_le
#print axioms CFunc3.poleOrder_delta_le
#print axioms CFunc3.poleOrder_Wof_le

-- 鸽巢碰撞（逻辑块 S8b-3d1）
#print axioms CFunc3.exists_collision

-- 严格支配引理（逻辑块 S8b-3d2）
#print axioms CFunc3.two_mul_add_lt_gen
#print axioms CFunc3.four_add_two_mul_add_lt_gen
#print axioms CFunc3.eight_add_two_mul_add_lt_gen
#print axioms CFunc3.cross_deg_lt_gen
#print axioms CFunc3.poleOrder_add_of_gt

-- 有限和的严格支配（逻辑块 S8b-3d3a）
#print axioms CFunc3.poleOrder_sum_eq_of_dominant

-- 辅助函数的非零性（逻辑块 S8b-3d3b）
#print axioms CFunc3.mul_zero_left
#print axioms CFunc3.smono3_cases
#print axioms CFunc3.powFrob_smono3_ne_zero
#print axioms CFunc3.Wof_sub_ne_zero

-- 辅助函数在曲线点消失（逻辑块 S8b-3d3c）
#print axioms CFunc3.eval_zero'
#print axioms CFunc3.eval_sub'
#print axioms CFunc3.eval_sum
#print axioms CFunc3.eval_Wof
#print axioms CFunc3.eval_delta
#print axioms CFunc3.eval_Wof_pow_eq
#print axioms CFunc3.eval_Wof_eq_zero_of_delta_eq

-- 点计数准备（逻辑块 S8b-4a）
#print axioms FormalDerivativeRiemann.exists_primitiveCubeRoot
#print axioms FormalDerivativeRiemann.omega_cube
#print axioms FormalDerivativeRiemann.omega_ne_one
#print axioms FormalDerivativeRiemann.omega_sq_ne_one
#print axioms FormalDerivativeRiemann.mul_omega_cube
#print axioms FormalDerivativeRiemann.mul_omega_sq_cube
#print axioms FormalDerivativeRiemann.orbit_pairwise
#print axioms FormalDerivativeRiemann.fiber_card

-- Vandermonde 与三点消失（逻辑块 S8b-4b）
#print axioms FormalDerivativeRiemann.vandermonde_cubic
#print axioms FormalDerivativeRiemann.components_eq_zero_of_three_points

-- 点计数装配（逻辑块 S8b-4c）
#print axioms FormalDerivativeRiemann.fiber_card_eq_one_imp
#print axioms FormalDerivativeRiemann.pointCount_le

-- 参数选取的算术（逻辑块 S8b-5a）
#print axioms FormalDerivativeRiemann.prime_mod_three_eq_one_ge_seven
#print axioms FormalDerivativeRiemann.three_dvd_pow_sub_one
#print axioms FormalDerivativeRiemann.pow_three_k_ge_eight
#print axioms FormalDerivativeRiemann.pow_three_k_lt_succ
#print axioms FormalDerivativeRiemann.collision_params
#print axioms FormalDerivativeRiemann.poleOrder_bound_arith

-- 主上界（逻辑块 S8b-5b）
#print axioms FormalDerivativeRiemann.pointCount_le_sqrt

-- 三次扭曲准备（逻辑块 S8b-5c1）
#print axioms FormalDerivativeRiemann.three_dvd_card_sub_one

-- 立方类基础（逻辑块 S8b-5c2a）
#print axioms FormalDerivativeRiemann.omega_ne_zero
#print axioms FormalDerivativeRiemann.omega_pairwise

-- 立方纤维与平方非立方（逻辑块 S8b-5c2b1）
#print axioms FormalDerivativeRiemann.fiber_cube_card_le
#print axioms FormalDerivativeRiemann.not_cube_sq

-- 立方类覆盖与三分类（逻辑块 S8b-5c2b2）
#print axioms FormalDerivativeRiemann.card_le_three_mul_cubes
#print axioms FormalDerivativeRiemann.cubes_disjoint
#print axioms FormalDerivativeRiemann.cubesMul_card
#print axioms FormalDerivativeRiemann.cubes_cover
#print axioms FormalDerivativeRiemann.cube_trichotomy
#print axioms FormalDerivativeRiemann.cube_trichotomy_excl

-- 三扭曲逐点纤维和（逻辑块 S8b-5c3）
#print axioms FormalDerivativeRiemann.fiber_three_of_nonempty
#print axioms FormalDerivativeRiemann.cube_div_of_cube_mul
#print axioms FormalDerivativeRiemann.cube_of_fourth
#print axioms FormalDerivativeRiemann.fiber_eq_zero_twist
#print axioms FormalDerivativeRiemann.not_cube_inv
#print axioms FormalDerivativeRiemann.fiber_twist_sum

-- 三扭曲点计数总和（逻辑块 S8b-5c3b）
#print axioms FormalDerivativeRiemann.pointCount_twist_eq_sum
#print axioms FormalDerivativeRiemann.sum_pointCount_twists

-- 三扭曲曲线上下界（逻辑块 S8b-5c4）
#print axioms FormalDerivativeRiemann.pointCount_twist_le_sqrt
#print axioms FormalDerivativeRiemann.pointCount_twist_ge_sqrt

-- 立方类与 h 次幂根计数桥（逻辑块 S8c-1）
#print axioms FormalDerivativeRiemann.card_cubes_eq
#print axioms FormalDerivativeRiemann.card_pow_eq_rootCount
#print axioms FormalDerivativeRiemann.cube_iff_pow_eq_one
#print axioms FormalDerivativeRiemann.fiber_card_eq_zero_of_pow_ne_one
#print axioms FormalDerivativeRiemann.fiber_card_eq_three_of_pow_eq_one
#print axioms FormalDerivativeRiemann.curve_twist_card_eq

-- 三次特征和平方根界（逻辑块 S8c-2）
#print axioms FormalDerivativeRiemann.cubicChar_sum_le_sqrt

-- 三次乘法特征对齐（逻辑块 S9a）
#print axioms FormalDerivativeRiemann.omega3_cube
#print axioms FormalDerivativeRiemann.omega3_sq_ne_one
#print axioms FormalDerivativeRiemann.complex_cube_root_trichotomy
#print axioms FormalDerivativeRiemann.mulChar_eq_cubicChar

-- Euler 系数平方根界（逻辑块 S9b）
#print axioms FormalDerivativeRiemann.Kummer.sqrt_pow_card
#print axioms FormalDerivativeRiemann.Kummer.BQ_le_sqrt

-- 四次 Kummer L 的 RH 装配（逻辑块 S9c）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_of_BQ
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_quartic_of_BQ

-- 四次 Kummer L 的 RH（任意基域，经 6 次扩域塔）（逻辑块 S10）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_general
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_quartic_general

-- 混合 (1,3) 型四次的首项系数（逻辑块 S11）
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_three_quartic_linear_cubic

-- 二次分裂与剩余混合四次的首项系数（逻辑块 S12）
#print axioms FormalDerivativeRiemann.Kummer.splits_quadratic_map
#print axioms FormalDerivativeRiemann.Kummer.exists_roots_quadratic
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_three_quartic_linear_linear_quadratic
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_three_quartic_quadratic_quadratic

-- 四次 Kummer L 的无条件 RH（按分裂类型）（逻辑块 S13）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_irreducible_RH
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_split_RH
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_linear_cubic_RH
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_linear_linear_quadratic_RH
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_quadratic_quadratic_RH

-- 平方自由首一四次的因式分类与统一首项系数（逻辑块 S14）
#print axioms FormalDerivativeRiemann.Kummer.not_sq_dvd_of_squarefree
#print axioms FormalDerivativeRiemann.Kummer.not_isRoot_of_squarefree_of_mul_dvd
#print axioms FormalDerivativeRiemann.Kummer.false_of_no_root_of_linear_dvd
#print axioms FormalDerivativeRiemann.Kummer.injective_of_squarefree_prod
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_three_quartic_squarefree
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_quartic_squarefree_RH

-- 分裂任意次数模的首项系数（全部剩余类）（逻辑块 S15）
#print axioms FormalDerivativeRiemann.Kummer.inv_mul_pow_sqrt
#print axioms FormalDerivativeRiemann.Kummer.sum_psi_gauss_prod_gen_sq
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_split_cubic_d2
#print axioms FormalDerivativeRiemann.Kummer.sum_psi_gauss_prod_gen_cube
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_split_cubic_d0

-- 任意次数 d ≡ 1,2 (mod 3) 的基变换下降（逻辑块 S16）
#print axioms FormalDerivativeRiemann.Kummer.sum_degreeLT_resultant_eq_zero_of_pow_sq
#print axioms FormalDerivativeRiemann.Kummer.AQ_eq_zero_of_monic_of_mod_sq
#print axioms FormalDerivativeRiemann.Kummer.Pser_map_pow_eq_Pser_roots_K_of_BQ
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_base_change_core
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_base_change_cubic_d1
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_base_change_cubic_d2
#print axioms FormalDerivativeRiemann.Kummer.exists_roots_of_squarefree
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_squarefree_cubic_d1
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_squarefree_cubic_d2

-- 任意次数（3 ∤ d）三次 Kummer L 的 RH 装配（逻辑块 S17）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_of_upper
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_cubic_squarefree_RH
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_cubic_squarefree_RH

-- Bombieri 基础模型的任意次数推广（逻辑块 S18）
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_D_mul_cube_gen
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_D_sq_mul_cube_gen
#print axioms FormalDerivativeRiemann.CFunc3.cross_degree_lt_gen
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_normPoly_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_le_of_deg_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_cross_gen
#print axioms FormalDerivativeRiemann.CFunc3.normPoly_eq_zero_iff_gen

-- 极点阶参数空间的任意次数推广（逻辑块 S19）
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_cross_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_eq_max_of_ne_gen
#print axioms FormalDerivativeRiemann.CFunc3.three_mul_natDegree_le_poleOrder_gen
#print axioms FormalDerivativeRiemann.CFunc3.d_add_three_mul_natDegree_le_poleOrder_gen
#print axioms FormalDerivativeRiemann.CFunc3.two_d_add_three_mul_natDegree_le_poleOrder_gen
#print axioms FormalDerivativeRiemann.Param3Gen.dims_sum_gen
#print axioms FormalDerivativeRiemann.Param3Gen.card_param3Gen
#print axioms FormalDerivativeRiemann.Param3Gen.mem_a
#print axioms FormalDerivativeRiemann.Param3Gen.mem_b
#print axioms FormalDerivativeRiemann.Param3Gen.mem_c
#print axioms FormalDerivativeRiemann.Param3Gen.toCFunc_ofCFunc
#print axioms FormalDerivativeRiemann.Param3Gen.toCFunc_injective
#print axioms FormalDerivativeRiemann.Param3Gen.poleOrder_toCFunc_le

-- 单项式基的任意次数推广（逻辑块 S20）
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_monoB_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_monoC_gen
#print axioms FormalDerivativeRiemann.CFunc3.goodWeight_of_le
#print axioms FormalDerivativeRiemann.CFunc3.goodWeight_infinite
#print axioms FormalDerivativeRiemann.CFunc3.smonoWeightGen_strictMono
#print axioms FormalDerivativeRiemann.CFunc3.smonoWeightGen_good
#print axioms FormalDerivativeRiemann.CFunc3.smonoWeightGen_le
#print axioms FormalDerivativeRiemann.CFunc3.smonoWeightGen_lt
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_smono3Gen
#print axioms FormalDerivativeRiemann.CFunc3.smono3Gen_cases

-- Frobenius 扭幂极点阶的任意次数推广（逻辑块 S21）
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_three_mul_D_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.natDegree_three_mul_D_sq_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_powFrob_le_gen

-- 极点和与 δ/W 编码的任意次数推广（逻辑块 S22）
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_add_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_sum_le_of_forall_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_delta_le_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_Wof_le_gen

-- 严格支配引理的任意次数推广（逻辑块 S23）
#print axioms FormalDerivativeRiemann.CFunc3.d_add_two_mul_add_lt_gen
#print axioms FormalDerivativeRiemann.CFunc3.two_d_add_two_mul_add_lt_gen
#print axioms FormalDerivativeRiemann.CFunc3.cross_deg_lt_gen_d
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_add_of_gt_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_sum_eq_of_dominant_gen

-- 单项式扭幂精确极点阶的任意次数推广（逻辑块 S24）
#print axioms FormalDerivativeRiemann.CFunc3.arith_B_gen
#print axioms FormalDerivativeRiemann.CFunc3.arith_C_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_powFrob_monoB_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_powFrob_monoC_gen
#print axioms FormalDerivativeRiemann.CFunc3.poleOrder_powFrob_smono3Gen

-- 辅助函数非零性的任意次数推广（逻辑块 S25）
#print axioms FormalDerivativeRiemann.CFunc3.mul_zero_left_gen
#print axioms FormalDerivativeRiemann.CFunc3.powFrob_smono3Gen_ne_zero
#print axioms FormalDerivativeRiemann.CFunc3.WofGen_sub_ne_zero

-- 鸽巢碰撞的任意次数推广（逻辑块 S26）
#print axioms FormalDerivativeRiemann.CFunc3.exists_collision_gen

-- Frobenius 全点消失的任意次数推广（逻辑块 S27）
#print axioms FormalDerivativeRiemann.CFunc3.eval_zero_gen
#print axioms FormalDerivativeRiemann.CFunc3.eval_sub_gen
#print axioms FormalDerivativeRiemann.CFunc3.eval_sum_gen
#print axioms FormalDerivativeRiemann.CFunc3.eval_WofGen
#print axioms FormalDerivativeRiemann.CFunc3.eval_deltaGen
#print axioms FormalDerivativeRiemann.CFunc3.eval_WofGen_pow_eq
#print axioms FormalDerivativeRiemann.CFunc3.eval_WofGen_eq_zero_of_deltaGen_eq

-- 点计数上界的任意次数推广（逻辑块 S28）
#print axioms FormalDerivativeRiemann.CFunc3.pointCount_le_gen

-- 参数选取与主上界的任意次数推广（逻辑块 S29）
#print axioms FormalDerivativeRiemann.three_le_of_prime_mod_three
#print axioms FormalDerivativeRiemann.pow_three_k_ge_two_d
#print axioms FormalDerivativeRiemann.collision_params_gen
#print axioms FormalDerivativeRiemann.poleOrder_bound_arith_gen
#print axioms FormalDerivativeRiemann.pointCount_le_sqrt_gen

-- 三扭曲曲线单侧上界的任意次数推广（逻辑块 S30）
#print axioms FormalDerivativeRiemann.pointCount_twist_le_sqrt_gen

-- 三次特征和平方根界的任意次数推广（逻辑块 S31）
#print axioms FormalDerivativeRiemann.cubicChar_sum_le_sqrt_gen

-- Euler 系数平方根界的任意次数推广（逻辑块 S32）
#print axioms FormalDerivativeRiemann.Kummer.BQ_le_sqrt_gen

-- 任意次数 Kummer L 的 RH（BQ 界形式，逻辑块 S33）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_cubic_squarefree_of_BQ
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_cubic_squarefree_of_BQ

-- 任意次数 Kummer L 的 RH（任意基域，逻辑块 S34）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_cubic_squarefree_general
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_cubic_squarefree_general

-- 任意次数、任意特征的 Bombieri 主上界（逻辑块 S35）
#print axioms FormalDerivativeRiemann.three_dvd_pow_two_mul_sub_one
#print axioms FormalDerivativeRiemann.collision_params_gen_r
#print axioms FormalDerivativeRiemann.poleOrder_bound_arith_gen_r
#print axioms FormalDerivativeRiemann.pointCount_le_sqrt_gen_r

-- 通用特征和装配（逻辑块 S36）
#print axioms FormalDerivativeRiemann.pointCount_twist_le_sqrt_gen_r
#print axioms FormalDerivativeRiemann.cubicChar_sum_le_of_twist_bound
#print axioms FormalDerivativeRiemann.cubicChar_sum_le_sqrt_gen_r

-- Euler 系数界的任意参数版本（逻辑块 S37）
#print axioms FormalDerivativeRiemann.Kummer.BQ_le_sqrt_gen_r

-- 任意次数 Kummer L 的 RH（完全无参数限制，逻辑块 S38）
#print axioms FormalDerivativeRiemann.Kummer.le_two_pow_self
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_cubic_squarefree_all
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_cubic_squarefree_all

-- 任意首一 d≡2 模的 zeta 闭式（逻辑块 S39）
#print axioms FormalDerivativeRiemann.Kummer.ZKserG_eq_ratio_monic_of_mod_sq

-- 三次 Kummer 曲线的 ζ 函数 RH（逻辑块 S40）
#print axioms FormalDerivativeRiemann.Kummer.cubicKummerZetaFun_eq_zero_iff
#print axioms FormalDerivativeRiemann.Kummer.cubicKummer_zeta_zero_RH
#print axioms FormalDerivativeRiemann.Kummer.cubicKummer_zeta_critical_line

-- 一般 m 参数空间的剩余类置换（逻辑块 S41）
#print axioms FormalDerivativeRiemann.residue_inj_of_le
#print axioms FormalDerivativeRiemann.residue_inj
#print axioms FormalDerivativeRiemann.sum_residues

-- 一般 m 参数空间的维数公式（逻辑块 S42）
#print axioms FormalDerivativeRiemann.g_add_le_of
#print axioms FormalDerivativeRiemann.sum_divs
#print axioms FormalDerivativeRiemann.dims_sum_M

-- 任意 m 的结式范数（逻辑块 S58）
#print axioms FormalDerivativeRiemann.Kummer.natDegree_kummerPolyY
#print axioms FormalDerivativeRiemann.Kummer.normM_mul_of_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.normM_C_mul_of_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.map_kummerPolyY_eval
#print axioms FormalDerivativeRiemann.Kummer.eval_normM
#print axioms FormalDerivativeRiemann.Kummer.normM_C
#print axioms FormalDerivativeRiemann.Kummer.normM_X_pow
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_C_mul_X_pow

-- 与单位群阶互素的一般幂映射（逻辑块 S59）
#print axioms FormalDerivativeRiemann.Kummer.pow_unit_eq_one_of_coprime
#print axioms FormalDerivativeRiemann.Kummer.pow_injective_of_coprime
#print axioms FormalDerivativeRiemann.Kummer.pow_surjective_of_coprime
#print axioms FormalDerivativeRiemann.Kummer.card_pow_fiber_eq_one
#print axioms FormalDerivativeRiemann.Kummer.NaffK_m_eq_card_of_coprime

-- 一般 m 的 m 列权重与循环卷积（逻辑块 S60）
#print axioms FormalDerivativeRiemann.Kummer.kummerDPow_eq_zero
#print axioms FormalDerivativeRiemann.Kummer.kummerDPow_eq_one
#print axioms FormalDerivativeRiemann.Kummer.natDegree_Dpow_mul_mul_le
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_conv_le

-- 一般 m 的循环卷积乘法与权重次可加性（逻辑块 S61）
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_mulMColumn_le
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_mulM_le

-- 一般 m 的参数空间维数与预算保持（逻辑块 S62）
#print axioms FormalDerivativeRiemann.Kummer.card_degreeLT_of_fin
#print axioms FormalDerivativeRiemann.Kummer.card_ParamM
#print axioms FormalDerivativeRiemann.Kummer.sum_fin_column_budgets
#print axioms FormalDerivativeRiemann.Kummer.card_ParamM_eq
#print axioms FormalDerivativeRiemann.Kummer.mem_columnSpace_of_weight
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_cfuncMOfParam_le
#print axioms FormalDerivativeRiemann.Kummer.mem_param_mulMColumn

-- 一般 m 的 Eisenstein 不可约性与范数非零判据（逻辑块 S64）
#print axioms FormalDerivativeRiemann.Kummer.monic_kummerPolyY
#print axioms FormalDerivativeRiemann.Kummer.irreducible_kummerPolyY_of_prime_dvd_not_sq
#print axioms FormalDerivativeRiemann.Kummer.normM_ne_zero_of_natDegree_lt
#print axioms FormalDerivativeRiemann.Kummer.normM_ne_zero_of_squarefree

-- 一般 m 的分量表示、曲线求值与卷积乘法（逻辑块 S65）
#print axioms FormalDerivativeRiemann.Kummer.coeff_cfuncMPoly
#print axioms FormalDerivativeRiemann.Kummer.natDegree_cfuncMPoly_lt
#print axioms FormalDerivativeRiemann.Kummer.cfuncMPoly_eq_zero_iff
#print axioms FormalDerivativeRiemann.Kummer.cfuncMPoly_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.normM_cfuncM_ne_zero_of_squarefree
#print axioms FormalDerivativeRiemann.Kummer.map_cfuncMPoly_eval
#print axioms FormalDerivativeRiemann.Kummer.eval_map_cfuncMPoly
#print axioms FormalDerivativeRiemann.Kummer.eval_normM_eq_zero_of_cfuncMEval_eq_zero
#print axioms FormalDerivativeRiemann.Kummer.filter_mod_eq_kummerPairIdx
#print axioms FormalDerivativeRiemann.Kummer.eval_conv_term
#print axioms FormalDerivativeRiemann.Kummer.eval_mulMColumn_mul_pow
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_mulM

-- 一般 m 的 Sylvester 行列式次数界与范数极点阶（逻辑块 S66）
#print axioms FormalDerivativeRiemann.Kummer.natDegree_sylvester_castAdd_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_sylvester_natAdd_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_resultant_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_kummerPolyY_coeff_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_cfuncMPoly_coeff_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_cfuncM_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_cfuncM_le_of_weight

-- 一般 m 的 Frobenius 扭幂与权重控制（逻辑块 S67）
#print axioms FormalDerivativeRiemann.Kummer.kummerFrob_div_identity
#print axioms FormalDerivativeRiemann.Kummer.kummerFrob_mod_eq
#print axioms FormalDerivativeRiemann.Kummer.eval_frob_column_term
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_frobM
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_frobM_le
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_frobM_le_of_le
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_frobM_le

-- 单列 Frobenius 扭幂的精确范数次数（逻辑块 S68）
#print axioms FormalDerivativeRiemann.Kummer.cfuncMSingle_A_self
#print axioms FormalDerivativeRiemann.Kummer.cfuncMSingle_A_ne
#print axioms FormalDerivativeRiemann.Kummer.cfuncMPoly_cfuncMSingle
#print axioms FormalDerivativeRiemann.Kummer.cfuncMSingle_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.frobM_cfuncMSingle
#print axioms FormalDerivativeRiemann.Kummer.normM_C_mul_X_pow_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_frobM_cfuncMSingle
#print axioms FormalDerivativeRiemann.Kummer.normM_frobM_cfuncMSingle_ne_zero

-- 一般 m 的最大列权重范数上界（逻辑块 S69）
#print axioms FormalDerivativeRiemann.Kummer.m_mul_natDegree_kummerPolyY_coeff_add_le
#print axioms FormalDerivativeRiemann.Kummer.sylvester_g_entry_eq
#print axioms FormalDerivativeRiemann.Kummer.sylvester_f_entry_eq
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_cfuncM_le_max_weight
#print axioms FormalDerivativeRiemann.Kummer.natDegree_normM_cfuncM_le_of_all_weight

-- 右乘单列的循环移位与精确权重（逻辑块 S70）
#print axioms FormalDerivativeRiemann.Kummer.mulMColumn_single_eq_of_mod_eq
#print axioms FormalDerivativeRiemann.Kummer.natDegree_mulMColumn_single_eq
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_mulMColumn_single_eq

-- 一般 m 辅助和的最高权重非零判据（逻辑块 S71）
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_mulMColumn_single_le_of_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.exists_sum_mulMColumn_ne_zero_of_weight_gap

-- Frobenius 单项式与一般辅助和非零（逻辑块 S72）
#print axioms FormalDerivativeRiemann.Kummer.frobM_cfuncMSingle_X_pow
#print axioms FormalDerivativeRiemann.Kummer.frobMonoB_ne_zero
#print axioms FormalDerivativeRiemann.Kummer.weight_frobMonoB
#print axioms FormalDerivativeRiemann.Kummer.WofMColumn_ne_zero_of_max_strictMono
#print axioms FormalDerivativeRiemann.Kummer.WofMColumn_eq_frobM

-- 一般 m 辅助函数的 Frobenius 恒等式与全点消失（逻辑块 S73）
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_zero
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_sub
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_columnSum
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_single_X_pow
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_WofM
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_deltaM
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_WofM_pow_eq
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_WofM_eq_zero_of_deltaM_eq_zero
#print axioms FormalDerivativeRiemann.Kummer.cfuncMEval_WofM_sub_eq_zero_of_deltaM_eq

-- 非零辅助函数的仿射消失点数界（逻辑块 S74）
#print axioms FormalDerivativeRiemann.Kummer.card_fiber_le_m
#print axioms FormalDerivativeRiemann.Kummer.eval_normM_eq_zero_of_mem_vanishing
#print axioms FormalDerivativeRiemann.Kummer.card_vanishing_le_mul_natDegree_normM
#print axioms FormalDerivativeRiemann.Kummer.card_vanishing_le_normM_of_squarefree

-- δ 的列权重界与有限碰撞（逻辑块 S75）
#print axioms FormalDerivativeRiemann.Kummer.natDegree_le_div_of_kummerWeight_le
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_sum_le
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_cfuncMSingle_le
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_deltaM_le
#print axioms FormalDerivativeRiemann.Kummer.exists_collision_of_card_lt

-- 一般 Kummer 单项式的权重分离（逻辑块 S76）
#print axioms FormalDerivativeRiemann.Kummer.fin_eq_of_kummerWeight_X_pow_eq
#print axioms FormalDerivativeRiemann.Kummer.a_eq_of_kummerWeight_X_pow_eq
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_X_pow_ne_of_pair_ne

-- 非零项中的唯一最高权重与一般 W 非零（逻辑块 S77）
#print axioms FormalDerivativeRiemann.Kummer.exists_max_weight_index
#print axioms FormalDerivativeRiemann.Kummer.exists_WofMColumn_ne_zero_of_pair_inj

-- ParamM 中的 δ 碰撞（逻辑块 S78）
#print axioms FormalDerivativeRiemann.Kummer.cfuncMOfParam_injective
#print axioms FormalDerivativeRiemann.Kummer.deltaParamM
#print axioms FormalDerivativeRiemann.Kummer.exists_collision_paramM

-- 碰撞辅助函数的完整曲线点数界（逻辑块 S79）
#print axioms FormalDerivativeRiemann.Kummer.kummerAffineCurvePoints
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_sub_param
#print axioms FormalDerivativeRiemann.Kummer.collision_aux_point_bound
#print axioms FormalDerivativeRiemann.Kummer.collision_aux_card_le

-- 含全部 m 次单位根时的锐利纤维与点数界（逻辑块 S80）
#print axioms FormalDerivativeRiemann.Kummer.kummerFiber
#print axioms FormalDerivativeRiemann.Kummer.card_kummerFiber_eq_m_of_nonempty
#print axioms FormalDerivativeRiemann.Kummer.card_kummerFiber_le_indicator
#print axioms FormalDerivativeRiemann.Kummer.components_eq_zero_of_full_fiber
#print axioms FormalDerivativeRiemann.Kummer.card_kummerAffineCurvePoints_le_weight_add_d

-- 一般 m 的 Bombieri 主估计接口（逻辑块 S81–S82）
#print axioms FormalDerivativeRiemann.Kummer.collision_aux_sharp_card_le
#print axioms FormalDerivativeRiemann.Kummer.exists_collision_and_card_le

-- 矩形单项式族与碰撞指数化简（逻辑块 S83）
#print axioms FormalDerivativeRiemann.Kummer.kummerWeight_rect_le
#print axioms FormalDerivativeRiemann.Kummer.kummerBase_rect_le
#print axioms FormalDerivativeRiemann.Kummer.kummerRect_injOn
#print axioms FormalDerivativeRiemann.Kummer.card_kummerRect
#print axioms FormalDerivativeRiemann.Kummer.kummerCollision_exp_of_bounds
#print axioms FormalDerivativeRiemann.Kummer.exists_collision_rect_and_card_le

-- 矩形族参数尺度的算术（逻辑块 S84）
#print axioms FormalDerivativeRiemann.Kummer.m_mul_div_add_succ_sub_eq
#print axioms FormalDerivativeRiemann.Kummer.m_mul_div_add_succ_eq
#print axioms FormalDerivativeRiemann.Kummer.le_mul_div_add_succ
#print axioms FormalDerivativeRiemann.Kummer.kummerRectV_le_of_scale
#print axioms FormalDerivativeRiemann.Kummer.pow_E_mul_pow_j_eq
#print axioms FormalDerivativeRiemann.Kummer.pow_E_eq_pow_r_mul_pow_s

-- 显式尺度的一般 Kummer 曲线平方根点界（逻辑块 S85）
#print axioms FormalDerivativeRiemann.Kummer.g_le_mul_pred_of_two_mul_eq
#print axioms FormalDerivativeRiemann.Kummer.g_le_kummerRectV_of_two_mul_eq
#print axioms FormalDerivativeRiemann.Kummer.kummerPointCount_le_sqrt_gen_r

-- 矩形碰撞的显式充分条件与 Euler 周期塔（逻辑块 S86）
#print axioms FormalDerivativeRiemann.Kummer.kummerCollision_aux
#print axioms FormalDerivativeRiemann.Kummer.kummerCollision_rect_of_modEq_one
#print axioms FormalDerivativeRiemann.Kummer.kummerPointCount_le_sqrt_gen_r_of_large
#print axioms FormalDerivativeRiemann.Kummer.dvd_pow_sub_one_of_totient_dvd
#print axioms FormalDerivativeRiemann.Kummer.exists_card_roots_eq_m_of_dvd_card_sub_one
#print axioms FormalDerivativeRiemann.Kummer.exists_eq_mul_add_one_of_dvd_sub_one
#print axioms FormalDerivativeRiemann.Kummer.kummerPointCount_le_sqrt_tower_gen
#print axioms FormalDerivativeRiemann.Kummer.kummerPointCount_le_sqrt_tower_multiple
#print axioms FormalDerivativeRiemann.Kummer.g_le_pow_totient_mul_sub_two
#print axioms FormalDerivativeRiemann.Kummer.exists_tower_threshold

-- 点数偏差的特征和反演与显式特征和界（逻辑块 S88）
#print axioms FormalDerivativeRiemann.Kummer.kummerSsum
#print axioms FormalDerivativeRiemann.Kummer.kummerFiber_card_char_sum
#print axioms FormalDerivativeRiemann.Kummer.card_kummerAffine_eq_sum_fiber
#print axioms FormalDerivativeRiemann.Kummer.kummerSsum_one
#print axioms FormalDerivativeRiemann.Kummer.kummerAffine_card_eq_card_add_sum_nontrivial
#print axioms FormalDerivativeRiemann.Kummer.kummerSsum_C_mul
#print axioms FormalDerivativeRiemann.Kummer.norm_kummerChar_units
#print axioms FormalDerivativeRiemann.Kummer.sum_mul_inv_kummerChar
#print axioms FormalDerivativeRiemann.Kummer.sum_abs_deviation_le_two_mul_card_mul
#print axioms FormalDerivativeRiemann.Kummer.norm_kummerSsum_le_of_twist_card_le
#print axioms FormalDerivativeRiemann.Kummer.kummerNatDegree_C_mul
#print axioms FormalDerivativeRiemann.Kummer.kummerSsum_le_sqrt_of_tower_multiple

-- 扩域范数特征与 BQ_n 的一致界（逻辑块 S89）
#print axioms FormalDerivativeRiemann.Kummer.card_finExt_eq_pow
#print axioms FormalDerivativeRiemann.Kummer.kummerNormCharUnit_ne_one_gen
#print axioms FormalDerivativeRiemann.Kummer.kummerNormCharUnit_pow_gen
#print axioms FormalDerivativeRiemann.Kummer.sqrt_pow_eq
#print axioms FormalDerivativeRiemann.Kummer.BQ_kummerRes_le_sqrt_gen

-- 一般 m 的 Newton 逆根上界（逻辑块 S91）
#print axioms FormalDerivativeRiemann.Kummer.norm_alphaFamK_le_sqrt_of_BQ_gen

-- 一般互素次数分裂模型的首项系数（逻辑块 S92）
#print axioms FormalDerivativeRiemann.Kummer.sum_psi_gauss_prod_coprime_gen
#print axioms FormalDerivativeRiemann.Kummer.inv_pow_ne_one_of_pow_ne_one
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_split_coprime
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_split_coprime_of_BQ
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_critical_line_split_coprime_of_BQ
#print axioms FormalDerivativeRiemann.Kummer.generalKummerZetaFun_eq_zero_iff
#print axioms FormalDerivativeRiemann.Kummer.generalKummer_zeta_zero_RH_split
#print axioms FormalDerivativeRiemann.Kummer.generalKummer_zeta_critical_line_split
#print axioms FormalDerivativeRiemann.Kummer.ZKserG_eq_ratio_split_coprime

-- 一般 Kummer 参数 ζ 的真实曲线点数解释（逻辑块 S94）
#print axioms FormalDerivativeRiemann.Kummer.derivative_kummerCurveZeta
#print axioms FormalDerivativeRiemann.Kummer.constantCoeff_kummerCurveZeta
#print axioms FormalDerivativeRiemann.Kummer.kummerCurveZeta_eq_ZKserG

-- 一般平方自由 D 的首项基变换下降（逻辑块 S93）
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_base_change_core
#print axioms FormalDerivativeRiemann.Kummer.Lprod_map_pow_eq_LserGenR_of_base_change_core
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_eval_pow_eq_zero_of_base_change
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_base_change_coprime
#print axioms FormalDerivativeRiemann.Kummer.exists_roots_of_squarefree_coprime
#print axioms FormalDerivativeRiemann.Kummer.norm_AQ_leading_of_squarefree_coprime

-- 一般平方自由 D 的 L 因子与真实曲线 ζ-RH（逻辑块 S95）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_coprime_of_BQ
#print axioms FormalDerivativeRiemann.Kummer.generalKummer_zeta_zero_RH
#print axioms FormalDerivativeRiemann.Kummer.generalKummer_zeta_critical_line
#print axioms FormalDerivativeRiemann.Kummer.kummerCurveZeta_eq_rat_coprime

-- 任意有限域底域的塔下降逆根上界（逻辑块 S96）
#print axioms FormalDerivativeRiemann.Kummer.norm_alphaFamK_le_sqrt_allQ_coprime

-- 任意底域的 L 因子与 ζ 乘积临界线总装（逻辑块 S97）
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_of_norm_bounds
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_allQ_coprime
#print axioms FormalDerivativeRiemann.Kummer.generalKummer_zeta_zero_RH_allQ
#print axioms FormalDerivativeRiemann.Kummer.generalKummer_zeta_critical_line_allQ

-- 零点的常域基变换下降（逻辑块 S98）
#print axioms FormalDerivativeRiemann.Kummer.eq_of_pow_eq_pow_nonneg
#print axioms FormalDerivativeRiemann.Kummer.normSq_eq_of_base_change_zero
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_root_normSq_of_base_change_RH

-- 真实曲线 ζ 的显式分子与零点临界线（逻辑块 S99）
#print axioms FormalDerivativeRiemann.Kummer.LKserGenR_eq_coe_numPoly
#print axioms FormalDerivativeRiemann.Kummer.kummerCurveZeta_eq_numPoly_mul_geom
#print axioms FormalDerivativeRiemann.Kummer.eval_generalKummerNumPoly_eq_zero_iff
#print axioms FormalDerivativeRiemann.Kummer.kummerCurve_numPoly_zero_RH_allQ
#print axioms FormalDerivativeRiemann.Kummer.kummerCurve_numPoly_critical_line_allQ

-- 非分裂底域的立方映射与奇数层点数（逻辑块 S43）
#print axioms FormalDerivativeRiemann.Kummer.cube_unit_eq_one_of_not_dvd
#print axioms FormalDerivativeRiemann.Kummer.cube_injective_of_not_dvd
#print axioms FormalDerivativeRiemann.Kummer.cube_surjective_of_not_dvd
#print axioms FormalDerivativeRiemann.Kummer.card_cube_fiber_eq_one
#print axioms FormalDerivativeRiemann.Kummer.NaffK_three_eq_card
#print axioms FormalDerivativeRiemann.Kummer.not_dvd_card_units_of_card_mod_three_two
#print axioms FormalDerivativeRiemann.Kummer.NaffK_three_odd_layer

-- Kummer 点数的同构与塔层搬运（逻辑块 S44）
#print axioms FormalDerivativeRiemann.Kummer.NaffK_map_ringEquiv
#print axioms FormalDerivativeRiemann.Kummer.NaffK_tower_eq_gen

-- 非分裂底域的偶数层误差（逻辑块 S45）
#print axioms FormalDerivativeRiemann.Kummer.three_dvd_sq_sub_one_of_mod_two
#print axioms FormalDerivativeRiemann.Kummer.NaffK_three_even_layer

-- F₂/F₄ 验收例：N₁=3、N₂=9（逻辑块 S46）
#print axioms FormalDerivativeRiemann.Kummer.cube_eq_one_of_card_four
#print axioms FormalDerivativeRiemann.Kummer.cube_fiber_zero_card_four
#print axioms FormalDerivativeRiemann.Kummer.cube_fiber_one_card_four
#print axioms FormalDerivativeRiemann.Kummer.eval_X_sq_add_X_four
#print axioms FormalDerivativeRiemann.Kummer.NaffK_example_Four
#print axioms FormalDerivativeRiemann.Kummer.NaffK_example_Two
#print axioms FormalDerivativeRiemann.Kummer.curve_pointCount_example_Two
#print axioms FormalDerivativeRiemann.Kummer.curve_pointCount_example_Four

-- 非分裂底域的扭特征群（逻辑块 S48）
#print axioms FormalDerivativeRiemann.Kummer.Xm_three_eq_one_of_card_mod_two
#print axioms FormalDerivativeRiemann.Kummer.sK_three_eq_empty_of_card_mod_two

-- 非分裂底域的偶数层 Newton 幂和（逻辑块 S49）
#print axioms FormalDerivativeRiemann.Kummer.AQ_vanishing_three_square
#print axioms FormalDerivativeRiemann.Kummer.even_layer_eq_neg_sum_pow_roots

-- 非分裂底域候选 ζ 分子的 RH（逻辑块 S50）
#print axioms FormalDerivativeRiemann.Kummer.cubicKummerEvenNum_zero_RH
#print axioms FormalDerivativeRiemann.Kummer.cubicKummerEvenNum_critical_line

-- 非分裂底域偶数层 Weil 误差界（逻辑块 S51）
#print axioms FormalDerivativeRiemann.Kummer.norm_alphaFamK_le_sqrt_all
#print axioms FormalDerivativeRiemann.Kummer.norm_alphaFamK_sq_le_q
#print axioms FormalDerivativeRiemann.Kummer.even_layer_abs_error_le

-- F_q2 上三次特征的 Frobenius 幂关系（逻辑块 S52）
#print axioms FormalDerivativeRiemann.Kummer.Xm_pow_card_eq_sq

-- 域自同构对首一/不可约多项式集合的置换（逻辑块 S53）
#print axioms FormalDerivativeRiemann.Kummer.map_ringEquiv_injective
#print axioms FormalDerivativeRiemann.Kummer.irreducible_map_ringEquiv_iff
#print axioms FormalDerivativeRiemann.Kummer.image_map_monicFinsetQ
#print axioms FormalDerivativeRiemann.Kummer.image_map_irrMonicFinsetQ

-- Frobenius 协变与 AQ 不变性（逻辑块 S54）
#print axioms FormalDerivativeRiemann.Kummer.kummerChar_pow_apply
#print axioms FormalDerivativeRiemann.Kummer.kummerRes_map_ringEquiv_pow
#print axioms FormalDerivativeRiemann.Kummer.AQ_eq_of_map_ringEquiv_pow
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_eq_of_AQ_pow

-- F_q2 上两个三次特征的 L 多项式相同（逻辑块 S55）
#print axioms FormalDerivativeRiemann.Kummer.frobK2_apply
#print axioms FormalDerivativeRiemann.Kummer.map_frobK2_map
#print axioms FormalDerivativeRiemann.Kummer.AQ_eq_sq_of_nonSplit
#print axioms FormalDerivativeRiemann.Kummer.LpolyGenR_eq_sq_of_nonSplit

-- 非分裂底域的单因子候选分子（逻辑块 S56）
#print axioms FormalDerivativeRiemann.Kummer.cubicKummerEvenNumSingle_zero_RH
#print axioms FormalDerivativeRiemann.Kummer.cubicKummerEvenNumSingle_critical_line
#print axioms FormalDerivativeRiemann.Kummer.cubicKummerEvenNum_eq_sq_single

-- 非分裂底域实际逐层 zeta 的 ODE（逻辑块 S57a）
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitLayer_odd
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitLayer_even
#print axioms FormalDerivativeRiemann.Kummer.derivative_cubicNonSplitSSer
#print axioms FormalDerivativeRiemann.Kummer.hasSubst_cubicNonSplitSSer
#print axioms FormalDerivativeRiemann.Kummer.constantCoeff_cubicNonSplitSSer
#print axioms FormalDerivativeRiemann.Kummer.constantCoeff_cubicNonSplitZeta
#print axioms FormalDerivativeRiemann.Kummer.derivative_cubicNonSplitZeta

-- 偶替换 L 因子与 Frobenius 不变的 BQ（逻辑块 S57b）
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitLEven_eq_coe
#print axioms FormalDerivativeRiemann.Kummer.eval_cubicNonSplitLEven
#print axioms FormalDerivativeRiemann.Kummer.BQ_eq_sq_of_nonSplit
#print axioms FormalDerivativeRiemann.Kummer.derivative_cubicNonSplitLEven

-- 逐层系数对齐、真实 ζ 识别与非分裂 ζ-RH（逻辑块 S57c）
#print axioms FormalDerivativeRiemann.Kummer.coeff_two_X_Bsubst_sq
#print axioms FormalDerivativeRiemann.Kummer.erase_one_Xm_three_eq_pair
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitDeriv_eq_ratLogDeriv
#print axioms FormalDerivativeRiemann.Kummer.derivative_cubicNonSplitZetaRat
#print axioms FormalDerivativeRiemann.Kummer.constantCoeff_cubicNonSplitZetaRat
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitZeta_eq_rat
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitZeta_eq_poly
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplitZetaFun_eq_zero_iff
#print axioms FormalDerivativeRiemann.Kummer.exists_nontrivial_Xm_three_square
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplit_zeta_zero_RH
#print axioms FormalDerivativeRiemann.Kummer.cubicNonSplit_zeta_critical_line

-- 一般位置 Euler ζ 的带重数谱接口与临界线条件定理
#print axioms FormalDerivativeRiemann.GeneralFunctionField.derivative_eulerNumerator
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaSer_eq_eulerClosedForm
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fullConstantField_iff_isIntegral
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fullConstantField_ratFunc
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eq_algebraMap_F_of_mem_twoChartH0
#print axioms FormalDerivativeRiemann.GeneralFunctionField.twoChartH0_finrank_of_fullConstantField
#print axioms FormalDerivativeRiemann.GeneralFunctionField.riemannRochSpace_zero_eq_twoChartH0_of_fullConstantField
#print axioms FormalDerivativeRiemann.GeneralFunctionField.riemannRochSpace_zero_finrank_of_fullConstantField
#print axioms FormalDerivativeRiemann.GeneralFunctionField.riemannInequality_of_fullConstantField
#print axioms FormalDerivativeRiemann.GeneralFunctionField.twoChartArithmeticGenus_eq_finrank_H1_of_fullConstantField
#print axioms FormalDerivativeRiemann.GeneralFunctionField.finiteResiduePoints_eq
#print axioms FormalDerivativeRiemann.GeneralFunctionField.infinityResiduePoints_eq
#print axioms FormalDerivativeRiemann.GeneralFunctionField.AllowedPlace.degree_pos
#print axioms FormalDerivativeRiemann.GeneralFunctionField.card_allowedPlace
#print axioms FormalDerivativeRiemann.GeneralFunctionField.card_allowedPlaceDegree
#print axioms FormalDerivativeRiemann.GeneralFunctionField.boundedDivisorDegree_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.AllowedPlace.place_injective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.boundedDivisor_apply_AllowedPlace_place
#print axioms FormalDerivativeRiemann.GeneralFunctionField.boundedDivisor_nonneg
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueDegreeOf_boundedDivisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.boundedDivisor_injective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveDivisorsOfDegree_boundedDivisor_injective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_mul_truePlaceDegree_le_trueDegreeOf
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mem_range_AllowedPlace_place_of_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_effectiveDivisorOfDegree_of_trueDegreeOf_eq
#print axioms FormalDerivativeRiemann.GeneralFunctionField.boundedDivisor_eq_zero_of_truePlaceDegree_eq_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveDivisorsEquiv
#print axioms FormalDerivativeRiemann.GeneralFunctionField.card_trueEffectiveDivisorsOfDegree
#print axioms FormalDerivativeRiemann.GeneralFunctionField.card_effectiveDivisorsOfDegree_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.card_effectiveDivisorsOfDegree_one
#print axioms FormalDerivativeRiemann.GeneralFunctionField.removePlacePowerEquiv
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveDivisor_count_recurrence
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_placeZetaSer_eq_card_trueEffectiveDivisors
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_placeZetaSer_eq_card_effectiveDivisors
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueDivisor_eq_iff_unit_mul
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueDivisor_eq_zero_at_duplicate
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueSectionDivisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueSectionFiberEquiv
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueSectionEquiv
#print axioms FormalDerivativeRiemann.GeneralFunctionField.finite_trueSections
#print axioms FormalDerivativeRiemann.GeneralFunctionField.card_effectiveLinearSystem
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveClassSetoid
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fintypeTrueEffectiveClass
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveClassFiberEquiv
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_placeZetaSer_eq_sum_effectiveClasses
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_nonzero_of_jet_filtration
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graph_intersection_le_of_multiplicity
#print axioms FormalDerivativeRiemann.GeneralFunctionField.point_error_of_residual_intersection
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mock_eight_even_error_gt
#print axioms FormalDerivativeRiemann.GeneralFunctionField.allowedPlace_sum_degree_dvd
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionElement_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionElement_mem
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionPullback_inl
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionPullback_inr
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueDegree_projectionPullback
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionPullback_effective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionPullback_pos
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fixedPlaceDivisor_apply
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueDegree_fixedPlaceDivisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualPlaceDivisor_effective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fixed_add_residual_degree
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeModelPointCount_add_residual
#print axioms FormalDerivativeRiemann.GeneralFunctionField.derivative_projectionPolynomial
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionPullback_inl_ramification
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualPlaceDivisor_inl_of_dvd
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualPlaceDivisor_inr_of_dvd
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerB_add_residual
#print axioms FormalDerivativeRiemann.GeneralFunctionField.degree_bound_of_place_orders
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_error_of_place_orders
#print axioms FormalDerivativeRiemann.GeneralFunctionField.section_order_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.section_order_lt
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueOrder_pow
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graphTerm_mem
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graphTerm_order_lt
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graphSum_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graphEval
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graphEval_injective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.separated_family_card_le
#print axioms FormalDerivativeRiemann.GeneralFunctionField.separated_family_forces_degree_one
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_graph_section_of_filtration
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast.add
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast.mul
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast.sum
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast.prod
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast.sign
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast.det
#print axioms FormalDerivativeRiemann.GeneralFunctionField.det_mem_trueRiemannRochSpace
#print axioms FormalDerivativeRiemann.GeneralFunctionField.det_order_of_column
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueDegreeOf_nsmul_graph
#print axioms FormalDerivativeRiemann.GeneralFunctionField.det_zero_of_high_column
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residuePencil
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residuePencil_mem
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residuePencil_row
#print axioms FormalDerivativeRiemann.GeneralFunctionField.sum_ne_zero_of_residuePencil
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residue_independent_over_functionField
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residueCoordinates
#print axioms FormalDerivativeRiemann.GeneralFunctionField.evalResidueBasis
#print axioms FormalDerivativeRiemann.GeneralFunctionField.evalResidueBasis_eq_zero_iff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.evalResidueBasis_row
#print axioms FormalDerivativeRiemann.GeneralFunctionField.evalResidueBasis_vecMul
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residueMultiplier_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.det_residuePencil_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graph_sum_ne_zero_of_residue_coordinates
#print axioms FormalDerivativeRiemann.GeneralFunctionField.orderAtLeast_of_residue_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_normalized_residue_lift
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residue_coordinate_order
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graph_sum_ne_zero_of_local_unit
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_normalized_local_family
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graph_sum_ne_zero_of_independent_coeffs
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graph_sum_ne_zero_of_independent_powers
#print axioms FormalDerivativeRiemann.GeneralFunctionField.iterate_finiteFrobenius_apply
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graphEval_injective_of_full_constants
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_graph_section_of_full_constants
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fiberPolynomial
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualFactor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fiber_factorization
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualFactor_natDegree
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualFactor_eval
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualFactor_coprime
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualFactor_eval_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualFiber_finrank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fiberRestriction
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fiberRestriction_apply
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fiberRestriction_eq_zero_iff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fiberRestriction_surjective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualThickening_finrank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualThickening_step
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_dvd_mul_diagonal_iff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_fiber
#print axioms FormalDerivativeRiemann.GeneralFunctionField.branch_derivative_isUnit
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_branch_taylor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_ratFunc_taylor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_branch
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_projection_taylor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_taylor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.taylor_minpoly_eq_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.taylor_coeff_mul
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_section_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.linearTaylorPoles_of_fixed_point
#print axioms FormalDerivativeRiemann.GeneralFunctionField.linearTaylorPoles_of_simple_root
#print axioms FormalDerivativeRiemann.GeneralFunctionField.linearTaylorPoles_of_quotient
#print axioms FormalDerivativeRiemann.GeneralFunctionField.linearTaylorPoles_projection
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_projection_taylor_with_poles
#print axioms FormalDerivativeRiemann.GeneralFunctionField.trueSection_mono
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_product_section
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_shift_power_section
#print axioms FormalDerivativeRiemann.GeneralFunctionField.uniform_family_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_family_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_powerBasis_family_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.PoleFiltration.bounded_of_simple_root
#print axioms FormalDerivativeRiemann.GeneralFunctionField.PoleFiltration.bounded_projection
#print axioms FormalDerivativeRiemann.GeneralFunctionField.matrixPoleFiltration
#print axioms FormalDerivativeRiemann.GeneralFunctionField.branch_scalar_section
#print axioms FormalDerivativeRiemann.GeneralFunctionField.branch_coordinate_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.branch_family_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residualCoordinateBasis
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_family_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.finite_effective_sections
#print axioms FormalDerivativeRiemann.GeneralFunctionField.jetCoordinates_eq_zero_iff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mem_jetVanishing_iff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.jetVanishing_step
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_jet_bound
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_full_section_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.full_section_dim_le
#print axioms FormalDerivativeRiemann.GeneralFunctionField.true_section_dim_le
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_projection_pole
#print axioms FormalDerivativeRiemann.GeneralFunctionField.independent_projectionFamily
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_family_sections
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_family_dim
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_block_rounding
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_projection_first_factor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_jet_initial
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_jet_cost
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_projection_witness
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_diagonal_projection_witness
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_projection_witness
#print axioms FormalDerivativeRiemann.GeneralFunctionField.graph_order_of_jet_approx
#print axioms FormalDerivativeRiemann.GeneralFunctionField.diagonal_graph_order_of_jet_approx
#print axioms FormalDerivativeRiemann.GeneralFunctionField.jetValue_mul_order
#print axioms FormalDerivativeRiemann.GeneralFunctionField.JetMatch.mul
#print axioms FormalDerivativeRiemann.GeneralFunctionField.finite_frobenius_error
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionFamily_jetMatch
#print axioms FormalDerivativeRiemann.GeneralFunctionField.diagonal_order_of_generator_match
#print axioms FormalDerivativeRiemann.GeneralFunctionField.jetMatch_eval_map
#print axioms FormalDerivativeRiemann.GeneralFunctionField.jetValue_cancel_right
#print axioms FormalDerivativeRiemann.GeneralFunctionField.jetMatch_of_mul_right
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_jetMatch_ratFunc
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_eval_near_unit
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_fiber_root
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_generator_match
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fixed_exception_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.fixed_count_le_of_orders
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_fixed_count_upper
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_low_coeff_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_jet_unique
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_root_sub_isUnit
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_eval₂_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_jet_multiple
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_taylor_agree
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projectionRow_multiple
#print axioms FormalDerivativeRiemann.GeneralFunctionField.corrected_rows_vanish
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_graph_order
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_residual_root
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_residual_graph_order
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_coordinate_motion
#print axioms FormalDerivativeRiemann.GeneralFunctionField.integral_order_iff_mem_pow
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_all_integral_motion
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeDegree_dvd_of_fixed
#print axioms FormalDerivativeRiemann.GeneralFunctionField.not_all_fixed_mod_sq
#print axioms FormalDerivativeRiemann.GeneralFunctionField.cofinite_projection_regular
#print axioms FormalDerivativeRiemann.GeneralFunctionField.residual_exception_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.count_le_of_exceptional_orders
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_residual_count_upper
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_square_point_error
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_eulerB_even_error
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_norm_of_numerator
#print axioms FormalDerivativeRiemann.GeneralFunctionField.finite_signed_sections
#print axioms FormalDerivativeRiemann.GeneralFunctionField.principalSectionEquiv
#print axioms FormalDerivativeRiemann.GeneralFunctionField.section_rank_principal
#print axioms FormalDerivativeRiemann.GeneralFunctionField.true_uniformizer
#print axioms FormalDerivativeRiemann.GeneralFunctionField.signed_full_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.true_rank_step
#print axioms FormalDerivativeRiemann.GeneralFunctionField.sectionDefect_principal
#print axioms FormalDerivativeRiemann.GeneralFunctionField.sectionDefect_mono
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_covers_place
#print axioms FormalDerivativeRiemann.GeneralFunctionField.projection_covers_divisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_sectionDefect_bound
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_max_sectionDefect
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_effective_translate
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_stable_section_rank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveClass_card_le_of_shift
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effectiveClass_card_eq_of_shift
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_stable_euler_coeff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.effective_of_positive_count
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eventually_effective_even
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_degree_two_divisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.euler_coeff_step_two
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZeta_rational_squared
#print axioms FormalDerivativeRiemann.GeneralFunctionField.impossible_even_convolution
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eventually_effective_growth
#print axioms FormalDerivativeRiemann.GeneralFunctionField.even_convolution_of_no_odd
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_odd_effective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_degree_one_divisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.euler_coeff_step_one
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZeta_rational
#print axioms FormalDerivativeRiemann.GeneralFunctionField.numerator_eq_reverse_roots
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZeta_has_spectrum
#print axioms FormalDerivativeRiemann.GeneralFunctionField.spectrum_norm_le
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_bounded_euler_spectrum
#print axioms FormalDerivativeRiemann.GeneralFunctionField.true_sections_intersection
#print axioms FormalDerivativeRiemann.GeneralFunctionField.split_section_gap
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_split_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.partialSections_apply
#print axioms FormalDerivativeRiemann.GeneralFunctionField.partialSections_mono
#print axioms FormalDerivativeRiemann.GeneralFunctionField.partialSections_inter
#print axioms FormalDerivativeRiemann.GeneralFunctionField.splitSections_mono
#print axioms FormalDerivativeRiemann.GeneralFunctionField.splitSections_inter
#print axioms FormalDerivativeRiemann.GeneralFunctionField.finrank_map_quotient_section
#print axioms FormalDerivativeRiemann.GeneralFunctionField.split_image_finrank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.enlarge_split_budget
#print axioms FormalDerivativeRiemann.GeneralFunctionField.onTrue_add
#print axioms FormalDerivativeRiemann.GeneralFunctionField.onTrue_sub
#print axioms FormalDerivativeRiemann.GeneralFunctionField.onTrue_single
#print axioms FormalDerivativeRiemann.GeneralFunctionField.split_quotient_rank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.gapDual_rank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mulFunctional_apply
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mulFunctional_injective
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mul_partial_section
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mulFunctional_mem
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mulFunctional_shift
#print axioms FormalDerivativeRiemann.GeneralFunctionField.onTrue_sup
#print axioms FormalDerivativeRiemann.GeneralFunctionField.gapDual_sup
#print axioms FormalDerivativeRiemann.GeneralFunctionField.negative_section_rank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.mulFunctional_rank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.gapDual_proportional
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_two_true_places
#print axioms FormalDerivativeRiemann.GeneralFunctionField.onTrue_le_of_degree
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_last_exception
#print axioms FormalDerivativeRiemann.GeneralFunctionField.gapDual_ne_bot_iff
#print axioms FormalDerivativeRiemann.GeneralFunctionField.exists_dual_divisor
#print axioms FormalDerivativeRiemann.GeneralFunctionField.zero_section_rank
#print axioms FormalDerivativeRiemann.GeneralFunctionField.functionField_riemann_roch
#print axioms FormalDerivativeRiemann.GeneralFunctionField.represents_of_rank_pos
#print axioms FormalDerivativeRiemann.GeneralFunctionField.euler_coeff_weighted_classes
#print axioms FormalDerivativeRiemann.GeneralFunctionField.class_number_stable
#print axioms FormalDerivativeRiemann.GeneralFunctionField.euler_coeff_above_canonical
#print axioms FormalDerivativeRiemann.GeneralFunctionField.canonical_exception
#print axioms FormalDerivativeRiemann.GeneralFunctionField.euler_coeff_canonical
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZeta_numerator_degree_le
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZeta_numerator_top
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZeta_numerator_invariants
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaPolynomial_spec
#print axioms FormalDerivativeRiemann.GeneralFunctionField.functionField_inverse_root_RH
#print axioms FormalDerivativeRiemann.GeneralFunctionField.functionField_numerator_RH
#print axioms FormalDerivativeRiemann.GeneralFunctionField.functionField_zeta_zero_RH
#print axioms FormalDerivativeRiemann.GeneralFunctionField.functionField_zeta_critical_line
#print axioms FormalDerivativeRiemann.ClassicalZeta.logDeriv_pole_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.no_analytic_readout_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredSum_eq
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredWeight_LSeries
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredSum_below_one
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredSum_locallyIntegrable
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredSum_mellin
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredReadout_eq_mellin
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredSum_growth
#print axioms FormalDerivativeRiemann.ClassicalZeta.centeredMellin_analytic
#print axioms FormalDerivativeRiemann.ClassicalZeta.psi_error_not_isBigO_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.psi_error_exceeds_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.reflected_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_psi_error
#print axioms FormalDerivativeRiemann.ClassicalZeta.primePowerTail_bound
#print axioms FormalDerivativeRiemann.ClassicalZeta.psi_error_of_theta
#print axioms FormalDerivativeRiemann.ClassicalZeta.theta_error_not_isBigO_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_theta_error
#print axioms FormalDerivativeRiemann.ClassicalZeta.dyadic_growth
#print axioms FormalDerivativeRiemann.ClassicalZeta.theta_error_of_interval
#print axioms FormalDerivativeRiemann.ClassicalZeta.interval_error_exceeds_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_interval_error
#print axioms FormalDerivativeRiemann.ClassicalZeta.intervalProduct_pos
#print axioms FormalDerivativeRiemann.ClassicalZeta.primorial_split_half
#print axioms FormalDerivativeRiemann.ClassicalZeta.intervalError_eq_log
#print axioms FormalDerivativeRiemann.ClassicalZeta.odd_endpoint_obstruction
#print axioms FormalDerivativeRiemann.ClassicalZeta.intervalProduct_dvd_corrected_choose
#print axioms FormalDerivativeRiemann.ClassicalZeta.intervalProduct_exceeds_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorCount_eq
#print axioms FormalDerivativeRiemann.ClassicalZeta.mellin_small_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorCount_convergent
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorCount_mellin
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_small
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_bound
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_local
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_growth
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_convergent
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_analytic
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_mellin_absolutely
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_mellin_strip
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_vanishes_at_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.blendError_integrable
#print axioms FormalDerivativeRiemann.ClassicalZeta.blend_residual_moment
#print axioms FormalDerivativeRiemann.ClassicalZeta.blendError_lower_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_blend_approximation
#print axioms FormalDerivativeRiemann.ClassicalZeta.log_factorial_floor_count
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_prime_readout
#print axioms FormalDerivativeRiemann.ClassicalZeta.binomialMass_factorial
#print axioms FormalDerivativeRiemann.ClassicalZeta.intervalProduct_dvd_binomialMass
#print axioms FormalDerivativeRiemann.ClassicalZeta.binomialKernel_eq
#print axioms FormalDerivativeRiemann.ClassicalZeta.binomialKernel_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.binomialMass_prime_readout
#print axioms FormalDerivativeRiemann.ClassicalZeta.recipScale_bounds
#print axioms FormalDerivativeRiemann.ClassicalZeta.floorBlend_grid
#print axioms FormalDerivativeRiemann.ClassicalZeta.split_grid_integral
#print axioms FormalDerivativeRiemann.ClassicalZeta.grid_power_mass
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridTail_step
#print axioms FormalDerivativeRiemann.ClassicalZeta.blendError_eq_prefix_add_tail
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridTail_le
#print axioms FormalDerivativeRiemann.ClassicalZeta.blendError_le_gridBudget
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridBudget_lower_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_gridBudget
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridDivisor_pos
#print axioms FormalDerivativeRiemann.ClassicalZeta.grid_sum_shift
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridMu_divisors
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridValue_succ
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridMu_exact
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_balanced
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_value
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_exact
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_first_miss
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridValue_jump
#print axioms FormalDerivativeRiemann.ClassicalZeta.exact_grid_prime_weight
#print axioms FormalDerivativeRiemann.ClassicalZeta.exact_grid_weight_lower
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_prefix
#print axioms FormalDerivativeRiemann.ClassicalZeta.primeCounting_succ_le_grid_mass
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridTailBound_lower_of_exact
#print axioms FormalDerivativeRiemann.ClassicalZeta.exact_grid_tail_bound_diverges
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_immediate_budget_tends_to_infty
#print axioms FormalDerivativeRiemann.ClassicalZeta.norm_gridMu_le_one
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridCorrection_bound
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_mass_upper
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_far_tail_upper
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_far_tail_tends_to_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.muWindow_eq_prefix
#print axioms FormalDerivativeRiemann.ClassicalZeta.muWindow_budget_eq
#print axioms FormalDerivativeRiemann.ClassicalZeta.muWindow_lower_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_muWindow
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridCorrection_harmonic
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridMu_floor_sum
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridCorrection_mod
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridCorrection_linear
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_mass_linear
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_square_tail_upper
#print axioms FormalDerivativeRiemann.ClassicalZeta.balancedMu_square_tail_tends_to_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.muSquareWindow_eq_prefix
#print axioms FormalDerivativeRiemann.ClassicalZeta.muSquareWindow_budget_eq
#print axioms FormalDerivativeRiemann.ClassicalZeta.muSquareWindow_lower_of_zero
#print axioms FormalDerivativeRiemann.ClassicalZeta.rh_of_muSquareWindow
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_formula
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_signed
#print axioms FormalDerivativeRiemann.ClassicalZeta.gridCorrection_step
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_step
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_telescope
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_quotients
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_first_band
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_le_unsigned
#print axioms FormalDerivativeRiemann.ClassicalZeta.unsignedMuRow_prime_lower
#print axioms FormalDerivativeRiemann.ClassicalZeta.primeCounting_dominates_power
#print axioms FormalDerivativeRiemann.ClassicalZeta.unsignedMuRow_large
#print axioms FormalDerivativeRiemann.ClassicalZeta.cellMass_nonneg
#print axioms FormalDerivativeRiemann.ClassicalZeta.cellMass_sum
#print axioms FormalDerivativeRiemann.ClassicalZeta.muSquareWindow_le_unsigned
#print axioms FormalDerivativeRiemann.ClassicalZeta.unsigned_block_lower
#print axioms FormalDerivativeRiemann.ClassicalZeta.unsignedMuWindow_diverges
#print axioms FormalDerivativeRiemann.ClassicalZeta.residueRatio_bounds
#print axioms FormalDerivativeRiemann.ClassicalZeta.residueRatio_cast
#print axioms FormalDerivativeRiemann.ClassicalZeta.signedCell_abs_le
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_fractional
#print axioms FormalDerivativeRiemann.ClassicalZeta.muResidual_eq_signedCell
#print axioms FormalDerivativeRiemann.Dedekind.normCount_apply
#print axioms FormalDerivativeRiemann.Dedekind.normCount_LSeries
#print axioms FormalDerivativeRiemann.Dedekind.normCount_not_summable
#print axioms FormalDerivativeRiemann.Dedekind.raw_zeta_zero_of_re_le_one
#print axioms FormalDerivativeRiemann.Dedekind.normCount_partial
#print axioms FormalDerivativeRiemann.Dedekind.normCount_mean
#print axioms FormalDerivativeRiemann.Dedekind.normCount_summable_iff
#print axioms FormalDerivativeRiemann.Dedekind.normCount_abscissa
#print axioms FormalDerivativeRiemann.Dedekind.normWeight_summable
#print axioms FormalDerivativeRiemann.Dedekind.dedekindZeta_hasDerivAt
#print axioms FormalDerivativeRiemann.Dedekind.idealTerm_zero
#print axioms FormalDerivativeRiemann.Dedekind.idealTerm_one
#print axioms FormalDerivativeRiemann.Dedekind.idealTerm_mul
#print axioms FormalDerivativeRiemann.Dedekind.normCount_term_eq
#print axioms FormalDerivativeRiemann.Dedekind.idealTerm_summable
#print axioms FormalDerivativeRiemann.Dedekind.dedekindZeta_eq_tsum_ideal
#print axioms FormalDerivativeRiemann.Dedekind.norm_sift_le
#print axioms FormalDerivativeRiemann.Dedekind.sift_summable
#print axioms FormalDerivativeRiemann.Dedekind.sift_mul
#print axioms FormalDerivativeRiemann.Dedekind.sift_insert
#print axioms FormalDerivativeRiemann.Dedekind.sift_tsum
#print axioms FormalDerivativeRiemann.Dedekind.sift_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.sift_limit
#print axioms FormalDerivativeRiemann.Dedekind.dedekindZeta_ne_zero
#print axioms FormalDerivativeRiemann.Dedekind.inverse_euler_product
#print axioms FormalDerivativeRiemann.Dedekind.normWeight_div_eq_neg_logDeriv
#print axioms FormalDerivativeRiemann.Dedekind.prime_norm_gt_one
#print axioms FormalDerivativeRiemann.Dedekind.prime_term_norm_lt_one
#print axioms FormalDerivativeRiemann.Dedekind.inverseFactor_ne_zero
#print axioms FormalDerivativeRiemann.Dedekind.idealTerm_hasDerivAt
#print axioms FormalDerivativeRiemann.Dedekind.inverseFactor_hasDerivAt
#print axioms FormalDerivativeRiemann.Dedekind.inverseFactor_locally_uniform
#print axioms FormalDerivativeRiemann.Dedekind.inverseProduct_logDeriv
#print axioms FormalDerivativeRiemann.Dedekind.prime_logDeriv_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.primePowerTerm_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.iterated_primePower_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.primePowerTerm_norm
#print axioms FormalDerivativeRiemann.Dedekind.primePower_summable
#print axioms FormalDerivativeRiemann.Dedekind.primePower_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.powerNorm_gt_one
#print axioms FormalDerivativeRiemann.Dedekind.primePower_injective
#print axioms FormalDerivativeRiemann.Dedekind.powerNorm_finite
#print axioms FormalDerivativeRiemann.Dedekind.idealTerm_pow
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_term
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.normCount_one
#print axioms FormalDerivativeRiemann.Dedekind.normCount_isUnit
#print axioms FormalDerivativeRiemann.Dedekind.normCount_inverse
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_mul_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_mul_normCount
#print axioms FormalDerivativeRiemann.Dedekind.logDerivative_normCount
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_divisor_sum
#print axioms FormalDerivativeRiemann.Dedekind.primePowerTerm_shift
#print axioms FormalDerivativeRiemann.Dedekind.primePowerTerm_three_point
#print axioms FormalDerivativeRiemann.Dedekind.neg_logDeriv_three_point
#print axioms FormalDerivativeRiemann.Dedekind.centeredIdeal_summable
#print axioms FormalDerivativeRiemann.Dedekind.idealError_mean
#print axioms FormalDerivativeRiemann.Dedekind.errorStep_partial
#print axioms FormalDerivativeRiemann.Dedekind.errorStep_le
#print axioms FormalDerivativeRiemann.Dedekind.errorStep_summable
#print axioms FormalDerivativeRiemann.Dedekind.errorStep_mean
#print axioms FormalDerivativeRiemann.Dedekind.errorStep_abel
#print axioms FormalDerivativeRiemann.Dedekind.centeredIdeal_LSeries
#print axioms FormalDerivativeRiemann.Dedekind.centeredIdeal_mellin_le
#print axioms FormalDerivativeRiemann.Dedekind.centeredIdeal_abel_shift
#print axioms FormalDerivativeRiemann.Dedekind.dedekindZeta_vertical_abel
#print axioms FormalDerivativeRiemann.Dedekind.horizontal_log_norm
#print axioms FormalDerivativeRiemann.Dedekind.threeLog_hasDerivAt
#print axioms FormalDerivativeRiemann.Dedekind.threeLog_antitone
#print axioms FormalDerivativeRiemann.Dedekind.exp_threeLog
#print axioms FormalDerivativeRiemann.Dedekind.threeProd_lower
#print axioms FormalDerivativeRiemann.Dedekind.inverse_fourth_bound
#print axioms FormalDerivativeRiemann.Dedekind.inverse_vertical_abel
#print axioms FormalDerivativeRiemann.Dedekind.boundary_ne_zero_of_vertical_match
#print axioms FormalDerivativeRiemann.Dedekind.continuation_ne_zero_on_one
#print axioms FormalDerivativeRiemann.Dedekind.classToMultiples_val
#print axioms FormalDerivativeRiemann.Dedekind.coneToMultiples_norm
#print axioms FormalDerivativeRiemann.Dedekind.coneClassEquiv_norm
#print axioms FormalDerivativeRiemann.Dedekind.coneHeight_eq
#print axioms FormalDerivativeRiemann.Dedekind.coneHeight_pos
#print axioms FormalDerivativeRiemann.Dedekind.repeat_torsion_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.cone_weight_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.class_ideal_summable
#print axioms FormalDerivativeRiemann.Dedekind.classZeta_cone_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.nonzero_ideal_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.sum_classZeta
#print axioms FormalDerivativeRiemann.Dedekind.coneSeries_eq
#print axioms FormalDerivativeRiemann.Dedekind.inverseRep_mk
#print axioms FormalDerivativeRiemann.Dedekind.dedekindZeta_eq_coneSeries
#print axioms FormalDerivativeRiemann.Dedekind.boundedCone_finite
#print axioms FormalDerivativeRiemann.Dedekind.sum_coneCount
#print axioms FormalDerivativeRiemann.Dedekind.idealError_eq_coneCount
#print axioms FormalDerivativeRiemann.Dedekind.residueDiff_summable
#print axioms FormalDerivativeRiemann.Dedekind.residueDiff_tsum
#print axioms FormalDerivativeRiemann.Dedekind.scaled_residueDiff_tsum
#print axioms FormalDerivativeRiemann.Dedekind.scaleDefect_residueDiff
#print axioms FormalDerivativeRiemann.Dedekind.scaleDefect_iterate
#print axioms FormalDerivativeRiemann.Dedekind.residueSplit_apply
#print axioms FormalDerivativeRiemann.Dedekind.coordinate_nsmul_injective
#print axioms FormalDerivativeRiemann.Dedekind.archLattice_rank
#print axioms FormalDerivativeRiemann.Dedekind.lattice_scaleDefect
#print axioms FormalDerivativeRiemann.Dedekind.latticeZetaTerm_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.latticeZetaTerm_scale
#print axioms FormalDerivativeRiemann.Dedekind.cone_scaleDefect
#print axioms FormalDerivativeRiemann.Dedekind.dilationFactor_zero_re
#print axioms FormalDerivativeRiemann.Dedekind.iteratedConeDefect_eq
#print axioms FormalDerivativeRiemann.Dedekind.latticeReadout_eq
#print axioms FormalDerivativeRiemann.Dedekind.lattice_multiplier_ne_zero
#print axioms FormalDerivativeRiemann.Dedekind.normAtPlace_smooth
#print axioms FormalDerivativeRiemann.Dedekind.archNorm_smooth
#print axioms FormalDerivativeRiemann.Dedekind.archLog_smooth
#print axioms FormalDerivativeRiemann.Dedekind.archZetaKernel_joint_smooth
#print axioms FormalDerivativeRiemann.Dedekind.archZetaKernel_smooth
#print axioms FormalDerivativeRiemann.Dedekind.archZetaKernel_smul
#print axioms FormalDerivativeRiemann.Dedekind.smoothZetaTerm_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.smoothZetaTerm_scale
#print axioms FormalDerivativeRiemann.Dedekind.smoothDefect_eq
#print axioms FormalDerivativeRiemann.Dedekind.smoothReadout_eq
#print axioms FormalDerivativeRiemann.Dedekind.LogWeight.finite_reduction
#print axioms FormalDerivativeRiemann.Dedekind.eventually_outside_unit_cone
#print axioms FormalDerivativeRiemann.Dedekind.archZetaKernel_eventually_zero
#print axioms FormalDerivativeRiemann.Dedekind.LogWeight.distribute
#print axioms FormalDerivativeRiemann.Dedekind.smoothLatticeTerm_unfold
#print axioms FormalDerivativeRiemann.Dedekind.smoothLatticeTerm_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.smoothClass_weight_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.exists_logUnit
#print axioms FormalDerivativeRiemann.Dedekind.logUnit_spec
#print axioms FormalDerivativeRiemann.Dedekind.unit_preserves_archLattice
#print axioms FormalDerivativeRiemann.Dedekind.unfoldCone_norm
#print axioms FormalDerivativeRiemann.Dedekind.unfoldCone_log
#print axioms FormalDerivativeRiemann.Dedekind.unfoldCone_injective
#print axioms FormalDerivativeRiemann.Dedekind.mem_range_unfoldCone
#print axioms FormalDerivativeRiemann.Dedekind.logTranslate_local
#print axioms FormalDerivativeRiemann.Dedekind.logTranslate_summable
#print axioms FormalDerivativeRiemann.Dedekind.logPeriod_contDiff
#print axioms FormalDerivativeRiemann.Dedekind.logPeriod_translate
#print axioms FormalDerivativeRiemann.Dedekind.logWeight_nonempty
#print axioms FormalDerivativeRiemann.Dedekind.residueDiff_derivative_bound
#print axioms FormalDerivativeRiemann.Dedekind.residueDiff_iterate_bound
#print axioms FormalDerivativeRiemann.Dedekind.residueDiff_transport
#print axioms FormalDerivativeRiemann.Dedekind.compact_tube_derivatives
#print axioms FormalDerivativeRiemann.Dedekind.normalized_difference_bound
#print axioms FormalDerivativeRiemann.Dedekind.scaled_power_bound
#print axioms FormalDerivativeRiemann.Dedekind.smooth_residue_decay
#print axioms FormalDerivativeRiemann.Dedekind.smooth_lattice_decay
#print axioms FormalDerivativeRiemann.Dedekind.smoothZetaTerm_entire
#print axioms FormalDerivativeRiemann.Dedekind.diffTerm_entire
#print axioms FormalDerivativeRiemann.Dedekind.archLattice_finite_ball
#print axioms FormalDerivativeRiemann.Dedekind.diffTerm_majorant
#print axioms FormalDerivativeRiemann.Dedekind.diffTerm_pos_majorant
#print axioms FormalDerivativeRiemann.Dedekind.diffTerm_tsum_differentiable
#print axioms FormalDerivativeRiemann.Dedekind.smoothDefect_differentiable
#print axioms FormalDerivativeRiemann.Dedekind.smoothReadout_differentiable
#print axioms FormalDerivativeRiemann.Dedekind.zetaScale_differentiable
#print axioms FormalDerivativeRiemann.Dedekind.zetaScale_nonzero
#print axioms FormalDerivativeRiemann.Dedekind.smoothReadout_compatible
#print axioms FormalDerivativeRiemann.Dedekind.smoothReadout_quotient_eq
#print axioms FormalDerivativeRiemann.Dedekind.exp_log_of_scale_zero
#print axioms FormalDerivativeRiemann.Dedekind.exists_zetaScale_nonzero
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_eq_readout
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_eq_series
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_differentiable
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_analytic
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_ne_zero_of_one_le
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_zero_iff_readout
#print axioms FormalDerivativeRiemann.Dedekind.continued_logDeriv_series
#print axioms FormalDerivativeRiemann.Dedekind.formalLog_continued_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.readoutRegion_preconnected
#print axioms FormalDerivativeRiemann.Dedekind.readoutRegion_spec
#print axioms FormalDerivativeRiemann.Dedekind.continued_logDeriv_pole
#print axioms FormalDerivativeRiemann.Dedekind.primeError_eq
#print axioms FormalDerivativeRiemann.Dedekind.primeDeviation_summable
#print axioms FormalDerivativeRiemann.Dedekind.primeDeviation_series
#print axioms FormalDerivativeRiemann.Dedekind.primeDeviation_no_extension
#print axioms FormalDerivativeRiemann.Dedekind.primeStep_small
#print axioms FormalDerivativeRiemann.Dedekind.primeStep_integrable
#print axioms FormalDerivativeRiemann.Dedekind.primeStep_mellin
#print axioms FormalDerivativeRiemann.Dedekind.primeStep_analytic
#print axioms FormalDerivativeRiemann.Dedekind.primeError_not_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.primeError_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.primeError_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.primePower_even
#print axioms FormalDerivativeRiemann.Dedekind.primePower_odd
#print axioms FormalDerivativeRiemann.Dedekind.higherTerm_summable
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_split
#print axioms FormalDerivativeRiemann.Dedekind.maskedPower_summable
#print axioms FormalDerivativeRiemann.Dedekind.higherWeight_summable
#print axioms FormalDerivativeRiemann.Dedekind.primeError_split
#print axioms FormalDerivativeRiemann.Dedekind.higherSum_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.thetaError_not_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.thetaError_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.thetaError_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.rationalBase_prime
#print axioms FormalDerivativeRiemann.Dedekind.rationalBase_pow
#print axioms FormalDerivativeRiemann.Dedekind.rationalBase_small
#print axioms FormalDerivativeRiemann.Dedekind.degree_mass_le
#print axioms FormalDerivativeRiemann.Dedekind.local_log_mass_le
#print axioms FormalDerivativeRiemann.Dedekind.finite_prime_cut
#print axioms FormalDerivativeRiemann.Dedekind.mem_primeCut
#print axioms FormalDerivativeRiemann.Dedekind.primeNormWeight_cut
#print axioms FormalDerivativeRiemann.Dedekind.thetaError_cut
#print axioms FormalDerivativeRiemann.Dedekind.thetaError_degrees
#print axioms FormalDerivativeRiemann.Dedekind.higherDegreeMass_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.higherDegreeMass_le_theta
#print axioms FormalDerivativeRiemann.Dedekind.higherDegreeMass_le_sqrt
#print axioms FormalDerivativeRiemann.Dedekind.higherDegreeMass_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_not_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.degreeOne_norm
#print axioms FormalDerivativeRiemann.Dedekind.mem_linearPrimes
#print axioms FormalDerivativeRiemann.Dedekind.linearMultiplicity_le
#print axioms FormalDerivativeRiemann.Dedekind.linearPrimes_fiber
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_rational_sum
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_decompose
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_of_two_bounds
#print axioms FormalDerivativeRiemann.Dedekind.splitBias_or_rational_obstruction
#print axioms FormalDerivativeRiemann.Dedekind.splitBias_exceeds_of_rational_bound
#print axioms FormalDerivativeRiemann.Dedekind.splitBias_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.linearPrimes_iff_prime_norm
#print axioms FormalDerivativeRiemann.Dedekind.reduction_ker_norm
#print axioms FormalDerivativeRiemann.Dedekind.reduction_ker_injective
#print axioms FormalDerivativeRiemann.Dedekind.reductionPrime_bijective
#print axioms FormalDerivativeRiemann.Dedekind.linearMultiplicity_eq_reductions
#print axioms FormalDerivativeRiemann.Dedekind.reductionCount_coprime
#print axioms FormalDerivativeRiemann.Dedekind.reductionCount_two_primes
#print axioms FormalDerivativeRiemann.Dedekind.splitBias_reductionCount
#print axioms FormalDerivativeRiemann.Dedekind.reductionError_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.tableSolution_iff
#print axioms FormalDerivativeRiemann.Dedekind.tableSolution_mul
#print axioms FormalDerivativeRiemann.Dedekind.reduction_basis_eval
#print axioms FormalDerivativeRiemann.Dedekind.reductionCount_table
#print axioms FormalDerivativeRiemann.Dedekind.linearMultiplicity_table
#print axioms FormalDerivativeRiemann.Dedekind.tableSolution_integer_iff
#print axioms FormalDerivativeRiemann.Dedekind.no_integral_reduction
#print axioms FormalDerivativeRiemann.Dedekind.fixed_vector_divisor
#print axioms FormalDerivativeRiemann.Dedekind.fixed_vector_finite
#print axioms FormalDerivativeRiemann.Dedekind.canonical_in_box
#print axioms FormalDerivativeRiemann.Dedekind.canonical_count
#print axioms FormalDerivativeRiemann.Dedekind.vectorReadout_eq
#print axioms FormalDerivativeRiemann.Dedekind.vectorReadout_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.vectorPrimes_product_dvd
#print axioms FormalDerivativeRiemann.Dedekind.vectorPrimes_log_bound
#print axioms FormalDerivativeRiemann.Dedekind.vectorPrimes_stabilize
#print axioms FormalDerivativeRiemann.Dedekind.exists_noninteger
#print axioms FormalDerivativeRiemann.Dedekind.minpoly_integer_value_ne_zero
#print axioms FormalDerivativeRiemann.Dedekind.reduction_dvd_minpoly
#print axioms FormalDerivativeRiemann.Dedekind.hitPrimes_prod_dvd
#print axioms FormalDerivativeRiemann.Dedekind.hitPrimes_log_le
#print axioms FormalDerivativeRiemann.Dedekind.norm_hitWeight_le
#print axioms FormalDerivativeRiemann.Dedekind.hitWeight_bound
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_avoiding
#print axioms FormalDerivativeRiemann.Dedekind.movingHitWeight_le
#print axioms FormalDerivativeRiemann.Dedekind.movingHitWeight_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.avoidingError_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.fullFold_eq
#print axioms FormalDerivativeRiemann.Dedekind.fullFold_summable
#print axioms FormalDerivativeRiemann.Dedekind.fullFold_series
#print axioms FormalDerivativeRiemann.Dedekind.foldedContinuation_analytic
#print axioms FormalDerivativeRiemann.Dedekind.fullFold_at_zero
#print axioms FormalDerivativeRiemann.Dedekind.properFold_smaller
#print axioms FormalDerivativeRiemann.Dedekind.properFold_sub
#print axioms FormalDerivativeRiemann.Dedekind.properFold_term
#print axioms FormalDerivativeRiemann.Dedekind.properFold_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.properContinuation_pole
#print axioms FormalDerivativeRiemann.Dedekind.properMass_summable_iff
#print axioms FormalDerivativeRiemann.Dedekind.properMass_diverges
#print axioms FormalDerivativeRiemann.Dedekind.properMass_no_contraction
#print axioms FormalDerivativeRiemann.Dedekind.properMass_square_iff
#print axioms FormalDerivativeRiemann.Dedekind.properFold_no_extension
#print axioms FormalDerivativeRiemann.Dedekind.properFold_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_le_vonMangoldt
#print axioms FormalDerivativeRiemann.Dedekind.mangoldt_divisor_weight
#print axioms FormalDerivativeRiemann.Dedekind.mangoldt_divisor_eventual
#print axioms FormalDerivativeRiemann.Dedekind.normCount_log_le
#print axioms FormalDerivativeRiemann.Dedekind.normCount_rpow_bound
#print axioms FormalDerivativeRiemann.Dedekind.normCount_le_sq
#print axioms FormalDerivativeRiemann.Dedekind.groupedMass_square_summable
#print axioms FormalDerivativeRiemann.Dedekind.groupedMass_square_iff
#print axioms FormalDerivativeRiemann.Dedekind.groupedMass_square_diverges
#print axioms FormalDerivativeRiemann.Dedekind.ratio_row_card
#print axioms FormalDerivativeRiemann.Dedekind.ratio_col_card
#print axioms FormalDerivativeRiemann.Dedekind.ratioBox_card
#print axioms FormalDerivativeRiemann.Dedekind.small_reduced_ratio
#print axioms FormalDerivativeRiemann.Dedekind.ratioContribution_le
#print axioms FormalDerivativeRiemann.Dedekind.heatPairs_split_ratios
#print axioms FormalDerivativeRiemann.Dedekind.ratioContribution_uniform
#print axioms FormalDerivativeRiemann.Dedekind.outsideRatios_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.outsideRatioBox_height
#print axioms FormalDerivativeRiemann.Dedekind.outsideRatioBox_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_real
#print axioms FormalDerivativeRiemann.Dedekind.splitWeight_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.splitWeight_le
#print axioms FormalDerivativeRiemann.Dedekind.splitTheta_le
#print axioms FormalDerivativeRiemann.Dedekind.splitDiagonal_le
#print axioms FormalDerivativeRiemann.Dedekind.splitCRT_local
#print axioms FormalDerivativeRiemann.Dedekind.splitCRT_add_diagonal
#print axioms FormalDerivativeRiemann.Dedekind.centeredCRT_identity
#print axioms FormalDerivativeRiemann.Dedekind.splitDiagonal_rpow
#print axioms FormalDerivativeRiemann.Dedekind.centeredCRT_lower
#print axioms FormalDerivativeRiemann.Dedekind.centeredCRT_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.centeredCRT_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.splitDiagonal_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.centeredCRT_upper_iff
#print axioms FormalDerivativeRiemann.Dedekind.realApproachOne
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_meromorphic_one
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_residue
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_one
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_near
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_analytic
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_nonzero
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_nonzero_near_one
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_simple_pole
#print axioms FormalDerivativeRiemann.Dedekind.primeBoundary_analytic
#print axioms FormalDerivativeRiemann.Dedekind.primeBoundary_series
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_real
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_range_le
#print axioms FormalDerivativeRiemann.Dedekind.primePower_mean
#print axioms FormalDerivativeRiemann.Dedekind.primeError_mean
#print axioms FormalDerivativeRiemann.Dedekind.thetaError_mean
#print axioms FormalDerivativeRiemann.Dedekind.degreeOneError_mean
#print axioms FormalDerivativeRiemann.Dedekind.splitTheta_mean
#print axioms FormalDerivativeRiemann.Dedekind.heightBox_compact
#print axioms FormalDerivativeRiemann.Dedekind.heightBox_convex
#print axioms FormalDerivativeRiemann.Dedekind.heightBox_pos
#print axioms FormalDerivativeRiemann.Dedekind.heightBox_bounds
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_variation
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_boundary_min
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_lower_horizontal
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_lower_band
#print axioms FormalDerivativeRiemann.Dedekind.primeBoundary_band_bound
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_finite_band
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_zero_free_band
#print axioms FormalDerivativeRiemann.Dedekind.dedekindZeta_horizontal_limit
#print axioms FormalDerivativeRiemann.Dedekind.threeProd_horizontal_limit
#print axioms FormalDerivativeRiemann.Dedekind.one_le_threeProd
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_norm_right
#print axioms FormalDerivativeRiemann.Dedekind.regular_three_lower
#print axioms FormalDerivativeRiemann.Dedekind.reflected_distances
#print axioms FormalDerivativeRiemann.Dedekind.regular_zero_gap
#print axioms FormalDerivativeRiemann.Dedekind.regular_zero_residue
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_zero_distance
#print axioms FormalDerivativeRiemann.Dedekind.residueBandWidth_pos
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_band_of_bound
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_residue_band
#print axioms FormalDerivativeRiemann.Dedekind.cauchyBox_compact
#print axioms FormalDerivativeRiemann.Dedekind.heightBox_disk
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_cauchyBox
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_band_of_value_bound
#print axioms FormalDerivativeRiemann.Dedekind.dilationFactor_eq_sub_pow
#print axioms FormalDerivativeRiemann.Dedekind.dilationFactor_vertical
#print axioms FormalDerivativeRiemann.Dedekind.dilationFactor_horizontal
#print axioms FormalDerivativeRiemann.Dedekind.exists_dilation_height
#print axioms FormalDerivativeRiemann.Dedekind.cauchyBox_mono
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_frontier_bound
#print axioms FormalDerivativeRiemann.Dedekind.dilationFactor_frontier
#print axioms FormalDerivativeRiemann.Dedekind.exists_zetaScale_box
#print axioms FormalDerivativeRiemann.Dedekind.cauchyBox_pole_distance
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_box_of_readout
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_band_of_readout
#print axioms FormalDerivativeRiemann.Dedekind.heightBox_bound_floor
#print axioms FormalDerivativeRiemann.Dedekind.residueBandWidth_ceiling
#print axioms FormalDerivativeRiemann.Dedekind.residueBandWidth_le_one_div_32
#print axioms FormalDerivativeElementary.inv_iteratedDeriv_majorant
#print axioms FormalDerivativeElementary.nonzero_of_log_readings
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_disk_of_buffer
#print axioms FormalDerivativeRiemann.Dedekind.mangoldt_abscissa_lt
#print axioms FormalDerivativeRiemann.Dedekind.iteratedDeriv_shift_inv
#print axioms FormalDerivativeRiemann.Dedekind.bufferedReading_jet
#print axioms FormalDerivativeRiemann.Dedekind.logMoment_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.bufferedReading_nonneg_iff
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_unbounded
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_frequently
#print axioms FormalDerivativeRiemann.Dedekind.eventually_in_moment_disk
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_zero_obstruction
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_ne_zero_of_moment_lower
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_of_cauchy
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_of_zero_free
#print axioms FormalDerivativeRiemann.Dedekind.right_half_iff_moment_lower
#print axioms FormalDerivativeRiemann.Dedekind.momentTerm_summable
#print axioms FormalDerivativeRiemann.Dedekind.momentTerm_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.momentTerm_tail
#print axioms FormalDerivativeRiemann.Dedekind.mem_momentWindow
#print axioms FormalDerivativeRiemann.Dedekind.windowMoment_le
#print axioms FormalDerivativeRiemann.Dedekind.windowMoment_error
#print axioms FormalDerivativeRiemann.Dedekind.windowDeficit_gap
#print axioms FormalDerivativeRiemann.Dedekind.windowDeficit_gap_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_rescale
#print axioms FormalDerivativeRiemann.Dedekind.windowDeficit_small_of_zero_free
#print axioms FormalDerivativeRiemann.Dedekind.windowDeficit_zero_obstruction
#print axioms FormalDerivativeRiemann.Dedekind.right_half_iff_window_lower
#print axioms FormalDerivativeRiemann.Dedekind.compositeMass_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.compositeMass_sum_le
#print axioms FormalDerivativeRiemann.Dedekind.compositeMass_summable
#print axioms FormalDerivativeRiemann.Dedekind.primeWindowMoment_le
#print axioms FormalDerivativeRiemann.Dedekind.compositeMoment_bound
#print axioms FormalDerivativeRiemann.Dedekind.primeWindowMoment_error
#print axioms FormalDerivativeRiemann.Dedekind.primeWindowMoment_gap_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.primeWindow_lower_of_zero_free
#print axioms FormalDerivativeRiemann.Dedekind.right_half_iff_prime_window
#print axioms FormalDerivativeRiemann.Dedekind.higherWeight_at_prime
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_at_prime
#print axioms FormalDerivativeRiemann.Dedekind.primeWindowMoment_eq_table
#print axioms FormalDerivativeRiemann.Dedekind.right_half_iff_table_moment
#print axioms FormalDerivativeRiemann.Dedekind.tangent_disk_height
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_tangent_disks
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_of_regular_disk
#print axioms FormalDerivativeRiemann.Dedekind.momentDeficit_tangent_bound
#print axioms FormalDerivativeRiemann.Dedekind.primeWindow_lower_of_moment_bound
#print axioms FormalDerivativeRiemann.Dedekind.tableMoment_tangent_lower
#print axioms FormalDerivativeRiemann.Dedekind.regularZeta_disks_of_gain
#print axioms FormalDerivativeRiemann.Dedekind.tableGain_inverse_center
#print axioms FormalDerivativeRiemann.Dedekind.tableGain_zero_obstruction
#print axioms FormalDerivativeRiemann.Dedekind.right_half_iff_fixed_table_gains
#print axioms FormalDerivativeRiemann.Dedekind.tableGain_three_quarters
#print axioms FormalDerivativeRiemann.Dedekind.missed_quadratic_value
#print axioms FormalDerivativeRiemann.Dedekind.exists_simultaneous_quadratic_miss
#print axioms FormalDerivativeRiemann.Dedekind.quadratic_integral_witness
#print axioms FormalDerivativeRiemann.Dedekind.quadratic_miss_no_reduction
#print axioms FormalDerivativeRiemann.Dedekind.exists_quadratic_no_reductions
#print axioms FormalDerivativeRiemann.Dedekind.primeWindow_zero_of_no_reductions
#print axioms FormalDerivativeRiemann.Dedekind.exists_quadratic_empty_windows
#print axioms FormalDerivativeRiemann.Dedekind.gain_target_pos
#print axioms FormalDerivativeRiemann.Dedekind.exists_quadratic_failing_windows
#print axioms FormalDerivativeRiemann.Dedekind.primeWindow_eventually_pos
#print axioms FormalDerivativeRiemann.Dedekind.quadratic_empty_prefix_then_pos
#print axioms FormalDerivativeRiemann.Dedekind.no_uniform_quadratic_window_threshold
#print axioms FormalDerivativeRiemann.Dedekind.residueHomQuotient
#print axioms FormalDerivativeRiemann.Dedekind.residuePolynomialRoots
#print axioms FormalDerivativeRiemann.Dedekind.reductionRootEquiv
#print axioms FormalDerivativeRiemann.Dedekind.primitive_exponent_pos
#print axioms FormalDerivativeRiemann.Dedekind.exists_full_degree_integer
#print axioms FormalDerivativeRiemann.Dedekind.exists_primitive_polynomial
#print axioms FormalDerivativeRiemann.Dedekind.linearMultiplicity_eq_root_count
#print axioms FormalDerivativeRiemann.Dedekind.window_above_threshold
#print axioms FormalDerivativeRiemann.Dedekind.primeWindow_eq_polynomial
#print axioms FormalDerivativeRiemann.Dedekind.eventually_primeWindow_eq_polynomial
#print axioms FormalDerivativeRiemann.Dedekind.tableGain_iff_polynomialGain
#print axioms FormalDerivativeRiemann.Dedekind.right_half_iff_polynomial_gains
#print axioms FormalDerivativeRiemann.Dedekind.exists_fixed_polynomial_criterion
#print axioms FormalDerivativeRiemann.Dedekind.value_dvd_iff_root
#print axioms FormalDerivativeRiemann.Dedekind.valueHits_period
#print axioms FormalDerivativeRiemann.Dedekind.valueHits_add_period
#print axioms FormalDerivativeRiemann.Dedekind.valueHits_split
#print axioms FormalDerivativeRiemann.Dedekind.valueHits_mono
#print axioms FormalDerivativeRiemann.Dedekind.valueHits_bounds
#print axioms FormalDerivativeRiemann.Dedekind.sampleRoots_le
#print axioms FormalDerivativeRiemann.Dedekind.sampleRoots_lower
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_swap
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_le
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_lower
#print axioms FormalDerivativeRiemann.Dedekind.sampling_loss_budget
#print axioms FormalDerivativeRiemann.Dedekind.valueGain_of_polynomialGain
#print axioms FormalDerivativeRiemann.Dedekind.polynomialGain_of_valueGain
#print axioms FormalDerivativeRiemann.Dedekind.polynomial_iff_value_gains
#print axioms FormalDerivativeRiemann.Dedekind.exists_integer_value_criterion
#print axioms FormalDerivativeRiemann.Dedekind.exists_polynomial_large_block_obstruction
#print axioms FormalDerivativeRiemann.Dedekind.valuationHit_congr
#print axioms FormalDerivativeRiemann.Dedekind.blockPeriod_log_growth
#print axioms FormalDerivativeRiemann.Dedekind.outsideHit_grows
#print axioms FormalDerivativeRiemann.Dedekind.blockHit_period
#print axioms FormalDerivativeRiemann.Dedekind.exists_large_matching_block
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_shortfall_persists
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_eq_blockHit
#print axioms FormalDerivativeRiemann.Dedekind.valuationHit_eq
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_exact
#print axioms FormalDerivativeRiemann.Dedekind.value_log_with_zero
#print axioms FormalDerivativeRiemann.Dedekind.blockPeriod_pos
#print axioms FormalDerivativeRiemann.Dedekind.hitPeriod_dvd
#print axioms FormalDerivativeRiemann.Dedekind.blockPeriod_sub
#print axioms FormalDerivativeRiemann.Dedekind.blockPeriod_firstHit
#print axioms FormalDerivativeRiemann.Dedekind.blockPeriod_ratio
#print axioms FormalDerivativeRiemann.Dedekind.blockPeriod_factorization
#print axioms FormalDerivativeRiemann.Dedekind.firstHit_zero
#print axioms FormalDerivativeRiemann.Dedekind.firstHit_nonzero
#print axioms FormalDerivativeRiemann.Dedekind.value_factor_split
#print axioms FormalDerivativeRiemann.Dedekind.value_log_split
#print axioms FormalDerivativeRiemann.Dedekind.valueGain_of_valuationGain
#print axioms FormalDerivativeRiemann.Dedekind.value_iff_valuation_gains
#print axioms FormalDerivativeRiemann.Dedekind.exists_integer_valuation_criterion
#print axioms FormalDerivativeRiemann.Dedekind.sampleWeight_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.valueWindow_le_valuationWindow
#print axioms FormalDerivativeRiemann.Dedekind.valueBase_pow_le
#print axioms FormalDerivativeRiemann.Dedekind.valuationWindow_error
#print axioms FormalDerivativeRiemann.Dedekind.valueBase_dominates
#print axioms FormalDerivativeRiemann.Dedekind.extra_loss_budget
#print axioms FormalDerivativeRiemann.Dedekind.extraHit_as_sum
#print axioms FormalDerivativeRiemann.Dedekind.extraCount_le
#print axioms FormalDerivativeRiemann.Dedekind.weighted_extra_le
#print axioms FormalDerivativeRiemann.Dedekind.window_power_bounds
#print axioms FormalDerivativeRiemann.Dedekind.sampleLength_bounds
#print axioms FormalDerivativeRiemann.Dedekind.exists_sample_valuation_cap
#print axioms FormalDerivativeRiemann.Dedekind.exists_value_bezout
#print axioms FormalDerivativeRiemann.Dedekind.eventually_simpleValuePrime
#print axioms FormalDerivativeRiemann.Dedekind.square_root_congr
#print axioms FormalDerivativeRiemann.Dedekind.residueRootCount_square_le
#print axioms FormalDerivativeRiemann.Dedekind.square_hits_le
#print axioms FormalDerivativeRiemann.Dedekind.eval_natAbs_power
#print axioms FormalDerivativeRiemann.Dedekind.sampleFactor_pos
#print axioms FormalDerivativeRiemann.Dedekind.sampleProduct_pos
#print axioms FormalDerivativeRiemann.Dedekind.hitPeriod_order
#print axioms FormalDerivativeRiemann.Dedekind.valuationHit_sampleFactor
#print axioms FormalDerivativeRiemann.Dedekind.sampleProduct_readout
#print axioms FormalDerivativeRiemann.Dedekind.valuationWindow_eq_product
#print axioms FormalDerivativeRiemann.Dedekind.valueProduct_linear
#print axioms FormalDerivativeRiemann.Dedekind.valuationWindow_linear
#print axioms FormalDerivativeRiemann.Dedekind.valuationGain_iff_factorialGain
#print axioms FormalDerivativeRiemann.Dedekind.exists_factorial_criterion
#print axioms FormalDerivativeRiemann.Dedekind.factorialGain_zero_obstruction
#print axioms FormalDerivativeRiemann.Dedekind.compensation_three_quarters
#print axioms FormalDerivativeRiemann.Dedekind.movingGain_spec
#print axioms FormalDerivativeRiemann.Dedekind.movingGain_pos
#print axioms FormalDerivativeRiemann.Dedekind.movingGain_dominates
#print axioms FormalDerivativeRiemann.Dedekind.movingGain_scaled_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.factorial_net_moving_height
#print axioms FormalDerivativeRiemann.Dedekind.exists_moving_compensation
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_one
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_derivation
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_divisor_sum
#print axioms FormalDerivativeRiemann.Dedekind.normCount_real
#print axioms FormalDerivativeRiemann.Dedekind.normCount_log_eq
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_le_normCount
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_summable
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_mul_zeta
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_eq_reciprocal
#print axioms FormalDerivativeRiemann.Dedekind.inverseStep_small
#print axioms FormalDerivativeRiemann.Dedekind.inverseStep_integrable
#print axioms FormalDerivativeRiemann.Dedekind.inverseStep_mellin
#print axioms FormalDerivativeRiemann.Dedekind.inverseStep_analytic
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_regular_product
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_zero_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_three_quarters
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.shiftedInverse_nat_mean
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_mean
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_mean_three_quarters
#print axioms FormalDerivativeRiemann.Dedekind.inversePrefix_apply
#print axioms FormalDerivativeRiemann.Dedekind.inverseTail_square_vanish
#print axioms FormalDerivativeRiemann.Dedekind.inversePrefix_reconstruct
#print axioms FormalDerivativeRiemann.Dedekind.inversePrefix_sum
#print axioms FormalDerivativeRiemann.Dedekind.inversePrefix_convolution_sum
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_sqrt
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_short
#print axioms FormalDerivativeRiemann.Dedekind.inverseBilinear_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.inverseBilinear_three_quarters
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_linear
#print axioms FormalDerivativeRiemann.Dedekind.inverseStep_converges
#print axioms FormalDerivativeRiemann.Dedekind.inverseStep_mellin_value
#print axioms FormalDerivativeRiemann.Dedekind.floor_sqrt_cutoff
#print axioms FormalDerivativeRiemann.Dedekind.bilinearStep_eq
#print axioms FormalDerivativeRiemann.Dedekind.bilinearStep_transform
#print axioms FormalDerivativeRiemann.Dedekind.bilinear_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.scaleWindow_mellin
#print axioms FormalDerivativeRiemann.Dedekind.windowFactor_regular
#print axioms FormalDerivativeRiemann.Dedekind.bilinearStep_converges
#print axioms FormalDerivativeRiemann.Dedekind.bilinearWindow_transform
#print axioms FormalDerivativeRiemann.Dedekind.bilinearWindow_local
#print axioms FormalDerivativeRiemann.Dedekind.bilinearWindow_small
#print axioms FormalDerivativeRiemann.Dedekind.bilinearWindow_analytic
#print axioms FormalDerivativeRiemann.Dedekind.bilinearInterval_scale
#print axioms FormalDerivativeRiemann.Dedekind.bilinearInterval_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.bilinearInterval_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.bilinear_split
#print axioms FormalDerivativeRiemann.Dedekind.bilinearDiagonal_lower
#print axioms FormalDerivativeRiemann.Dedekind.bilinear_signed_small
#print axioms FormalDerivativeRiemann.Dedekind.bilinear_opposite_linear
#print axioms FormalDerivativeRiemann.Dedekind.bilinear_separate_interval
#print axioms FormalDerivativeRiemann.Dedekind.split_prime_fiber
#print axioms FormalDerivativeRiemann.Dedekind.mangoldt_mixed_zero
#print axioms FormalDerivativeRiemann.Dedekind.normCount_fresh_prime
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_fresh_prime
#print axioms FormalDerivativeRiemann.Dedekind.fresh_prime_transfer
#print axioms FormalDerivativeRiemann.Dedekind.inner_prefix_exact
#print axioms FormalDerivativeRiemann.Dedekind.inner_prime_cancellation
#print axioms FormalDerivativeRiemann.Dedekind.outer_prime_survivor
#print axioms FormalDerivativeRiemann.Dedekind.largePrime_short
#print axioms FormalDerivativeRiemann.Dedekind.largePrime_injective
#print axioms FormalDerivativeRiemann.Dedekind.largePrime_signed
#print axioms FormalDerivativeRiemann.Dedekind.largePrime_mass
#print axioms FormalDerivativeRiemann.Dedekind.prime_count_log
#print axioms FormalDerivativeRiemann.Dedekind.largePrime_cost
#print axioms FormalDerivativeRiemann.Dedekind.inversePartial_allowance
#print axioms FormalDerivativeRiemann.Dedekind.largePrime_uniform
#print axioms FormalDerivativeRiemann.Dedekind.terminalPrime_mem
#print axioms FormalDerivativeRiemann.Dedekind.terminalPrime_cofactor
#print axioms FormalDerivativeRiemann.Dedekind.terminalMass_signed
#print axioms FormalDerivativeRiemann.Dedekind.terminalMass_log
#print axioms FormalDerivativeRiemann.Dedekind.terminalMass_lower
#print axioms FormalDerivativeRiemann.Dedekind.terminalMass_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.terminal_decomposition
#print axioms FormalDerivativeRiemann.Dedekind.terminal_row_lower
#print axioms FormalDerivativeRiemann.Dedekind.terminal_interval_lower
#print axioms FormalDerivativeRiemann.Dedekind.abel_no_positive_tail
#print axioms FormalDerivativeRiemann.Dedekind.inverseHarmonic_abel
#print axioms FormalDerivativeRiemann.Dedekind.inverseHarmonic_boundary
#print axioms FormalDerivativeRiemann.Dedekind.inverseHarmonic_jump
#print axioms FormalDerivativeRiemann.Dedekind.inverseHarmonic_return
#print axioms FormalDerivativeRiemann.Dedekind.blockCoefficient_return
#print axioms FormalDerivativeRiemann.Dedekind.cofactorPrimes_mem
#print axioms FormalDerivativeRiemann.Dedekind.cofactorPrimes_large
#print axioms FormalDerivativeRiemann.Dedekind.splitTheta_scale
#print axioms FormalDerivativeRiemann.Dedekind.cofactorPrimes_log
#print axioms FormalDerivativeRiemann.Dedekind.cofactorMass_error
#print axioms FormalDerivativeRiemann.Dedekind.cofactorMass_mean
#print axioms FormalDerivativeRiemann.Dedekind.blockCoefficient_eq
#print axioms FormalDerivativeRiemann.Dedekind.cofactorBalance_mean
#print axioms FormalDerivativeRiemann.Dedekind.cofactorBalance_small
#print axioms FormalDerivativeRiemann.Dedekind.cofactorBalance_rows
#print axioms FormalDerivativeRiemann.Dedekind.cofactorBalance_original
#print axioms FormalDerivativeRiemann.Dedekind.cofactorNorms_return
#print axioms FormalDerivativeRiemann.Dedekind.edge_complex_step
#print axioms FormalDerivativeRiemann.Dedekind.edge_real_step
#print axioms FormalDerivativeRiemann.Dedekind.edge_adjacent
#print axioms FormalDerivativeRiemann.Dedekind.edgeCut_zero
#print axioms FormalDerivativeRiemann.Dedekind.edgeCut_succ
#print axioms FormalDerivativeRiemann.Dedekind.edgeCut_entire
#print axioms FormalDerivativeRiemann.Dedekind.edgeCut_increment
#print axioms FormalDerivativeRiemann.Dedekind.edgeCut_variation
#print axioms FormalDerivativeRiemann.Dedekind.edgeValue_analytic
#print axioms FormalDerivativeRiemann.Dedekind.edgeValue_series
#print axioms FormalDerivativeRiemann.Dedekind.edgeCut_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.edge_right
#print axioms FormalDerivativeRiemann.Dedekind.edge_damping
#print axioms FormalDerivativeRiemann.Dedekind.edge_left
#print axioms FormalDerivativeRiemann.Dedekind.edge_uniform
#print axioms FormalDerivativeRiemann.Dedekind.edge_circle_factor
#print axioms FormalDerivativeRiemann.Dedekind.edge_disk
#print axioms FormalDerivativeRiemann.Dedekind.blockCoefficient_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.primeTolerance_pos
#print axioms FormalDerivativeRiemann.Dedekind.primeAccuracy_eventually
#print axioms FormalDerivativeRiemann.Dedekind.primeEnvelope_le
#print axioms FormalDerivativeRiemann.Dedekind.primeEnvelope_spec
#print axioms FormalDerivativeRiemann.Dedekind.primeEnvelope_mono
#print axioms FormalDerivativeRiemann.Dedekind.primeEnvelope_unbounded
#print axioms FormalDerivativeRiemann.Dedekind.cofactorBalance_uniform
#print axioms FormalDerivativeRiemann.Dedekind.cofactorBalance_moving
#print axioms FormalDerivativeRiemann.Dedekind.cofactorNorms_moving
#print axioms FormalDerivativeRiemann.Dedekind.inverseHarmonic_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.band_log_step
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_step
#print axioms FormalDerivativeRiemann.Dedekind.splitTheta_step
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_rounding
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_accumulate
#print axioms FormalDerivativeRiemann.Dedekind.bandLoss_pos
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_recover
#print axioms FormalDerivativeRiemann.Dedekind.splitResidual_record
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_oscillation
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_formula
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_drift
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_direction
#print axioms FormalDerivativeRiemann.Dedekind.bandRadius_le
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_shift
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_persistent
#print axioms FormalDerivativeRiemann.Dedekind.rational_linear_one
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_formula
#print axioms FormalDerivativeRiemann.Dedekind.ordinary_deficit_rectangle
#print axioms FormalDerivativeRiemann.Dedekind.ordinary_deficit_bound
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_transfer
#print axioms FormalDerivativeRiemann.Dedekind.bandSurplus_trichotomy
#print axioms FormalDerivativeRiemann.Dedekind.parity_dilation_range
#print axioms FormalDerivativeRiemann.Dedekind.parity_balanced
#print axioms FormalDerivativeRiemann.Dedekind.parity_value
#print axioms FormalDerivativeRiemann.Dedekind.parity_floor_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.parity_floor_one
#print axioms FormalDerivativeRiemann.Dedekind.parity_mellin_pos
#print axioms FormalDerivativeRiemann.Dedekind.rational_zeta_real_nonzero
#print axioms FormalDerivativeRiemann.Dedekind.rational_span_norm
#print axioms FormalDerivativeRiemann.Dedekind.rational_norm_unique
#print axioms FormalDerivativeRiemann.Dedekind.rational_norm_count
#print axioms FormalDerivativeRiemann.Dedekind.rational_series
#print axioms FormalDerivativeRiemann.Dedekind.rational_continuation_strip
#print axioms FormalDerivativeRiemann.Dedekind.rational_regular_nonzero
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_backward
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_recover_upper
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_terminal_bound
#print axioms FormalDerivativeRiemann.Dedekind.splitResidual_dyadic_upper
#print axioms FormalDerivativeRiemann.Dedekind.splitResidual_global_upper
#print axioms FormalDerivativeRiemann.Dedekind.bandSurplus_of_unbounded_count
#print axioms FormalDerivativeRiemann.Dedekind.primeError_upper_tail
#print axioms FormalDerivativeRiemann.Dedekind.primeError_upper_all
#print axioms FormalDerivativeRiemann.Dedekind.primeError_ofReal
#print axioms FormalDerivativeRiemann.Dedekind.primeBandKernel_exact
#print axioms FormalDerivativeRiemann.Dedekind.primeBandKernel_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.primeBandKernel_local
#print axioms FormalDerivativeRiemann.Dedekind.primeError_linear
#print axioms FormalDerivativeRiemann.Dedekind.primeStep_tail_integrable
#print axioms FormalDerivativeRiemann.Dedekind.primeStep_tail_series
#print axioms FormalDerivativeRiemann.Dedekind.bandIntegrand_split
#print axioms FormalDerivativeRiemann.Dedekind.bandIntegrand_integrable
#print axioms FormalDerivativeRiemann.Dedekind.bandMellin_formula
#print axioms FormalDerivativeRiemann.Dedekind.rationalPoleProduct_analytic
#print axioms FormalDerivativeRiemann.Dedekind.rationalFinitePart_analytic
#print axioms FormalDerivativeRiemann.Dedekind.rationalFinitePart_eq
#print axioms FormalDerivativeRiemann.Dedekind.bandContinuation_eq_integral
#print axioms FormalDerivativeRiemann.Dedekind.bandContinuation_analytic
#print axioms FormalDerivativeRiemann.Dedekind.rational_bandContinuation_axis
#print axioms FormalDerivativeElementary.exp_integrable_of_moment_sum
#print axioms FormalDerivativeElementary.exp_integrable_of_disk
#print axioms FormalDerivativeElementary.exp_germ_along_axis
#print axioms FormalDerivativeElementary.exp_interior_of_axis
#print axioms FormalDerivativeRiemann.Dedekind.bandDensity_measurable
#print axioms FormalDerivativeRiemann.Dedekind.bandDensity_finite
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_log_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.bandDensity_integrand
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_mgf
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_integrable_iff
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_initial
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_interior
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_halfPlane
#print axioms FormalDerivativeRiemann.Dedekind.bandIntegrand_halfPlane
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_analytic
#print axioms FormalDerivativeRiemann.Dedekind.bandSurplus_of_zero
#print axioms FormalDerivativeRiemann.Dedekind.rational_bandSurplus_of_zero
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_shift
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_terminal_bound
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_backward
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_rounding_loss
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_recover_upper
#print axioms FormalDerivativeRiemann.Dedekind.band_dyadic_global_upper
#print axioms FormalDerivativeRiemann.Dedekind.complementResidual_dyadic_upper
#print axioms FormalDerivativeRiemann.Dedekind.complementResidual_global_upper
#print axioms FormalDerivativeRiemann.Dedekind.primeError_distance
#print axioms FormalDerivativeRiemann.Dedekind.complementStep_upper
#print axioms FormalDerivativeRiemann.Dedekind.complementKernel_bound
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_le_rational
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_no_zero
#print axioms FormalDerivativeRiemann.Dedekind.bandMeasure_analytic_of_complement
#print axioms FormalDerivativeRiemann.Dedekind.bandSurplus_dichotomy
#print axioms FormalDerivativeElementary.first_passage_window
#print axioms FormalDerivativeElementary.first_passage_chain
#print axioms FormalDerivativeRiemann.Dedekind.bandPrime_price
#print axioms FormalDerivativeRiemann.Dedekind.bandPrime_sum
#print axioms FormalDerivativeRiemann.Dedekind.primeBand_growth
#print axioms FormalDerivativeRiemann.Dedekind.complementBand_growth
#print axioms FormalDerivativeRiemann.Dedekind.bandGrowth_power
#print axioms FormalDerivativeRiemann.Dedekind.bandSurplus.rise
#print axioms FormalDerivativeRiemann.Dedekind.bandRise.chain
#print axioms FormalDerivativeRiemann.Dedekind.bandRise.mono
#print axioms FormalDerivativeRiemann.Dedekind.bandRisesBelow.chain
#print axioms FormalDerivativeRiemann.Dedekind.band_fixed_side
#print axioms FormalDerivativeRiemann.Dedekind.band_chain_of_zero
#print axioms FormalDerivativeElementary.fixedPointShare_nonneg
#print axioms FormalDerivativeElementary.fixedPointShare_sum
#print axioms FormalDerivativeElementary.fixedPointShare_mass
#print axioms FormalDerivativeElementary.fixedPointShare_mean
#print axioms FormalDerivativeElementary.galoisRootShare_nonneg
#print axioms FormalDerivativeElementary.galoisRootShare_moments
#print axioms FormalDerivativeRiemann.Dedekind.bandRise_add
#print axioms FormalDerivativeRiemann.Dedekind.bandRisesBelow.add_choice
#print axioms FormalDerivativeRiemann.Dedekind.bandRisesBelow.sum_choice
#print axioms FormalDerivativeRiemann.Dedekind.bandRisesBelow.unscale
#print axioms FormalDerivativeRiemann.Dedekind.exists_root_model
#print axioms FormalDerivativeRiemann.Dedekind.field_root_moments
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_weighted
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_growth
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_total
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_field
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_complement
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_choice
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_chain_of_zero
#print axioms FormalDerivativeRiemann.Dedekind.polynomialRootBand_diff
#print axioms FormalDerivativeRiemann.Dedekind.bandChain.of_tail
#print axioms FormalDerivativeRiemann.Dedekind.rootBand_prime_above
#print axioms FormalDerivativeRiemann.Dedekind.polynomialRootBand_of_zero
#print axioms FormalDerivativeElementary.primeField_fixed_iff
#print axioms FormalDerivativeElementary.primeField_fixed_roots
#print axioms FormalDerivativeElementary.eval_zero_iff_in_root_list
#print axioms FormalDerivativeElementary.primeField_fixed_of_degree
#print axioms FormalDerivativeElementary.integral_reduction_injective
#print axioms FormalDerivativeElementary.conjugate_aeval
#print axioms FormalDerivativeElementary.integralConjugate_val
#print axioms FormalDerivativeElementary.integralConjugate_injective
#print axioms FormalDerivativeElementary.integralConjugate_action
#print axioms FormalDerivativeElementary.integralConjugate_eval
#print axioms FormalDerivativeElementary.conjugate_fixed_count
#print axioms FormalDerivativeElementary.arithmetic_place_exists
#print axioms FormalDerivativeElementary.rootFrobenius_exists
#print axioms FormalDerivativeElementary.rootFrobenius_count
#print axioms FormalDerivativeElementary.fixedPointShare_pos
#print axioms FormalDerivativeElementary.galoisRootShare_pos
#print axioms FormalDerivativeElementary.IsRootFrobenius.place
#print axioms FormalDerivativeElementary.rootFrobenius_unique
#print axioms FormalDerivativeElementary.rootFrobenius_isConj
#print axioms FormalDerivativeRiemann.Dedekind.integer_minpoly_map
#print axioms FormalDerivativeRiemann.Dedekind.rootFrobeniusBand_of_zero
#print axioms FormalDerivativeElementary.fixedCount_conjugate
#print axioms FormalDerivativeElementary.classFixedCount_mk
#print axioms FormalDerivativeElementary.conjugacyMass_pos
#print axioms FormalDerivativeElementary.conjugacyMass_sum
#print axioms FormalDerivativeElementary.galoisRootShare_classes
#print axioms FormalDerivativeElementary.IsRootFrobenius.of_isConj
#print axioms FormalDerivativeRiemann.Dedekind.frobClass_at_prime
#print axioms FormalDerivativeRiemann.Dedekind.frobBand_growth
#print axioms FormalDerivativeRiemann.Dedekind.frobClass_partition
#print axioms FormalDerivativeRiemann.Dedekind.frobBand_reconstruct
#print axioms FormalDerivativeRiemann.Dedekind.frobBand_choice
#print axioms FormalDerivativeRiemann.Dedekind.frobBand_prime_above
#print axioms FormalDerivativeRiemann.Dedekind.frobBand_chain_of_zero
#print axioms FormalDerivativeRiemann.Dedekind.inFrobClass_mk_iff
#print axioms FormalDerivativeRiemann.Dedekind.elementBand_eq
#print axioms FormalDerivativeRiemann.Dedekind.elementBand_of_zero
#print axioms FormalDerivativeElementary.root_unramified
#print axioms FormalDerivativeElementary.conjugacyMass_card_mul
#print axioms FormalDerivativeElementary.conjugacyFiber_normalize
#print axioms FormalDerivativeElementary.rationalPlaceMass_conj
#print axioms FormalDerivativeElementary.rootFrobenius_unique_at_place
#print axioms FormalDerivativeElementary.rootPlaceMass_sum
#print axioms FormalDerivativeElementary.IsRootFrobenius.of_place
#print axioms FormalDerivativeElementary.rootPlaceMass_zero
#print axioms FormalDerivativeElementary.rootPlaceMass_indicator
#print axioms FormalDerivativeElementary.rationalPlaceMass_mem
#print axioms FormalDerivativeRiemann.Dedekind.frobFactor_pos
#print axioms FormalDerivativeRiemann.Dedekind.placeBand_diff
#print axioms FormalDerivativeRiemann.Dedekind.placeBand_growth
#print axioms FormalDerivativeRiemann.Dedekind.placeBand_rises
#print axioms FormalDerivativeRiemann.Dedekind.placeBand_of_zero
#print axioms FormalDerivativeElementary.floor_stretch_mem
#print axioms FormalDerivativeElementary.log_ratio_floor_loss
#print axioms FormalDerivativeElementary.reciprocal_le_half_power
#print axioms FormalDerivativeElementary.stretch_log_loss
#print axioms FormalDerivativeRiemann.Dedekind.mem_stretchedPrimes
#print axioms FormalDerivativeRiemann.Dedekind.stretchedMass_diff
#print axioms FormalDerivativeRiemann.Dedekind.stretchedMass_lower
#print axioms FormalDerivativeRiemann.Dedekind.stretchChain_of_bandChain
#print axioms FormalDerivativeRiemann.Dedekind.stretchChain_of_zero
#print axioms FormalDerivativeRiemann.Dedekind.stretchedPrimes_disjoint
#print axioms FormalDerivativeRiemann.Dedekind.stretchCore_mem
#print axioms FormalDerivativeRiemann.Dedekind.stretchCore_iff
#print axioms FormalDerivativeRiemann.Dedekind.coreMass_lower
#print axioms FormalDerivativeRiemann.Dedekind.disjointCores_of_bandChain
#print axioms FormalDerivativeRiemann.Dedekind.disjointCores_of_zero
#print axioms FormalDerivativeElementary.dilation_packing
#print axioms FormalDerivativeRiemann.Dedekind.stretch_fixed_prime_packing
#print axioms FormalDerivativeRiemann.Dedekind.stretch_log_budget
#print axioms FormalDerivativeElementary.interval_increment_sum
#print axioms FormalDerivativeElementary.normalMass
#print axioms FormalDerivativeElementary.normalMass_sub
#print axioms FormalDerivativeElementary.normalMass_mono
#print axioms FormalDerivativeElementary.normalMass_nonneg
#print axioms FormalDerivativeElementary.normalMass_le_one
#print axioms FormalDerivativeElementary.normalDensity_le_one
#print axioms FormalDerivativeElementary.normalMass_increment
#print axioms FormalDerivativeElementary.normalWindow
#print axioms FormalDerivativeElementary.normalWindow_nonneg
#print axioms FormalDerivativeElementary.normalWindow_period
#print axioms FormalDerivativeElementary.normalWindow_move
#print axioms FormalDerivativeElementary.normalWindow_tail
#print axioms FormalDerivativeElementary.normalWindow_tilt
#print axioms FormalDerivativeRiemann.Dedekind.placeLogWeight
#print axioms FormalDerivativeRiemann.Dedekind.placeLogWeight_mem
#print axioms FormalDerivativeRiemann.Dedekind.movingPlaceTerm
#print axioms FormalDerivativeRiemann.Dedekind.movingPlaceTerm_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.movingPlaceTerm_tail
#print axioms FormalDerivativeRiemann.Dedekind.movingPlaceTerm_summable
#print axioms FormalDerivativeRiemann.Dedekind.cutPlaceTerm
#print axioms FormalDerivativeRiemann.Dedekind.cutPlaceTerm_bounds
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_cut_error
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_uniform_cut
#print axioms FormalDerivativeRiemann.Dedekind.logBandPrimes
#print axioms FormalDerivativeRiemann.Dedekind.mem_logBandPrimes
#print axioms FormalDerivativeRiemann.Dedekind.cutPlaceTerm_finite
#print axioms FormalDerivativeElementary.normalDensity_transform
#print axioms FormalDerivativeElementary.normalDensity_integrable_exp
#print axioms FormalDerivativeElementary.normalWindow_joint
#print axioms FormalDerivativeElementary.normalWindow_as_integral
#print axioms FormalDerivativeElementary.normalWindow_integrable_exp
#print axioms FormalDerivativeElementary.logIntervalFactor
#print axioms FormalDerivativeElementary.logIntervalFactor_zero
#print axioms FormalDerivativeElementary.logIntervalFactor_eq
#print axioms FormalDerivativeElementary.normalDensity_translate
#print axioms FormalDerivativeElementary.normalWindow_transform
#print axioms FormalDerivativeElementary.logIntervalFactor_conj
#print axioms FormalDerivativeElementary.logIntervalFactor_ne_zero
#print axioms FormalDerivativeElementary.logIntervalFactor_real_pos
#print axioms FormalDerivativeElementary.normalWindow_reflect_eq
#print axioms FormalDerivativeElementary.normalWindow_reflect_integrable
#print axioms FormalDerivativeElementary.normalWindow_reflect_transform
#print axioms FormalDerivativeElementary.normalWindow_reflect_norm
#print axioms FormalDerivativeRiemann.Dedekind.placeLogWeight_le
#print axioms FormalDerivativeRiemann.Dedekind.placeLogWeight_summable
#print axioms FormalDerivativeRiemann.Dedekind.placeLaplace
#print axioms FormalDerivativeRiemann.Dedekind.placeLaplace_summable
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_norm_sum
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_transform
#print axioms FormalDerivativeElementary.verticalPoint
#print axioms FormalDerivativeElementary.fourier_vertical_eq
#print axioms FormalDerivativeElementary.vertical_inversion
#print axioms FormalDerivativeElementary.verticalPoint_re
#print axioms FormalDerivativeElementary.verticalPoint_im
#print axioms FormalDerivativeElementary.verticalPoint_exp_norm
#print axioms FormalDerivativeElementary.verticalPoint_gaussian_norm
#print axioms FormalDerivativeElementary.logIntervalFactor_bound
#print axioms FormalDerivativeElementary.windowVertical
#print axioms FormalDerivativeElementary.windowVertical_bound
#print axioms FormalDerivativeElementary.windowVertical_continuous
#print axioms FormalDerivativeElementary.windowVertical_integrable
#print axioms FormalDerivativeElementary.normalWindow_continuous
#print axioms FormalDerivativeElementary.normalWindow_inversion
#print axioms FormalDerivativeElementary.gaussianTailMass
#print axioms FormalDerivativeElementary.gaussianTailMass_nonneg
#print axioms FormalDerivativeElementary.gaussian_vertical_cut
#print axioms FormalDerivativeRiemann.Dedekind.placeVerticalTerm
#print axioms FormalDerivativeRiemann.Dedekind.placeVerticalTerm_norm
#print axioms FormalDerivativeRiemann.Dedekind.placeVerticalTerm_integrable
#print axioms FormalDerivativeRiemann.Dedekind.placeVerticalTerm_summable
#print axioms FormalDerivativeRiemann.Dedekind.placeVertical
#print axioms FormalDerivativeRiemann.Dedekind.placeVertical_eq_tsum
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_inversion
#print axioms FormalDerivativeRiemann.Dedekind.placeAbsMass
#print axioms FormalDerivativeRiemann.Dedekind.placeAbsMass_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.placeLaplace_term_norm
#print axioms FormalDerivativeRiemann.Dedekind.placeLaplace_line_bound
#print axioms FormalDerivativeRiemann.Dedekind.placeLaplace_line_continuous
#print axioms FormalDerivativeRiemann.Dedekind.placeVertical_bound
#print axioms FormalDerivativeRiemann.Dedekind.placeFiniteLine
#print axioms FormalDerivativeRiemann.Dedekind.placeTailConstant
#print axioms FormalDerivativeRiemann.Dedekind.placeTailConstant_nonneg
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_height_error
#print axioms FormalDerivativeRiemann.Dedekind.place_height_threshold
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_fixed_height
#print axioms FormalDerivativeRiemann.Dedekind.movingPlace_finite_comparison
#print axioms FormalDerivativeRiemann.Dedekind.linearCorrection
#print axioms FormalDerivativeRiemann.Dedekind.linearCorrection_summable
#print axioms FormalDerivativeRiemann.Dedekind.linearCorrection_analytic
#print axioms FormalDerivativeRiemann.Dedekind.linearLogWeight
#print axioms FormalDerivativeRiemann.Dedekind.linearContinuation
#print axioms FormalDerivativeRiemann.Dedekind.linearLogWeight_term
#print axioms FormalDerivativeRiemann.Dedekind.linearLogWeight_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.linearContinuation_meromorphic
#print axioms FormalDerivativeElementary.corrected_logDeriv_principal
#print axioms FormalDerivativeElementary.principal_part_limit
#print axioms FormalDerivativeRiemann.Dedekind.continuedZeta_positive_order
#print axioms FormalDerivativeRiemann.Dedekind.linearContinuation_zero_principal
#print axioms FormalDerivativeRiemann.Dedekind.linearContinuation_one_principal
#print axioms FormalDerivativeRiemann.Dedekind.permutationMultiplicity
#print axioms FormalDerivativeRiemann.Dedekind.permutationWeight
#print axioms FormalDerivativeRiemann.Dedekind.permutationWeight_eq
#print axioms FormalDerivativeRiemann.Dedekind.permutationLaplace
#print axioms FormalDerivativeRiemann.Dedekind.permutationLaplace_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.permutationException
#print axioms FormalDerivativeRiemann.Dedekind.permutationException_analytic
#print axioms FormalDerivativeRiemann.Dedekind.permutationException_hasSum
#print axioms FormalDerivativeRiemann.Dedekind.permutationContinuation
#print axioms FormalDerivativeRiemann.Dedekind.permutationLaplace_eq
#print axioms FormalDerivativeRiemann.Dedekind.permutationContinuation_meromorphic
#print axioms FormalDerivativeRiemann.Dedekind.permutationShift
#print axioms FormalDerivativeRiemann.Dedekind.permutationShift_meromorphic
#print axioms FormalDerivativeRiemann.Dedekind.permutationShift_residue
#print axioms FormalDerivativeRiemann.Dedekind.permutationShift_main
#print axioms FormalDerivativeRiemann.Dedekind.permutationShift_zero
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_line
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_limit
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_main
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_zero
#print axioms FormalDerivativeElementary.logIntervalFactor_analytic
#print axioms FormalDerivativeElementary.shiftedGaussian_norm
#print axioms FormalDerivativeElementary.shiftedGaussian_left
#print axioms FormalDerivativeElementary.shiftedGaussian_height
#print axioms FormalDerivativeElementary.shiftedGaussian_horizontal
#print axioms FormalDerivativeRiemann.Dedekind.permutationShift_analytic
#print axioms FormalDerivativeRiemann.Dedekind.permutationMultiplier_analytic
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_meromorphic
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_analytic
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_singular
#print axioms FormalDerivativeRiemann.Dedekind.shiftedZetaPoles
#print axioms FormalDerivativeRiemann.Dedekind.shiftedZetaPoles_countable
#print axioms FormalDerivativeRiemann.Dedekind.shiftedZetaPoles_finite
#print axioms FormalDerivativeRiemann.Dedekind.shiftedZetaPoles_avoid
#print axioms FormalDerivativeRiemann.Dedekind.shiftedZetaPoles_rectangle
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_rectangle
#print axioms FormalDerivativeRiemann.Dedekind.permutationLine
#print axioms FormalDerivativeRiemann.Dedekind.permutationLine_eq
#print axioms FormalDerivativeRiemann.Dedekind.permutationWindow
#print axioms FormalDerivativeRiemann.Dedekind.permutationWindow_eq
#print axioms FormalDerivativeRiemann.Dedekind.permutationMass
#print axioms FormalDerivativeRiemann.Dedekind.permutation_finite_comparison
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_norm
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_edges
#print axioms FormalDerivativeRiemann.Dedekind.permutation_fixed_box
#print axioms FormalDerivativeElementary.rectLoop
#print axioms FormalDerivativeElementary.rectLoop_zero
#print axioms FormalDerivativeElementary.log_edge_integral
#print axioms FormalDerivativeElementary.horizontal_edge_inv
#print axioms FormalDerivativeElementary.vertical_edge_deriv
#print axioms FormalDerivativeElementary.vertical_edge_inv
#print axioms FormalDerivativeElementary.left_edge_inv
#print axioms FormalDerivativeElementary.rectLoop_inv
#print axioms FormalDerivativeElementary.rectLoop_principal
#print axioms FormalDerivativeElementary.removeSimplePart
#print axioms FormalDerivativeElementary.otherSimplePart_limit
#print axioms FormalDerivativeElementary.edge_integral_sub
#print axioms FormalDerivativeElementary.rectLoop_sub
#print axioms FormalDerivativeElementary.rectLoop_residues
#print axioms FormalDerivativeElementary.rectLoop_line_error
#print axioms FormalDerivativeElementary.gaussian_target_gap
#print axioms FormalDerivativeRiemann.Dedekind.permutationResidue
#print axioms FormalDerivativeRiemann.Dedekind.permutationResidue_spec
#print axioms FormalDerivativeRiemann.Dedekind.permutationKernel_residues
#print axioms FormalDerivativeRiemann.Dedekind.permutation_left_exact
#print axioms FormalDerivativeRiemann.Dedekind.permutationLine_residue_error
#print axioms FormalDerivativeRiemann.Dedekind.permutation_explicit_formula
#print axioms FormalDerivativeRiemann.Dedekind.permutation_target_formula
#print axioms FormalDerivativeElementary.exp_separate_short
#print axioms FormalDerivativeElementary.expReadout
#print axioms FormalDerivativeElementary.expReadout_delete
#print axioms FormalDerivativeElementary.expReadout_peak_insert
#print axioms FormalDerivativeElementary.expReadout_peak
#print axioms FormalDerivativeElementary.exponential_peak_transfer
#print axioms FormalDerivativeElementary.expReadout_max_peak
#print axioms FormalDerivativeElementary.expReadout_variation
#print axioms FormalDerivativeElementary.real_near_complex_sign
#print axioms FormalDerivativeElementary.expReadout_signed_interval
#print axioms FormalDerivativeRiemann.Dedekind.permutationResidue_translate
#print axioms FormalDerivativeRiemann.Dedekind.permutationResidue_norm
#print axioms FormalDerivativeRiemann.Dedekind.permutationResidue_center
#print axioms FormalDerivativeRiemann.Dedekind.permutationResidue_peak
#print axioms FormalDerivativeRiemann.Dedekind.permutation_window_deviation
#print axioms FormalDerivativeRiemann.Dedekind.permutation_signed_interval
#print axioms FormalDerivativeElementary.exp_half_turn
#print axioms FormalDerivativeElementary.expReadout_positive_delete
#print axioms FormalDerivativeElementary.expReadout_reverse
#print axioms FormalDerivativeElementary.expReadout_positive_peak
#print axioms FormalDerivativeElementary.expReadout_positive_interval
#print axioms FormalDerivativeRiemann.Dedekind.permutation_positive_interval
#print axioms FormalDerivativeRiemann.Dedekind.rational_shifted_pole_nonreal
#print axioms FormalDerivativeRiemann.Dedekind.rational_positive_interval
#print axioms FormalDerivativeRiemann.Dedekind.rational_quiet_window
#print axioms FormalDerivativeRiemann.Dedekind.pairWindowDeviation
#print axioms FormalDerivativeRiemann.Dedekind.permutation_pair_positive
#print axioms FormalDerivativeRiemann.Dedekind.primeChannel
#print axioms FormalDerivativeRiemann.Dedekind.channelExcess
#print axioms FormalDerivativeRiemann.Dedekind.logBand_large
#print axioms FormalDerivativeRiemann.Dedekind.channelExcess_fixed
#print axioms FormalDerivativeRiemann.Dedekind.channelExcess_pair
#print axioms FormalDerivativeRiemann.Dedekind.positiveChannelRun
#print axioms FormalDerivativeRiemann.Dedekind.rational_channel_run
#print axioms FormalDerivativeRiemann.Dedekind.quiet_channel_run
#print axioms FormalDerivativeRiemann.Dedekind.positive_channel_dichotomy
#print axioms FormalDerivativeElementary.exp_truncation_double
#print axioms FormalDerivativeElementary.normalPrimitivePoly
#print axioms FormalDerivativeElementary.normalPrimitivePoly_degree
#print axioms FormalDerivativeElementary.normalPrimitivePoly_derivative
#print axioms FormalDerivativeElementary.normalWindowPoly
#print axioms FormalDerivativeElementary.normalWindowPoly_degree
#print axioms FormalDerivativeElementary.normalPrimitivePoly_error
#print axioms FormalDerivativeElementary.normalWindowPoly_error
#print axioms FormalDerivativeElementary.normalPolyOrder
#print axioms FormalDerivativeElementary.normalPolyOrder_linear
#print axioms FormalDerivativeElementary.normalWindowPoly_uniform
#print axioms FormalDerivativeElementary.thresholdMarks
#print axioms FormalDerivativeElementary.thresholdMarks_card
#print axioms FormalDerivativeElementary.thresholdMarks_persist
#print axioms FormalDerivativeRiemann.Dedekind.logBand_card_bound
#print axioms FormalDerivativeRiemann.Dedekind.placeWindowPoly
#print axioms FormalDerivativeRiemann.Dedekind.placeWindowPoly_degree
#print axioms FormalDerivativeRiemann.Dedekind.placeWindowPoly_fixed_error
#print axioms FormalDerivativeRiemann.Dedekind.placeWindowPoly_moving_error
#print axioms FormalDerivativeRiemann.Dedekind.channelMultiplicity
#print axioms FormalDerivativeRiemann.Dedekind.permutationMultiplicity_le
#print axioms FormalDerivativeRiemann.Dedekind.permutationMultiplicity_sum
#print axioms FormalDerivativeRiemann.Dedekind.channelMultiplicity_sum
#print axioms FormalDerivativeRiemann.Dedekind.channelWeight_eq
#print axioms FormalDerivativeRiemann.Dedekind.placeWindowExcess
#print axioms FormalDerivativeRiemann.Dedekind.channelExcess_reconstruct
#print axioms FormalDerivativeRiemann.Dedekind.channelExcess_witness
#print axioms FormalDerivativeRiemann.Dedekind.placeWindow_marked_selection
#print axioms FormalDerivativeElementary.spacedStarts
#print axioms FormalDerivativeElementary.spacedStarts.subset
#print axioms FormalDerivativeElementary.spacedStarts.clear
#print axioms FormalDerivativeElementary.common_interval_witness
#print axioms FormalDerivativeElementary.spaced_block_grid
#print axioms FormalDerivativeElementary.spaced_subdivide
#print axioms FormalDerivativeElementary.spaced_grid_budget
#print axioms FormalDerivativeElementary.uniform_window_margin
#print axioms FormalDerivativeRiemann.Dedekind.channel_positive_blocks
#print axioms FormalDerivativeRiemann.Dedekind.placeIntervalFamily
#print axioms FormalDerivativeRiemann.Dedekind.placeIntervalFamily_of_run
#print axioms FormalDerivativeRiemann.Dedekind.recurringPlaceIntervals
#print axioms FormalDerivativeRiemann.Dedekind.recurringPlaceIntervals_of_run
#print axioms FormalDerivativeRiemann.Dedekind.fieldRecurringIntervals
#print axioms FormalDerivativeRiemann.Dedekind.fieldRecurringIntervals_of_run
#print axioms FormalDerivativeRiemann.Dedekind.recurring_intervals_of_right_zero
#print axioms FormalDerivativeElementary.eventually_power_margin
#print axioms FormalDerivativeElementary.log_padded_power
#print axioms FormalDerivativeElementary.exp_padded_margin
#print axioms FormalDerivativeElementary.inLogBand
#print axioms FormalDerivativeElementary.reflect_log_band
#print axioms FormalDerivativeElementary.inLogBand.bounds
#print axioms FormalDerivativeRiemann.Dedekind.logPrimeScale
#print axioms FormalDerivativeRiemann.Dedekind.dilationPlaceExcess
#print axioms FormalDerivativeRiemann.Dedekind.dilationPlaceExcess_of_family
#print axioms FormalDerivativeRiemann.Dedekind.logPrimeScale_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.recurring_dilation_excess
#print axioms FormalDerivativeRiemann.Dedekind.placeLogWeight_le_log_div
#print axioms FormalDerivativeRiemann.Dedekind.smoothPrimeBand
#print axioms FormalDerivativeRiemann.Dedekind.smoothPrimeBand_of_dilation
#print axioms FormalDerivativeRiemann.Dedekind.hasSmoothPowerBands
#print axioms FormalDerivativeRiemann.Dedekind.hasSmoothPowerBands_of_recurring
#print axioms FormalDerivativeRiemann.Dedekind.smooth_power_bands_of_right_zero
#print axioms FormalDerivativeElementary.exp_neg_cell_bound
#print axioms FormalDerivativeElementary.exp_neg_cell_mean
#print axioms FormalDerivativeElementary.choose_exp_cell
#print axioms FormalDerivativeElementary.choose_exp_cells
#print axioms FormalDerivativeElementary.round_cell_scores
#print axioms FormalDerivativeElementary.round_cell_scores_of_margin
#print axioms FormalDerivativeElementary.endpointRank
#print axioms FormalDerivativeElementary.endpointRank_same
#print axioms FormalDerivativeElementary.endpoint_representatives
#print axioms FormalDerivativeElementary.closedCellScore
#print axioms FormalDerivativeElementary.round_closed_cells
#print axioms FormalDerivativeRiemann.Dedekind.liftPrimeScore
#print axioms FormalDerivativeRiemann.Dedekind.liftPrimeScore_eq
#print axioms FormalDerivativeRiemann.Dedekind.choose_prime_lifts
#print axioms FormalDerivativeElementary.avoid_finite_strips
#print axioms FormalDerivativeElementary.dispersedCuts
#print axioms FormalDerivativeElementary.choose_dispersed_cuts
#print axioms FormalDerivativeElementary.dispersedMesh
#print axioms FormalDerivativeElementary.exists_dispersed_mesh
#print axioms FormalDerivativeElementary.boundaryHits
#print axioms FormalDerivativeElementary.dispersedMesh.hit_card
#print axioms FormalDerivativeElementary.dispersedMesh.hit_weight
#print axioms FormalDerivativeElementary.nat_log_gap_lower
#print axioms FormalDerivativeElementary.nat_log_close_eq
#print axioms FormalDerivativeRiemann.Dedekind.liftPrimeScore_mem_of_spacing
#print axioms FormalDerivativeRiemann.Dedekind.logMesh_score_and_boundary
#print axioms FormalDerivativeElementary.liftPeriods
#print axioms FormalDerivativeElementary.edgePeriods
#print axioms FormalDerivativeElementary.liftPeriods_card
#print axioms FormalDerivativeElementary.edgePeriods_card
#print axioms FormalDerivativeElementary.liftPeriods_cover
#print axioms FormalDerivativeElementary.half_open_cell
#print axioms FormalDerivativeElementary.dispersedMesh.trimmed_cover
#print axioms FormalDerivativeElementary.trimmedSample
#print axioms FormalDerivativeElementary.trimmedSample_nonneg
#print axioms FormalDerivativeElementary.dispersedMesh.sample_lower
#print axioms FormalDerivativeElementary.dispersedMesh.sample_sum
#print axioms FormalDerivativeRiemann.Dedekind.trimmed_prime_reindex
#print axioms FormalDerivativeRiemann.Dedekind.trimmed_prime_comparison
#print axioms FormalDerivativeRiemann.Dedekind.smoothPrimeBand.choose_trimmed_lifts
#print axioms FormalDerivativeRiemann.Dedekind.commonPrimeSample
#print axioms FormalDerivativeRiemann.Dedekind.commonPrimeSample_card
#print axioms FormalDerivativeRiemann.Dedekind.commonPrimeSample_covers
#print axioms FormalDerivativeRiemann.Dedekind.commonPrimeSample_bounds
#print axioms FormalDerivativeRiemann.Dedekind.smoothPrimeBand.choose_sample_lifts
#print axioms FormalDerivativeElementary.power_mesh_fit
#print axioms FormalDerivativeElementary.power_score_budget
#print axioms FormalDerivativeElementary.power_test_and_weight
#print axioms FormalDerivativeElementary.liftedLogDomain
#print axioms FormalDerivativeElementary.dispersedMesh.cut_le
#print axioms FormalDerivativeElementary.dispersedMesh.cell_floor
#print axioms FormalDerivativeElementary.dispersedMesh.cell_unique
#print axioms FormalDerivativeElementary.dispersedMesh.fundamental
#print axioms FormalDerivativeRiemann.Dedekind.log_power_rounding_bounds
#print axioms FormalDerivativeRiemann.Dedekind.trimmedPowerBand
#print axioms FormalDerivativeRiemann.Dedekind.smoothPrimeBand.to_trimmed_power
#print axioms FormalDerivativeRiemann.Dedekind.hasTrimmedPowerBands
#print axioms FormalDerivativeRiemann.Dedekind.hasSmoothPowerBands.to_trimmed
#print axioms FormalDerivativeRiemann.Dedekind.trimmed_power_bands_of_right_zero
#print axioms FormalDerivativeRiemann.Dedekind.bufferedLogCells
#print axioms FormalDerivativeRiemann.Dedekind.bufferedLogCells.stable
#print axioms FormalDerivativeRiemann.Dedekind.lifted_prime_sum
#print axioms FormalDerivativeRiemann.Dedekind.lifted_multiplicative_section
#print axioms FormalDerivativeRiemann.Dedekind.lifted_log_bounds
#print axioms FormalDerivativeRiemann.Dedekind.trimmedPowerBand.realize
#print axioms FormalDerivativeRiemann.Dedekind.shiftedBoundary_analytic
#print axioms FormalDerivativeRiemann.Dedekind.shiftedBoundary_series
#print axioms FormalDerivativeRiemann.Dedekind.shiftedInverse_mean
#print axioms FormalDerivativeRiemann.Dedekind.normInverse_real
#print axioms FormalDerivativeRiemann.Dedekind.shiftedInverse_cast
#print axioms FormalDerivativeRiemann.Dedekind.shiftedInverse_bounds
#print axioms FormalDerivativeRiemann.Dedekind.shiftedInverse_range_bound
#print axioms FormalDerivativeRiemann.Dedekind.boxWidth_fifth
#print axioms FormalDerivativeRiemann.Dedekind.allowedHeight_ceiling
#print axioms FormalDerivativeRiemann.Dedekind.movingGain_ceiling
#print axioms FormalDerivativeRiemann.Dedekind.movingGain_tendsto_zero
#print axioms FormalDerivativeRiemann.Dedekind.boxWidth_pos
#print axioms FormalDerivativeRiemann.Dedekind.boxWidth_le_half
#print axioms FormalDerivativeRiemann.Dedekind.boxWidth_regular
#print axioms FormalDerivativeRiemann.Dedekind.regular_disk_of_boxWidth
#print axioms FormalDerivativeRiemann.Dedekind.jointWidth_pos
#print axioms FormalDerivativeRiemann.Dedekind.mem_allowedHeights
#print axioms FormalDerivativeRiemann.Dedekind.allowedHeights_nonempty
#print axioms FormalDerivativeRiemann.Dedekind.movingHeight_spec
#print axioms FormalDerivativeRiemann.Dedekind.movingHeight_mono
#print axioms FormalDerivativeRiemann.Dedekind.movingHeight_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.valuationWindow_of_height
#print axioms FormalDerivativeRiemann.Dedekind.factorialWindow_of_height
#print axioms FormalDerivativeRiemann.Dedekind.gainScale_ratio_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.factorial_net_inverse_center
#print axioms FormalDerivativeRiemann.Dedekind.exists_factorial_compensation
#print axioms FormalDerivativeRiemann.Dedekind.monic_linear_translate
#print axioms FormalDerivativeRiemann.Dedekind.factorialWindow_inverse_center
#print axioms FormalDerivativeRiemann.Dedekind.valuationWindow_inverse_center
#print axioms FormalDerivativeRiemann.Dedekind.gainScale_le_main
#print axioms FormalDerivativeRiemann.Dedekind.valuationWindow_sandwich
#print axioms FormalDerivativeRiemann.Dedekind.momentExcess_of_regular_disk
#print axioms FormalDerivativeRiemann.Dedekind.primeWindow_upper_of_regular_disk
#print axioms FormalDerivativeRiemann.Dedekind.sampleProduct_eq_valueProduct
#print axioms FormalDerivativeRiemann.Dedekind.factorial_missing_order
#print axioms FormalDerivativeRiemann.Dedekind.factorial_surplus_lower
#print axioms FormalDerivativeRiemann.Dedekind.eventually_factorial_balance
#print axioms FormalDerivativeRiemann.Dedekind.residueRootCount_taylor
#print axioms FormalDerivativeRiemann.Dedekind.polynomialWindow_taylor
#print axioms FormalDerivativeRiemann.Dedekind.exists_nonvanishing_translate
#print axioms FormalDerivativeRiemann.Dedekind.exists_nonvanishing_valuation_criterion
#print axioms FormalDerivativeRiemann.Dedekind.factorial_layers_point_le
#print axioms FormalDerivativeRiemann.Dedekind.sampleProduct_factorial_lower
#print axioms FormalDerivativeRiemann.Dedekind.sampleProduct_order_of_no_root
#print axioms FormalDerivativeRiemann.Dedekind.exists_simple_digit
#print axioms FormalDerivativeRiemann.Dedekind.exists_simple_lift
#print axioms FormalDerivativeRiemann.Dedekind.residueRootCount_lift_le
#print axioms FormalDerivativeRiemann.Dedekind.residueRootCount_le_power
#print axioms FormalDerivativeRiemann.Dedekind.factorial_layers_le
#print axioms FormalDerivativeRiemann.Dedekind.heatTerm_bound
#print axioms FormalDerivativeRiemann.Dedekind.heatTerm_summable
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_continuous
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_decay
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_mellin
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_mellin_analytic
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_not_isBigO
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.primeHeat_right_half_exclusion
#print axioms FormalDerivativeRiemann.Dedekind.base_dvd_powerNorm
#print axioms FormalDerivativeRiemann.Dedekind.base_eq_of_powerNorm
#print axioms FormalDerivativeRiemann.Dedekind.powerNorm_fst_injective
#print axioms FormalDerivativeRiemann.Dedekind.normMangoldt_le_log
#print axioms FormalDerivativeRiemann.Dedekind.heatCoeff_rpow_bound
#print axioms FormalDerivativeRiemann.Dedekind.deviation_square_summable
#print axioms FormalDerivativeRiemann.Dedekind.heatTerm_rpow_le
#print axioms FormalDerivativeRiemann.Dedekind.heatDiagonal_bound
#print axioms FormalDerivativeRiemann.Dedekind.heatCross_exceeds
#print axioms FormalDerivativeRiemann.Dedekind.heatPairs_eq
#print axioms FormalDerivativeRiemann.Dedekind.heatPairs_tendsto
#print axioms FormalDerivativeRiemann.Dedekind.heatPairs_exceeds
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerB_eq_placeModelPointCount
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeModelPointCount_ratFunc
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaFun_ratFunc_ne_zero
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerB_eq_eigen_of_placeZetaSer_eq_closedForm
#print axioms FormalDerivativeRiemann.GeneralFunctionField.coeff_succ_placeZetaSer
#print axioms FormalDerivativeRiemann.GeneralFunctionField.leadingCoeff_eulerNumeratorPoly
#print axioms FormalDerivativeRiemann.GeneralFunctionField.natDegree_eulerNumeratorPoly
#print axioms FormalDerivativeRiemann.GeneralFunctionField.norm_leadingCoeff_eulerNumeratorPoly
#print axioms FormalDerivativeRiemann.GeneralFunctionField.prod_norm_eq_of_leadingCoeff_eulerNumeratorPoly
#print axioms FormalDerivativeRiemann.GeneralFunctionField.leadingCoeff_eq_pow_of_coeff_symm
#print axioms FormalDerivativeRiemann.GeneralFunctionField.prod_norm_eq_of_coeff_symm
#print axioms FormalDerivativeRiemann.GeneralFunctionField.double_neg_three_functionalEquation
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerNumeratorPoly_double_neg_three
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaFun_zero_normSq
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaFun_critical_line
#print axioms FormalDerivativeRiemann.GeneralFunctionField.norm_powerSum_le_of_pointCount_bound
#print axioms FormalDerivativeRiemann.norm_eq_sqrt_of_powerSum_and_prod
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaFun_zero_normSq_of_powerSum_and_prod
#print axioms FormalDerivativeRiemann.GeneralFunctionField.placeZetaFun_critical_line_of_powerSum_and_prod
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_zero_normSq_of_geometry
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_critical_line_of_geometry
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_zero_normSq_of_zeta_closedForm
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_critical_line_of_zeta_closedForm
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_zero_normSq_of_functionalEquation
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_critical_line_of_functionalEquation
#print axioms FormalDerivativeRiemann.norm_eq_sqrt_of_subtower_and_prod
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_norm_of_subtower
#print axioms FormalDerivativeRiemann.GeneralFunctionField.eulerZeta_critical_line_of_subtower
