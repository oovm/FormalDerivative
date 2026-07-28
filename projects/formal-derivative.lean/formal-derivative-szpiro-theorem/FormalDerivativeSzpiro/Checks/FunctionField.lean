import FormalDerivative.Algebra.WronskianChain
import FormalDerivative.Algebra.FunctionField
import FormalDerivative.Algebra.FunctionFieldPlace
import FormalDerivative.Algebra.FunctionFieldInfinity
import FormalDerivative.Algebra.FunctionFieldDegree
import FormalDerivative.Algebra.FunctionFieldInfinityDegree
import FormalDerivative.Algebra.FunctionFieldComplete
import FormalDerivative.Algebra.FunctionFieldNorm
import FormalDerivative.Algebra.FunctionFieldInfinityNorm
import FormalDerivative.Algebra.FunctionFieldProductFormula
import FormalDerivative.Algebra.FunctionFieldOrder
import FormalDerivative.Algebra.FunctionFieldDivisor
import FormalDerivative.Algebra.FunctionFieldDifferentDivisor
import FormalDerivative.Algebra.FunctionFieldMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldLocalBoundConductor
import FormalDerivative.Algebra.FunctionFieldMasonConductor
import FormalDerivative.Algebra.FunctionFieldInfinityChart
import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldInfinityDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldInfinityLocalBound
import FormalDerivative.Algebra.FunctionFieldIntegralGenerator
import FormalDerivative.Algebra.FunctionFieldConductorDivisor
import FormalDerivative.Algebra.FunctionFieldConductorDerivative
import FormalDerivative.Algebra.FunctionFieldConductorDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldConductorLocalBound
import FormalDerivative.Algebra.FunctionFieldConductorMasonGeneral
import FormalDerivative.Algebra.FunctionFieldInfinityConductorDerivative
import FormalDerivative.Algebra.FunctionFieldInfinityConductorDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldInfinityConductorLocalBound
import FormalDerivative.Algebra.FunctionFieldConductorFull
import FormalDerivative.Algebra.FunctionFieldTraceDerivation
import FormalDerivative.Algebra.FunctionFieldDifferentTrace
import FormalDerivative.Algebra.FunctionFieldSharpLocalBound
import FormalDerivative.Algebra.FunctionFieldInfinityTraceDerivation
import FormalDerivative.Algebra.FunctionFieldTraceDualGeneral
import FormalDerivative.Algebra.FunctionFieldSharpMason
import FormalDerivative.Algebra.FunctionFieldInfinitySharpLocalBound
import FormalDerivative.Algebra.FunctionFieldTraceIntegralityConverse
import FormalDerivative.Algebra.FunctionFieldMasonClassical
import FormalDerivative.Algebra.FunctionFieldSharpImpliesConductorized
import FormalDerivative.Algebra.FunctionFieldKaehlerTrace
import FormalDerivative.Algebra.FunctionFieldTraceDualConverseGeneral
import FormalDerivative.Algebra.FunctionFieldKaehlerMonogenic
import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerTrace
import FormalDerivative.Algebra.FunctionFieldClassicalRatFunc
import FormalDerivative.Algebra.FittingMinors
import FormalDerivative.Algebra.FunctionFieldKaehlerFitting
import FormalDerivative.Algebra.FunctionFieldDedekindDifferent
import FormalDerivative.Algebra.FunctionFieldInfinityDedekindDifferent
import FormalDerivative.Algebra.FunctionFieldKaehlerConductor
import FormalDerivative.Algebra.FunctionFieldMasonUnconditional
import FormalDerivative.Algebra.FunctionFieldMasonRatFuncUnconditional
import FormalDerivative.Algebra.FunctionFieldDiscriminant
import FormalDerivative.Algebra.FunctionFieldDifferentDiscriminantBridge
import FormalDerivative.Algebra.FunctionFieldDifferentDegree
import FormalDerivative.Algebra.FunctionFieldDifferentRelNorm
import FormalDerivative.Algebra.FunctionFieldRelNormFactorization
import FormalDerivative.Algebra.FunctionFieldDiscriminantExponent
import FormalDerivative.Algebra.FunctionFieldPolynomialDegree
import FormalDerivative.Algebra.FunctionFieldRelNormDegree
import FormalDerivative.Algebra.FunctionFieldInfinityDiscriminant
import FormalDerivative.Algebra.FunctionFieldInfinityDifferentDiscriminantBridge
import FormalDerivative.Algebra.FunctionFieldInfinityDifferentRelNorm
import FormalDerivative.Algebra.FunctionFieldInfinityRelNormDegree
import FormalDerivative.Algebra.FunctionFieldLatticeIndex
import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import FormalDerivative.Algebra.FunctionFieldIdealQuotientDegree
import FormalDerivative.Algebra.FunctionFieldDiscriminantDegree
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree
import FormalDerivative.Algebra.FunctionFieldTwoChartEuler
import FormalDerivative.Algebra.FunctionFieldInfinityZeroPart
import FormalDerivative.Algebra.FunctionFieldTwoChartSmith
import FormalDerivative.Algebra.FunctionFieldDiscriminantAtInfinity
import FormalDerivative.Algebra.FunctionFieldTwoChartTraceChange
import FormalDerivative.Algebra.FunctionFieldInfinityRelNormFactorization
import FormalDerivative.Algebra.FunctionFieldCanonicalAssembly
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerReplacement
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerIndex
import FormalDerivative.Algebra.FunctionFieldTwoChartTransition
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerBase
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerScaled
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerFormula
import FormalDerivative.Algebra.FunctionFieldInfinityDiscriminantLocal
import FormalDerivative.Algebra.FunctionFieldDiscriminantSmithRelation
import FormalDerivative.Algebra.FunctionFieldLaurentIntegralClosure
import FormalDerivative.Algebra.FunctionFieldConductorizedUnconditional
import FormalDerivative.Algebra.FunctionFieldRadical
import FormalDerivative.Algebra.FunctionFieldMason
import FormalDerivative.Algebra.FunctionFieldLocalBound
import FormalDerivative.Algebra.FunctionFieldWronskian
import FormalDerivative.Algebra.FunctionFieldScaling
import FormalDerivative.Algebra.FunctionFieldRatFuncPlace
import FormalDerivative.Algebra.FunctionFieldRatFuncInfinity
import FormalDerivative.Algebra.FunctionFieldWronskianMultiplicity
import FormalDerivative.Algebra.FunctionFieldWronskianDegree
import FormalDerivative.Algebra.FunctionFieldRatFuncMason
import FormalDerivative.Algebra.FunctionFieldRatFuncMasonInfinity
import FormalDerivative.Algebra.FunctionFieldRatFuncMasonFinal
import FormalDerivative.Algebra.FunctionFieldPolynomialMason

open FormalDerivative

#print axioms polynomial_wronskian_eq
#print axioms polynomial_divRadical_dvd_derivative
#print axioms polynomial_divRadical_dvd_wronskian_left
#print axioms polynomial_divRadical_dvd_wronskian_right
#print axioms polynomial_natDegree_wronskian_lt_add
#print axioms polynomial_divRadical_dvd_wronskian
#print axioms polynomial_natDegree_divRadical
#print axioms polynomial_divRadical_natDegree_le_wronskian
#print axioms polynomial_abc_degree_of_wronskian_ne_zero
#print axioms polynomial_abc
#print axioms placeOrder_zero
#print axioms placeOrder_one
#print axioms placeOrder_mul
#print axioms placeOrder_inv
#print axioms placeOrder_eq_zero_iff
#print axioms principalDivisor_one
#print axioms principalDivisor_mul
#print axioms principalDivisor_inv
#print axioms principalDivisor_support_finite
#print axioms divisorDegree_zero
#print axioms divisorDegree_add
#print axioms divisorDegree_sub
#print axioms divisorDegree_neg
#print axioms principalDivisorFinsupp_apply
#print axioms principalDivisorDegree_mul
#print axioms principalDivisorDegree_inv
#print axioms placeOrder_of_isUnit
#print axioms transcendental_functionFieldXInv
#print axioms infinityChart_tower
#print axioms standardChart_algebraMap_comp
#print axioms infinityChartField_eq_standard
#print axioms infinityIntegers_isDedekindDomain
#print axioms placeOrder_algebraMap_eq_multiplicity
#print axioms functionFieldX_eq_algebraMap_X
#print axioms placeOrder_functionFieldX_eq_ramificationIdx
#print axioms placeDegree_eq_inertiaDeg
#print axioms principalDivisor_algebraMap_eq_placeOrder
#print axioms placeOrder_functionFieldX_eq_zero_of_not_mem
#print axioms principalDivisor_functionFieldX_eq
#print axioms principalDivisorDegree_functionFieldX
#print axioms infinityPrincipalDivisorDegree_functionFieldX
#print axioms finrank_infinityChartField_eq
#print axioms infinityPrincipalDivisorDegree_functionFieldX_eq
#print axioms fullPrincipalDivisorDegree_functionFieldX
#print axioms placeDegree_eq_basePrimeDegree_mul_inertiaDeg
#print axioms relNorm_prime
#print axioms relNorm_span_eq_finprod
#print axioms span_intNorm_eq_prod
#print axioms natDegree_intNorm_eq_sum
#print axioms principalDivisorDegree_eq_natDegree_intNorm
#print axioms basePrimeDegree_span_X
#print axioms count_intNorm_eq_sum_fiber
#print axioms multiplicity_spanX_intNorm_eq_sum
#print axioms finrank_quotient_eq_basePrimeDegreeY
#print axioms infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg
#print axioms relNorm_prime_y
#print axioms relNorm_span_eq_finprod_y
#print axioms span_intNorm_eq_prod_y
#print axioms degY_intNorm_eq_sum
#print axioms infinityPrincipalDivisorDegree_eq_degY_intNorm
#print axioms algebraMap_intNorm_y_eq_norm
#print axioms algebraMap_intNorm_y_eq_mul
#print axioms algebraMap_reverseInY
#print axioms degY_reverseInY
#print axioms infinityPartDegree_mul
#print axioms infinityPartDegree_inv
#print axioms count_intNorm_y_eq_sum_fiber
#print axioms infinityPartDegree_algebraMap_eq_count
#print axioms infinityPartDegree_algebraMap_eq_count'
#print axioms not_dvd_span_reverseInY
#print axioms count_span_eq_zero_of_not_dvd
#print axioms infinityPartDegree_eq_neg_natDegree
#print axioms productFormula
#print axioms infinityOrder_mul
#print axioms infinityOrder_of_isUnit
#print axioms divisorPositivePartDegree_nonneg
#print axioms finiteZeroDegree_nonneg
#print axioms finitePoleDegree_nonneg
#print axioms placeOrder_add_ge_min
#print axioms infinityOrder_add_ge_min
#print axioms placeOrderFull_add_ge_min
#print axioms placeOrderFull_neg
#print axioms placeOrderFull_min_three_eq_min_two
#print axioms placeOrderFull_eq_min_of_ne
#print axioms placeOrderFull_max_three_eq_max_two_of_ne
#print axioms placeOrderFull_spread_of_ne
#print axioms principalDivisor_eq_placeOrder
#print axioms infinityPrincipalDivisor_eq_infinityOrder
#print axioms trueDivisorDegree_eq
#print axioms trueDivisorDegree_eq_zero
#print axioms trueDivisorFinsupp_mul
#print axioms trueDivisorDegree_mul
#print axioms max_add_two_mul_min_three
#print axioms max_add_min_add_min_three
#print axioms divisorMax_apply
#print axioms divisorMin_apply
#print axioms finiteChart_max_add_min_add_min
#print axioms trueDivisor_max_add_min_add_min
#print axioms maxOrderDegree_add_two_mul_minOrderDegree
#print axioms spreadDegree_nonneg
#print axioms minOrderDegree_add_spreadDegree
#print axioms three_mul_minOrderDegree_add_spreadDegree
#print axioms fullDivisorDegree_eq_sum_support
#print axioms fullDivisorDegree_eq_sum_finset
#print axioms fullDivisorDegree_le_of_apply_le
#print axioms support_divisorRadical
#print axioms divisorRadical_add_apply_le
#print axioms fullDivisorDegree_divisorRadical
#print axioms supportDegree_nonneg
#print axioms supportDegree_le_of_support_subset
#print axioms spreadSupportDegree_nonneg
#print axioms spreadSupportDegree_eq_radicalDegree
#print axioms spreadSupportDegree_le_spreadDegree
#print axioms fullDivisorDegree_neg
#print axioms fullDivisorDegree_localBoundDivisor
#print axioms mason_of_local_bounds
#print axioms polynomial_pow_add_sub_one_dvd_wronskian
#print axioms int_le_max_add_min_of_le_add
#print axioms nat_le_max_add_min_of_le_add
#print axioms polynomial_wronskian_natDegree_add_one_le
#print axioms IsDerivation.map_inv'
#print axioms wronskian_div_div
#print axioms wronskian_three_pairings
#print axioms localBound_of_support
#print axioms min_three_add_right
#print axioms max_three_add_right
#print axioms divisorMin_add_right
#print axioms divisorSpread_add_right
#print axioms minOrderDegree_mul_right
#print axioms spreadSupportDegree_mul_right
#print axioms divisorSpread_nonneg
#print axioms divisorSpread_eq_zero_iff

/-! ## 有理函数域 `F(X)` 上的 Mason–Stothers（导子化证明） -/

#print axioms ratFuncIntegers_algebraMap_surjective
#print axioms ratFuncIntegersEquiv
#print axioms placeOrder_finitePlaceOfIrreducible
#print axioms isFractionRing_infinityPolynomials
#print axioms infinityIntegersEquiv
#print axioms infinityOrder_infinityPlace_polynomial
#print axioms infinityDegree_infinityPlace
#print axioms wronskian_pow_mul_pow
#print axioms polynomial_pow_two_mul_dvd_wronskian
#print axioms polynomial_multiplicity_wronskian_ge_two
#print axioms polynomial_multiplicity_wronskian_ge_sub_one
#print axioms natDegree_wronskian_add_two_le
#print axioms masonW_ne_zero
#print axioms finitePlace_localBound
#print axioms infinityPlace_mem_primesOver
#print axioms eq_infinityPlace_of_mem_primesOver
#print axioms infinityPlace_localBound
#print axioms exists_finitePlaceOfIrreducible
#print axioms mason_ratFunc
/-! ## 多项式 Mason–Stothers（经典形式） -/

#print axioms divRadical_mul_prime_dvd
#print axioms multiplicity_divRadical_le_multiplicity_wronskian
#print axioms divRadical_dvd_wronskian
#print axioms natDegree_mul_le_radical_add_wronskian
#print axioms natDegree_wronskian_add_one_le_pair
#print axioms polynomial_mason
/-! ## 多项式 Mason–Stothers：特征零形式（无 Wronskian 假设） -/

#print axioms isConstant_of_wronskian_eq_zero
#print axioms polynomial_mason_charZero
/-! ## 单原素导数局部界（导子化路线，一般亏格第一块） -/

#print axioms isDerivation_aeval
#print axioms IsDerivation.const_mul
#print axioms isDerivation_aeval_of_isDerivation
#print axioms differentIdeal_eq_span_minpoly_deriv
#print axioms aeval_minpoly_deriv_ne_zero
#print axioms differentExponent_eq_placeOrder_minpoly_deriv
#print axioms placeOrder_derivative_ge_neg_differentExponent
/-! ## 一般元素导数局部界（导子化路线，第二块） -/

#print axioms exists_uniformizer
#print axioms placeOrder_derivative_unit_ge
#print axioms placeOrder_derivative_integers_ge_sub_one
#print axioms placeOrder_derivative_ge_sub_one
/-! ## 有限位置导子化局部界（导子化路线，第三块） -/

#print axioms wronskian_pair_ge
#print axioms conductor_local_bound_arith
#print axioms three_eq_iff_spread_zero
#print axioms finitePlace_localBound_conductor
/-! ## 导子化 Mason 一般亏格装配 -/

#print axioms mason_of_local_bounds_neg
#print axioms mason_conductorized
/-! ## 无穷远图基础设施（导子化路线第五块） -/

#print axioms reciprocalDerivation_XInv
#print axioms reciprocalDerivation_C
#print axioms reciprocalDerivation_algebraMap
#print axioms infinityOrder_reciprocalDerivation
/-! ## 单原素倒数导子局部界（导子化路线，第五块续） -/

#print axioms infinityAeval_minpoly_deriv_ne_zero
#print axioms infinityDifferentIdeal_eq_span_minpoly_deriv
#print axioms infinityDifferentExponent_eq_infinityOrder_minpoly_deriv
#print axioms infinityOrder_reciprocalDerivation_integers_ge_neg
/-! ## 倒数图一般元素导数局部界（导子化路线，第五块续） -/

#print axioms exists_local_fraction_infinity
#print axioms infinityOrder_reciprocalDerivation_unit_ge
#print axioms infinityOrder_reciprocalDerivation_integers_ge_sub_one
#print axioms infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg
#print axioms infinityOrder_reciprocalDerivation_ge_sub_one
#print axioms infinityOrder_D_ge_sub_one
/-! ## 无穷远位置导子化局部界与最终装配（导子化路线，第五块终） -/

#print axioms wronskian_pair_ge_infinity
#print axioms infinityEinftyFinsupp_apply
#print axioms infinityPlace_localBound_conductor
#print axioms mason_conductorized_full
/-! ## 去单原素基础：整本原元与 conductor（导子化路线第六块） -/

#print axioms exists_polynomial_clear_denoms
#print axioms exists_integral_field_generator
#print axioms exists_integral_field_generator_infinity
#print axioms exists_mem_conductor_ne_zero
#print axioms exists_mem_conductor_infinity_ne_zero
/-! ## conductor 除子与 conductor 校正导数局部界（导子化路线第六块续） -/

#print axioms conductor_ne_bot
#print axioms differentExponent_add_conductorExponent_eq_placeOrder_minpoly_deriv
#print axioms placeOrder_derivative_aeval_ge_neg_differentExponent_add_conductor
#print axioms placeOrder_derivative_ge_neg_enlargedDifferentExponent
#print axioms Conductorized.placeOrder_derivative_ge_sub_one
#print axioms Conductorized.finitePlace_localBound_conductor
#print axioms Conductorized.mason_conductorized_general
/-! ## 倒数图 conductor 校正与完整装配（导子化路线第六块终） -/

#print axioms infinityConductor_ne_bot
#print axioms infinityDifferentExponent_add_conductorExponent_eq_infinityOrder_minpoly_deriv
#print axioms infinityOrder_reciprocalDerivation_aeval_ge_neg
#print axioms infinityOrder_reciprocalDerivation_integers_ge_neg_enlarged
#print axioms infinityEinftyConductorized_apply
#print axioms ConductorizedInfinity.infinityPlace_localBound_conductor
#print axioms mason_conductorized_full_general
#print axioms mason_conductorized_exists
#print axioms exists_conductor_data
/-! ## 迹–导子交换（去 conductor 损失第一块 T1） -/

#print axioms dR_trace_eq_trace_derivation
#print axioms ratFuncDerivative_compat
#print axioms trace_derivative_ratFunc
#print axioms trace_derivative_mul
/-! ## 迹对偶包含 ⇒ 锐局部界（去 conductor 损失第二块 T2） -/

#print axioms dual_one_eq_differentIdeal_inv
#print axioms differentIdeal_coe_ne_zero
#print axioms exists_mem_differentIdeal_placeOrder_eq
#print axioms placeOrder_ge_neg_differentExponent_of_mem_traceDual
#print axioms placeOrder_derivative_ge_neg_differentExponent_of_trace_integral
/-! ## 锐有限局部界链（去 conductor 损失第三块 T3） -/

#print axioms Sharp.integral_bound
#print axioms Sharp.placeOrder_derivative_unit_ge
#print axioms Sharp.placeOrder_derivative_integers_ge_sub_one
#print axioms Sharp.placeOrder_derivative_ge_sub_one
#print axioms Sharp.wronskian_pair_ge
#print axioms Sharp.finitePlace_localBound
#print axioms Sharp.mason_sharp_of_trace_integral
/-! ## 倒数图迹–导子交换（去 conductor 损失：无穷远第一块 T1∞） -/

#print axioms reciprocalDerivation_mem_infinityChartField
#print axioms infinityChartFieldDerivative_compat
#print axioms infinity_trace_derivative
#print axioms infinity_trace_derivative_mul
/-! ## 迹对偶一般桥与倒数图锐局部界（去 conductor 损失：无穷远第二块 T2∞） -/

#print axioms TraceDual.ord_ge_neg_differentExponent_of_trace_integral
#print axioms infinityOrder_reciprocalDerivation_ge_neg_of_trace_integral
/-! ## 典范锐无穷远除子与锐 Mason（去 conductor 损失：装配 T4） -/

#print axioms infinityEinftySharp
#print axioms infinityEinftySharp_apply
#print axioms infinityEinftySharp_eq_finsupp
#print axioms mason_sharp_canonical
/-! ## 倒数图锐局部界链与两图锐 Mason（去 conductor 损失：T3∞） -/

#print axioms SharpInfinity.integral_bound
#print axioms SharpInfinity.infinityOrder_reciprocalDerivation_unit_ge
#print axioms SharpInfinity.infinityOrder_reciprocalDerivation_integers_ge_sub_one
#print axioms SharpInfinity.infinityOrder_reciprocalDerivation_ge_sub_one
#print axioms SharpInfinity.wronskian_pair_ge_infinity
#print axioms SharpInfinity.infinityPlace_localBound_sharp
#print axioms SharpInfinity.mason_sharp_of_trace_integral_both
/-! ## 逆向桥：锐局部界 ⇒ 迹积分性（T5） -/

#print axioms isIntegral_of_forall_placeOrder_nonneg
#print axioms mem_traceDual_of_placeOrder_ge
#print axioms trace_integral_iff_local_bound
/-! ## 经典形式的全函数域 abc（最终装配 T6） -/

#print axioms trace_integral_of_placeOrder_ge
#print axioms mason_classical_of_trace_integral_both
#print axioms mason_classical_of_local_bound
/-! ## 一致性：锐定理 ⇒ conductor 校正定理（T7） -/

#print axioms sharp_divisor_le_conductorized
#print axioms mason_conductorized_of_trace_integral
/-! ## Kähler 零化 ⇒ 迹积分性（T8） -/

#print axioms trace_integral_of_kaehler_annihilates
#print axioms mason_classical_of_kaehler_annihilates
/-! ## 一般逆向桥与两图局部界（T9） -/

#print axioms TraceDual.trace_form_integral_of_ord_ge
#print axioms trace_integral_of_placeOrder_ge_of_ord
#print axioms isIntegral_of_forall_infinityOrder_nonneg
#print axioms infinity_trace_integral_of_infinityOrder_ge
#print axioms mason_classical_of_local_bounds_both
/-! ## 单原素情形 Kähler 零化（T10） -/

#print axioms kaehler_D_algebraMap
#print axioms kaehler_aeval_chain
#print axioms kaehler_annihilates_of_monogenic
#print axioms trace_integral_of_monogenic
/-! ## 倒数图 Kähler 化归（T11） -/

#print axioms TraceDual.dual_one_eq_differentIdeal_inv
#print axioms TraceDual.trace_form_integral_of_mem_inv
#print axioms infinity_dual_one_eq_differentIdeal_inv
#print axioms infinity_trace_integral_of_kaehler_annihilates
#print axioms infinity_kaehler_annihilates_of_monogenic
#print axioms mason_classical_of_kaehler_annihilates_both
/-! ## 有理函数域端到端回归（T12） -/

#print axioms ratFuncDerivative_isDerivation
#print axioms ratFuncDerivative_algebraMap
#print axioms kaehler_annihilates_ratFunc_fin
#print axioms kaehler_annihilates_ratFunc_inf
#print axioms differentDivisor_ratFunc_eq_zero
#print axioms infinityEinftySharp_ratFunc
#print axioms fullDivisorDegree_different_add_infinitySharp_ratFunc
#print axioms mason_classical_ratFunc
/-! ## Fitting 理想基础设施（T13） -/

#print axioms det_submatrix_smul_quotient_eq_zero
#print axioms fittingIdealZero_le_annihilator
#print axioms fittingIdealZero_le_annihilator_of_equiv
/-! ## 乘法表呈现的 Fitting 零化（T14） -/

#print axioms kaehler_D_eq_sum
#print axioms mulPresentationEval_range_eq_top
#print axioms eval_mulRelationVector
#print axioms fittingIdealZero_mulPresentation_le_annihilator
/-! ## Dedekind 导数值：余不同 / 单原素不同（T15） -/

#print axioms minpoly_derivative_mem_traceDual
#print axioms minpoly_derivative_mem_differentIdeal_inv
#print axioms minpoly_derivative_mem_differentIdeal_of_adjoin
/-! ## 倒数图 Dedekind 导数值（T16） -/

#print axioms infinity_minpoly_derivative_mem_traceDual
#print axioms infinity_minpoly_derivative_mem_infinityDifferentIdeal_inv
/-! ## 导数 × conductor 零化 Kähler（T17） -/

#print axioms conductor_mul_minpoly_deriv_annihilates_kaehler
#print axioms forall_conductor_mul_minpoly_deriv_annihilates_kaehler
#print axioms kaehler_annihilates_of_conductor_eq_top
/-! ## 整基 + 迹对偶基：无条件 Kähler 零化（T18/T19） -/

#print axioms dualBase_pairing
#print axioms mul_dualBase_eq_sum
#print axioms sum_basis_mul_dualBase_eq_one
#print axioms delta_mul_dualBase_mem
#print axioms kaehler_annihilates_differentIdeal
#print axioms hann_fin_unconditional
#print axioms infinityDualBase_pairing
#print axioms infinitySum_basis_mul_dualBase_eq_one
#print axioms infinityDelta_mul_dualBase_mem
#print axioms infinityKaehler_annihilates_differentIdeal
#print axioms hann_inf_unconditional
/-! ## 无条件锐 Mason（T20） -/

#print axioms mason_sharp_unconditional
#print axioms mason_classical_unconditional
/-! ## hdeg 归约与有理函数域无条件回归（T21） -/

#print axioms mason_classical_ratFunc_unconditional
#print axioms fullDivisorDegree_embDomain_inr
#print axioms fullDivisorDegree_infinityPrincipalDivisorFinsupp_functionFieldXInv
#print axioms hdeg_of_riemannHurwitz
#print axioms fullDivisorDegree_different_add_infinitySharp_eq_iff
#print axioms hdeg_of_riemannHurwitz_split
/-! ## 判别式控制余不同（T22） -/

#print axioms traceCoeff_spec
#print axioms discA_spec
#print axioms discA_ne_zero
#print axioms disc_mul_dualBase_mem
#print axioms traceDual_expansion
#print axioms disc_mul_traceDual_le
#print axioms disc_mul_codifferent_le
/-! ## 倒数图判别式控制余不同（T23） -/

#print axioms infinityDiscA_spec
#print axioms infinityDiscA_ne_zero
#print axioms infinityDisc_mul_dualBase_mem
#print axioms infinityTraceDual_expansion
#print axioms infinityDisc_mul_codifferent_le
/-! ## 无条件 conductor 校正 Mason（T24） -/

#print axioms mason_conductorized_full_general_unconditional
#print axioms mason_conductorized_full_general_via_sharp
/-! ## Riemann–Roch 空间基础设施（T25） -/

/-! ## true 次数与负次数消失（T26） -/

/-! ## RR 的 codim ≤ 1 步（T27） -/

/-! ## 剩余域在 F 上有限（T28） -/

/-! ## Riemann 不等式（T29） -/

/-! ## Riemann–Roch 空间的有限维性（T30） -/

/-! ## 无条件 Riemann 不等式（T31） -/

/-! ## 判别式–不同桥（T32） -/

#print axioms discA_mem_differentIdeal
#print axioms differentExponent_le_multiplicity_span_discA
#print axioms multiplicity_span_discA_eq_ramificationIndex_mul
#print axioms differentExponent_le_ramificationIndex_mul_multiplicity_discA
/-! ## 倒数图判别式–不同桥（T33） -/

#print axioms infinityDifferentIdeal_ne_bot'
#print axioms infinityDiscA_mem_infinityDifferentIdeal
#print axioms infinityDifferentExponent_le_multiplicity_span_infinityDiscA
#print axioms multiplicity_span_infinityDiscA_eq_ramificationIndex_mul
#print axioms infinityDifferentExponent_le_ramificationIndex_mul_multiplicity
/-! ## 分歧除子的位置和与全局局部界（T34） -/

#print axioms differentExponentFinsupp
#print axioms differentDivisor_eq_embDomain
#print axioms fullDivisorDegree_differentDivisor_eq
#print axioms fullDivisorDegree_differentDivisor_le
/-! ## 单原素范数–判别式桥（T35） -/

#print axioms map_relNorm_differentIdeal_eq_span_norm
#print axioms map_relNorm_differentIdeal_eq_span_discr
#print axioms relNorm_differentIdeal_eq_span_discA_powerBasis
/-! ## 倒数图单原素范数–判别式桥（T36） -/

#print axioms map_relNorm_infinityDifferentIdeal_eq_span_norm
#print axioms map_relNorm_infinityDifferentIdeal_eq_span_discr
#print axioms relNorm_infinityDifferentIdeal_eq_span_infinityDiscA_powerBasis
/-! ## 相对范数的素理想分解指数公式（T37） -/

#print axioms functionFieldPrimesOverFintype
#print axioms emultiplicity_relNorm_eq_sum
#print axioms multiplicity_relNorm_eq_sum
#print axioms multiplicity_relNorm_differentIdeal_eq_sum
/-! ## 单原素情形判别式重数 = different 次数（T38） -/

#print axioms multiplicity_discA_eq_sum
/-! ## 多项式次数按素因子分解（T39） -/

#print axioms multiset_sum_map_eq_sum_toFinset_count
#print axioms natDegree_eq_sum_multiplicity_natDegree
#print axioms natDegree_eq_sum_multiplicity_natDegree_int
/-! ## 相对范数次数 = different 除子次数（T40） -/

#print axioms placeDegree_eq_inertiaDeg_mul_natDegree
#print axioms natDegree_relNorm_eq_sum_multiplicity
#print axioms exists_natDegree_relNorm_differentIdeal
/-! ## 倒数图相对范数次数 = different 除子次数（T40∞） -/

#print axioms degY_relNorm_eq_sum_infinityMultiplicity
#print axioms exists_degY_relNorm_infinityDifferentIdeal_eq_infinityDivisorDegree
#print axioms exists_degY_relNorm_infinityDifferentIdeal_eq_fullDivisorDegree_embDomain_inr
#print axioms exists_natDegree_pullback_relNorm_infinityDifferentIdeal
/-! ## 一般格指数与判别式次数（T42） -/

#print axioms finrank_quotient_eq_natDegree_det
#print axioms finrank_traceDual_quotient_eq_natDegree_discA
#print axioms finrank_differentInverse_quotient_eq_natDegree_discA
/-! ## 两图 Čech 模型与算术亏格（T43） -/

#print axioms twoChartH0_ratFunc_finrank
#print axioms twoChartH1_ratFunc_finrank
#print axioms twoChartChi_ratFunc
#print axioms twoChartArithmeticGenus_ratFunc
#print axioms twoChartH1_moduleFinite
/-! ## 理想商维数与范数次数（T44） -/

#print axioms finrank_quotient_primePow
#print axioms finrank_quotient_eq_sum_multiplicity
#print axioms finrank_quotient_eq_natDegree_relNorm
#print axioms finrank_differentIdeal_quotient_eq_fullDivisorDegree
/-! ## 一般整基判别式次数 = different 次数（T45） -/

#print axioms finrank_differentInverse_quotient_eq_differentIdeal_quotient
#print axioms finrank_differentIdeal_quotient_eq_natDegree_discA
#print axioms natDegree_discA_eq_fullDivisorDegree_differentDivisor
/-! ## 无穷图一般商维数与判别式次数（T45∞） -/

#print axioms infinity_finrank_quotient_eq_degY_relNorm
#print axioms infinity_finrank_differentInverse_quotient_eq_differentIdeal_quotient
#print axioms infinity_finrank_differentIdeal_quotient_eq_degY_discA
#print axioms natCast_degY_infinityDiscA_eq_infinityDivisorDegree
/-! ## 对角 Laurent 模型的 Euler 公式 -/

#print axioms TwoChartMonomial.diagonal_chi
/-! ## 无穷远 `Y=0` 支撑筛选 -/

#print axioms infinityEinftySharp_eq_differentZeroPart_sub
#print axioms infinityDivisorDegree_principalZeroPart
/-! ## Laurent 坐标嵌入 -/

#print axioms TwoChartSmith.laurentToRatFunc_injective
#print axioms TwoChartSmith.mem_range_laurentToRatFunc_iff
/-! ## 判别式反射、迹坐标识别与 `Y=0` 范数分解 -/

#print axioms aeval_XInv_reverse_discA_ne_zero
#print axioms trace_infinityChart_eq
#print axioms infinityMultiplicity_relNorm_differentIdeal_infinityChartX_eq_sum
#print axioms int_infinityMultiplicity_relNorm_differentIdeal_chartX_eq_degree_zeroPart
/-! ## 典范次数装配与有理函数域新亏格回归 -/

#print axioms canonicalDegree_eq_two_mul_genus_sub_two_of_smith
#print axioms mason_classical_of_smith
#print axioms canonicalDegree_eq_two_mul_genus_sub_two_of_discriminant
#print axioms mason_classical_of_discriminant
#print axioms canonicalDegree_eq_two_mul_genus_sub_two
#print axioms mason_classical_unconditional
#print axioms mason_classical_of_canonical_degree
#print axioms canonicalDegree_ratFunc
#print axioms mason_classical_ratFunc_of_twoChartGenus
/-! ## 实际两图格替换、基准 Euler 与公共 Laurent 开集 -/

#print axioms TwoChartEulerReplacement.chi_sub_chi_eq_finrank_quotient
#print axioms twoChart_chi_C
#print axioms powY_twoChartBInf_basis_mem_C
#print axioms twoChartTransitionP_column_K
#print axioms twoChartB01_eq_integralClosure_laurent
#print axioms twoChartB01_eq_BInfLocalized
#print axioms twoChart_finrank_C_quotient_scaledBInf
#print axioms twoChart_finrank_BInf_quotient_scaled
#print axioms TwoChartEulerReplacement.quotientSubmoduleMapEquiv
#print axioms TwoChartEulerReplacement.finiteDimensional_h0_of_quotient
#print axioms TwoChartEulerFormula.chi_BInf_eq_card_add_mul_sub_degY_detP
#print axioms TwoChartEulerFormula.twoChartChi_eq_card_sub_smithSum
#print axioms int_multiplicity_chartX_discA_eq_degree_zeroPart
#print axioms degY_detP_eq_multiplicity
#print axioms twoChart_discriminant_polynomial_relation
#print axioms twoChart_discriminant_zeroPart_eq_two_mul_smithSum
#print axioms twoChart_fullDivisorDegree_different_add_infinityZeroPart_eq_two_mul_smithSum
