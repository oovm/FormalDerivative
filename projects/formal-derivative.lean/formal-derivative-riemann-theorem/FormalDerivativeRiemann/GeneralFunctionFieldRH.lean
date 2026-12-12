import FormalDerivativeRiemann.EulerLeadingTerm

/-!
# 一般函数域的实际 Euler ζ 函数：零点圆与临界线
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]


open PowerSeries

/-- 由全部真实素位的 Euler 级数确定分子，不输入任何特征值。 -/
noncomputable def placeZetaPolynomial (hfull : FullConstantField F K) : ℂ[X] :=
  (placeZeta_rational F K hfull).choose

theorem placeZetaPolynomial_spec (hfull : FullConstantField F K) :
    (placeZetaPolynomial F K hfull).coeff 0 = 1 ∧
    placeZetaSer F K * (1 - X) * (1 - C (Fintype.card F : ℂ)*X) =
      (placeZetaPolynomial F K hfull : PowerSeries ℂ) :=
  (placeZeta_rational F K hfull).choose_spec

/-- 有理延拓的值。分母为零的两个点在零点定理中显式排除。 -/
noncomputable def functionFieldZeta (hfull : FullConstantField F K) (u : ℂ) : ℂ :=
  (placeZetaPolynomial F K hfull).eval u / ((1-u) * (1-(Fintype.card F : ℂ)*u))

/-- 逆根按重数取自实际分子的反转多项式。平方层的点数界控制上界，
黎曼–罗赫确定最高系数，乘积等号排除圆内逆根。 -/
theorem functionField_inverse_root_RH (hfull : FullConstantField F K) :
    ∀ c ∈ (placeZetaPolynomial F K hfull).reverse.roots,
      ‖c‖ = Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨h0, hp⟩ := placeZetaPolynomial_spec F K hfull
  obtain ⟨he, hn⟩ := numerator_eq_reverse_roots h0
  obtain ⟨g, hd, hl⟩ := placeZeta_numerator_invariants F K hfull hp
  rw [he] at hd hl
  apply eulerZeta_norm_of_numerator F hfull hn hd
  · rw [hl, norm_pow, Complex.norm_natCast]
  have h1 : geomOne * (1-X : PowerSeries ℂ) = 1 := by
    have hg : (geomOne : PowerSeries ℂ) = geomGeom 1 := by
      ext n
      rw [coeff_geomOne, coeff_geomGeom, one_pow]
    rw [hg]
    simpa only [map_one, one_mul] using geomGeom_mul_one_sub (1 : ℂ)
  rw [← coe_eulerNumeratorPoly, ← he, ← hp]
  calc
    _ = placeZetaSer F K * (geomOne * (1-X)) *
        (geomGeom (Fintype.card F : ℂ) * (1-C (Fintype.card F : ℂ)*X)) := by
          rw [h1, geomGeom_mul_one_sub, mul_one, mul_one]
    _ = _ := by ring

theorem functionField_numerator_RH (hfull : FullConstantField F K) {u : ℂ}
    (hu : (placeZetaPolynomial F K hfull).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  obtain ⟨he, _⟩ := numerator_eq_reverse_roots (placeZetaPolynomial_spec F K hfull).1
  rw [he, eval_eulerNumeratorPoly, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu
  obtain ⟨c, hc, hz⟩ := hu
  have hcu := (sub_eq_zero.mp hz).symm
  have hnorm : ‖c‖ * ‖u‖ = 1 := by rw [← norm_mul, hcu, norm_one]
  have hi : ‖u‖ = ‖c‖⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm, hnorm])
  rw [hi, functionField_inverse_root_RH F K hfull c hc, inv_pow, Real.sq_sqrt (by positivity)]

theorem functionField_zeta_zero_RH (hfull : FullConstantField F K) {u : ℂ}
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ)*u ≠ 1)
    (hz : functionFieldZeta F K hfull u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hden := mul_ne_zero (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr huq.symm)
  exact functionField_numerator_RH F K hfull ((div_eq_zero_iff.mp hz).resolve_right hden)

/-- 一般函数域 RH：底域是完整常数域，给定有限可分投影，零点取自实际 Euler ζ。 -/
theorem functionField_zeta_critical_line (hfull : FullConstantField F K) {s : ℂ}
    (hu : (Fintype.card F : ℂ) ^ (-s) ≠ 1)
    (huq : (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (-s) ≠ 1)
    (hz : functionFieldZeta F K hfull ((Fintype.card F : ℂ) ^ (-s)) = 0) :
    s.re = 1 / 2 := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  exact critical_line_of_root_normSq hq (functionField_zeta_zero_RH F K hfull hu huq hz)
    (by rw [Complex.ofReal_natCast])

end FormalDerivativeRiemann.GeneralFunctionField
