import FormalDerivativeFermat.Experiments.FermatCurveIrreducible
import Mathlib.RingTheory.Localization.FractionRing

/-!
# 费马曲线函数域（`n = 3`）

坐标环 `A = K[u,v]/(u^3+v^3-1)` 已证明是整域，因此可以取分式域
`K(C_3) = FractionRing A`。本文件证明：

* `(u,v,1)` 在分式域中满足 `u^3 + v^3 = 1`；
* `u,v` 都不是常数（分式域中的射影非常数）；
* 切向导子的 Wronskian 在坐标环中是单位，因此在分式域中非零。

导子本身目前在坐标环上定义；把它显式延拓到分式域仍待下一步。
-/

namespace FormalDerivative

open MvPolynomial

variable (K : Type*) [Field K] [DecidableEq K] [CharZero K]

/-- 在 `(a,b)` 处的求值同态。 -/
noncomputable def curveEvalAt (a b : K) : MvPolynomial (Fin 2) K →+* K :=
  MvPolynomial.eval ![a, b]

/-- 求值在 `u` 上取值。 -/
@[simp]
theorem curveEvalAt_X0 (a b : K) :
    curveEvalAt K a b (MvPolynomial.X 0) = a := by
  simp [curveEvalAt]

/-- 求值在 `v` 上取值。 -/
@[simp]
theorem curveEvalAt_X1 (a b : K) :
    curveEvalAt K a b (MvPolynomial.X 1) = b := by
  simp [curveEvalAt]

/-- 求值在常数上取值。 -/
@[simp]
theorem curveEvalAt_C (a b c : K) :
    curveEvalAt K a b (MvPolynomial.C c) = c := by
  simp [curveEvalAt]

/-- 曲线上的点使关系取值为零。 -/
theorem curveEvalAt_relation_three (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    curveEvalAt K a b (curveRelation K 3) = 0 := by
  unfold curveRelation
  rw [map_sub, map_add, map_pow, map_pow]
  simp [curveEvalAt, h]

/-- 若求值杀死关系，则它杀死关系理想中的每个元素。 -/
theorem curveEvalAt_eq_zero_of_mem_span {a b : K}
    (hR : curveEvalAt K a b (curveRelation K 3) = 0)
    {x : MvPolynomial (Fin 2) K}
    (hx : x ∈ Ideal.span {curveRelation K 3}) :
    curveEvalAt K a b x = 0 := by
  have hle : Ideal.span {curveRelation K 3} ≤
      Ideal.comap (curveEvalAt K a b) ⊥ := by
    rw [Ideal.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change curveEvalAt K a b (curveRelation K 3) ∈ (⊥ : Ideal K)
    rw [hR]
    exact Ideal.zero_mem _
  have := hle hx
  simpa using this

/-- 在坐标环中，`u` 不是常数。 -/
theorem curveX0_not_const_quotient :
    ¬ ∃ a : K,
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) =
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.C a) := by
  rintro ⟨a, ha⟩
  have hmem : MvPolynomial.X 0 - MvPolynomial.C a ∈
      Ideal.span {curveRelation K 3} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, sub_self]
  have h10 := curveEvalAt_eq_zero_of_mem_span K (a := (1 : K)) (b := 0)
    (curveEvalAt_relation_three K 1 0 (by norm_num)) hmem
  have h01 := curveEvalAt_eq_zero_of_mem_span K (a := (0 : K)) (b := 1)
    (curveEvalAt_relation_three K 0 1 (by norm_num)) hmem
  rw [map_sub, curveEvalAt_X0, curveEvalAt_C] at h10 h01
  have ha1 : a = 1 := by
    linear_combination -h10
  have ha0 : a = 0 := by
    linear_combination -h01
  exact zero_ne_one (ha0.symm.trans ha1)

/-- 在坐标环中，`v` 不是常数。 -/
theorem curveX1_not_const_quotient :
    ¬ ∃ a : K,
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) =
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.C a) := by
  rintro ⟨a, ha⟩
  have hmem : MvPolynomial.X 1 - MvPolynomial.C a ∈
      Ideal.span {curveRelation K 3} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, sub_self]
  have h10 := curveEvalAt_eq_zero_of_mem_span K (a := (1 : K)) (b := 0)
    (curveEvalAt_relation_three K 1 0 (by norm_num)) hmem
  have h01 := curveEvalAt_eq_zero_of_mem_span K (a := (0 : K)) (b := 1)
    (curveEvalAt_relation_three K 0 1 (by norm_num)) hmem
  rw [map_sub, curveEvalAt_X1, curveEvalAt_C] at h10 h01
  have ha0 : a = 0 := by
    linear_combination -h10
  have ha1 : a = 1 := by
    linear_combination -h01
  exact zero_ne_one (ha0.symm.trans ha1)

/-- `n = 3` 坐标环的整性实例，供分式域使用。 -/
noncomputable instance curveQuotientIsDomain :
    IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3}) :=
  curveQuotient_isDomain_three K

/-- `n = 3` 费马曲线的函数域。 -/
abbrev CurveFunctionField : Type _ :=
  FractionRing (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})

/-- 分式域中的常数。 -/
noncomputable def curveConst (a : K) : CurveFunctionField K :=
  algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K)
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.C a))

/-- 分式域中的 `u`。 -/
noncomputable def curveU : CurveFunctionField K :=
  algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K)
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0))

/-- 分式域中的 `v`。 -/
noncomputable def curveV : CurveFunctionField K :=
  algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K)
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1))

/-- `u` 在分式域中不是常数。 -/
theorem curveU_not_const : ¬ ∃ a : K, curveU K = curveConst K a := by
  rintro ⟨a, ha⟩
  apply curveX0_not_const_quotient K
  refine ⟨a, ?_⟩
  apply IsFractionRing.injective
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K)
  exact ha

/-- `v` 在分式域中不是常数。 -/
theorem curveV_not_const : ¬ ∃ a : K, curveV K = curveConst K a := by
  rintro ⟨a, ha⟩
  apply curveX1_not_const_quotient K
  refine ⟨a, ?_⟩
  apply IsFractionRing.injective
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K)
  exact ha

/-- 分式域中的费马关系。 -/
theorem curveU_pow_add_curveV_pow :
    curveU K ^ 3 + curveV K ^ 3 = 1 := by
  have h0 : Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (curveRelation K 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hq : (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0)) ^ 3 +
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1)) ^ 3 - 1 = 0 := by
    have h := h0
    unfold curveRelation at h
    rw [map_sub, map_add, map_pow, map_pow, map_one] at h
    exact h
  have h1 := congrArg
    (algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)) hq
  rw [map_sub, map_add, map_pow, map_pow, map_one, map_zero] at h1
  have h1' : curveU K ^ 3 + curveV K ^ 3 - 1 = 0 := by
    simpa [curveU, curveV] using h1
  linear_combination h1'

/-- 射影非常数：至少一个坐标不是常数。 -/
def CurveProjectivelyNonconstant (u v : CurveFunctionField K) : Prop :=
  (¬ ∃ a : K, u = curveConst K a) ∨ (¬ ∃ a : K, v = curveConst K a)

/-- `(u,v)` 是射影非常数的。 -/
theorem curveU_curveV_projectivelyNonconstant :
    CurveProjectivelyNonconstant K (curveU K) (curveV K) :=
  Or.inl (curveU_not_const K)

/-- `u` 在分式域中非零。 -/
theorem curveU_ne_zero : curveU K ≠ 0 := by
  intro h
  have hq : Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) = 0 := by
    apply IsFractionRing.injective
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
    simpa [curveU] using h
  have hmem : MvPolynomial.X 0 ∈ Ideal.span {curveRelation K 3} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hq
  have h10 := curveEvalAt_eq_zero_of_mem_span K (a := (1 : K)) (b := 0)
    (curveEvalAt_relation_three K 1 0 (by norm_num)) hmem
  rw [curveEvalAt_X0] at h10
  exact one_ne_zero h10

/-- `v` 在分式域中非零。 -/
theorem curveV_ne_zero : curveV K ≠ 0 := by
  intro h
  have hq : Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) = 0 := by
    apply IsFractionRing.injective
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
    simpa [curveV] using h
  have hmem : MvPolynomial.X 1 ∈ Ideal.span {curveRelation K 3} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hq
  have h01 := curveEvalAt_eq_zero_of_mem_span K (a := (0 : K)) (b := 1)
    (curveEvalAt_relation_three K 0 1 (by norm_num)) hmem
  rw [curveEvalAt_X1] at h01
  exact one_ne_zero h01

/-- 切向导子在 `u` 上的取值在分式域中非零。 -/
theorem curveDerivation_u_functionField_ne_zero :
    algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
        (curveDerivation K 3 (MvPolynomial.X 0))) ≠ 0 := by
  rw [curveDerivation_X0]
  have h : algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
        (MvPolynomial.X 1 ^ (3 - 1))) = (curveV K) ^ (3 - 1) := by
    rw [map_pow (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})) (MvPolynomial.X 1)]
    simp [curveV]
  rw [h]
  exact pow_ne_zero _ (curveV_ne_zero K)

/-- 切向导子在 `v` 上的取值在分式域中非零。 -/
theorem curveDerivation_v_functionField_ne_zero :
    algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
        (curveDerivation K 3 (MvPolynomial.X 1))) ≠ 0 := by
  rw [curveDerivation_X1]
  have h : algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
        (-(MvPolynomial.X 0 ^ (3 - 1)))) = -(curveU K) ^ (3 - 1) := by
    rw [map_neg, map_pow (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})) (MvPolynomial.X 0)]
    simp [curveU]
  rw [h]
  exact neg_ne_zero.mpr (pow_ne_zero _ (curveU_ne_zero K))

/-- `W` 在分式域中的像非零（它在坐标环中是单位）。 -/
theorem curveWronskian_functionField_ne_zero :
    algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
      (CurveFunctionField K)
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (curveWronskian K 3)) ≠ 0 := by
  have hunit := curveWronskian_quotient_isUnit K 3 (by norm_num)
  exact (hunit.map (algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K))).ne_zero

/-- F4 反例包：非常数解 + 非零 Wronskian。 -/
structure FermatCurveWitness (K : Type*) [Field K] [DecidableEq K] [CharZero K] where
  /-- 第一个坐标。 -/
  u : CurveFunctionField K
  /-- 第二个坐标。 -/
  v : CurveFunctionField K
  /-- 费马关系。 -/
  relation : u ^ 3 + v ^ 3 = 1
  /-- 射影非常数。 -/
  projectivelyNonconstant : CurveProjectivelyNonconstant K u v
  /-- 切向 Wronskian。 -/
  wronskian : CurveFunctionField K
  /-- `W` 非零。 -/
  wronskian_ne_zero : wronskian ≠ 0

/-- 费马曲线函数域给出的 F4 反例。 -/
noncomputable def fermatCurveWitness : FermatCurveWitness K where
  u := curveU K
  v := curveV K
  relation := curveU_pow_add_curveV_pow K
  projectivelyNonconstant := curveU_curveV_projectivelyNonconstant K
  wronskian := algebraMap (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3})
    (CurveFunctionField K)
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (curveWronskian K 3))
  wronskian_ne_zero := curveWronskian_functionField_ne_zero K

/-- F4 反例存在。 -/
theorem fermatCurveWitness_exists : Nonempty (FermatCurveWitness K) :=
  ⟨fermatCurveWitness K⟩

end FormalDerivative
