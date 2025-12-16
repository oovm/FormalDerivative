import FormalDerivative.Algebra.FunctionFieldKaehlerMonogenic
import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerTrace
import FormalDerivative.Algebra.FunctionFieldRatFuncMasonFinal
import Mathlib.FieldTheory.Minpoly.Field

/-!
# 经典 Mason 不等式的 Kähler 化归管线在 `K = F(X)` 上的端到端回归

本文件把新的 Kähler 化归管线（T8–T11）在有理函数域 `K = F(X)` 上做端到端验证：

* 有限图与倒数图的两条 Kähler 零化条件在 `K = F(X)` 情形成立
  （`kaehler_annihilates_ratFunc_fin`、`kaehler_annihilates_ratFunc_inf`）；
* 典范次数条件 `deg(𝔇 + E∞) = −2` 在 `K = F(X)` 情形成立
  （`hdeg_ratFunc`）；
* 于是由 `mason_classical_of_kaehler_annihilates_both` 得到
  `2 ≤ minDeg(a,b,c) + #S`，与已有的 `mason_ratFunc` 结论一致。

为使 `ratFuncDerivative` 成为真正的加法导子，本文件先用 `RatFunc.liftOn'`
给出商法则实现的导子 `ratFuncD`，证明它与 `ratFuncDerivative` 相同，
再证明其加法性与 Leibniz 律。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (F : Type*) [Field F]

/-! ## 有理函数域上由商法则给出的加法导子 -/

/-- 商法则在多项式对 `(p, q)` 上的取值。 -/
private noncomputable def ratFuncDFun (p q : Polynomial F) : F⟮X⟯ :=
  (algebraMap F[X] F⟮X⟯ p.derivative * algebraMap F[X] F⟮X⟯ q -
      algebraMap F[X] F⟮X⟯ p * algebraMap F[X] F⟮X⟯ q.derivative) /
    (algebraMap F[X] F⟮X⟯ q) ^ 2

/-- `ratFuncDFun` 在 `q = 0` 处的退化值。 -/
private theorem ratFuncDFun_f0 (p : Polynomial F) :
    ratFuncDFun F p 0 = ratFuncDFun F 0 1 := by
  simp [ratFuncDFun]

/-- 商法则对分子分母同时乘以非零多项式不变。 -/
private theorem ratFuncDFun_H :
    ∀ {p q a : Polynomial F} (_hq : q ≠ 0) (_ha : a ≠ 0),
      ratFuncDFun F (a * p) (a * q) = ratFuncDFun F p q := by
  intro p q a _hq ha
  have haK : algebraMap F[X] F⟮X⟯ a ≠ 0 := RatFunc.algebraMap_ne_zero ha
  simp only [ratFuncDFun, Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

/-- 用商法则定义的有理函数域导子（先经 `RatFunc.liftOn'` 保证良定义）。 -/
private noncomputable def ratFuncD (r : F⟮X⟯) : F⟮X⟯ :=
  RatFunc.liftOn' r (ratFuncDFun F) (ratFuncDFun_H F)

/-- `ratFuncD` 在显式分式上的取值。 -/
private theorem ratFuncD_div (p q : Polynomial F) (_hq : q ≠ 0) :
    ratFuncD F (algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ q) =
      ratFuncDFun F p q := by
  rw [ratFuncD]
  exact RatFunc.liftOn'_div p q (ratFuncDFun F) (ratFuncDFun_f0 F) (ratFuncDFun_H F)

/-- `ratFuncD` 与 `ratFuncDerivative` 相同。 -/
private theorem ratFuncD_eq_ratFuncDerivative (r : F⟮X⟯) :
    ratFuncD F r = ratFuncDerivative (F := F) r := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [ratFuncD_div F (RatFunc.num r) (RatFunc.denom r) (RatFunc.denom_ne_zero r)]
  simp only [ratFuncDFun, ratFuncDerivative, map_sub, map_mul, map_pow]

/-- `ratFuncD` 的加法性。 -/
private theorem ratFuncD_add (x y : F⟮X⟯) :
    ratFuncD F (x + y) = ratFuncD F x + ratFuncD F y := by
  induction x using RatFunc.induction_on with
  | _ p q hq =>
    induction y using RatFunc.induction_on with
    | _ u v hv =>
  have hqK : algebraMap F[X] F⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hvK : algebraMap F[X] F⟮X⟯ v ≠ 0 := RatFunc.algebraMap_ne_zero hv
  have hsum : algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ q +
      algebraMap F[X] F⟮X⟯ u / algebraMap F[X] F⟮X⟯ v =
      algebraMap F[X] F⟮X⟯ (p * v + u * q) / algebraMap F[X] F⟮X⟯ (q * v) := by
    rw [map_add, map_mul, map_mul, div_add_div _ _ hqK hvK]
    simp only [map_mul]
    field_simp [hqK, hvK]
  rw [hsum, ratFuncD_div F _ _ (mul_ne_zero hq hv), ratFuncD_div F _ _ hq,
    ratFuncD_div F _ _ hv]
  simp only [ratFuncDFun, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hqK, hvK]
  ring

/-- `ratFuncD` 的 Leibniz 律。 -/
private theorem ratFuncD_mul (x y : F⟮X⟯) :
    ratFuncD F (x * y) = ratFuncD F x * y + x * ratFuncD F y := by
  induction x using RatFunc.induction_on with
  | _ p q hq =>
    induction y using RatFunc.induction_on with
    | _ u v hv =>
  have hqK : algebraMap F[X] F⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hvK : algebraMap F[X] F⟮X⟯ v ≠ 0 := RatFunc.algebraMap_ne_zero hv
  have hmul : algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ q *
      (algebraMap F[X] F⟮X⟯ u / algebraMap F[X] F⟮X⟯ v) =
      algebraMap F[X] F⟮X⟯ (p * u) / algebraMap F[X] F⟮X⟯ (q * v) := by
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hmul, ratFuncD_div F _ _ (mul_ne_zero hq hv), ratFuncD_div F _ _ hq,
    ratFuncD_div F _ _ hv]
  simp only [ratFuncDFun, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hqK, hvK]
  ring

/-- `ratFuncDerivative` 是加法导子。 -/
theorem ratFuncDerivative_isDerivation :
    IsDerivation (ratFuncDerivative (F := F)) where
  map_add a b := by
    rw [← ratFuncD_eq_ratFuncDerivative, ← ratFuncD_eq_ratFuncDerivative,
      ← ratFuncD_eq_ratFuncDerivative]
    exact ratFuncD_add F a b
  map_mul a b := by
    rw [← ratFuncD_eq_ratFuncDerivative, ← ratFuncD_eq_ratFuncDerivative,
      ← ratFuncD_eq_ratFuncDerivative]
    exact ratFuncD_mul F a b

/-- `ratFuncDerivative` 在多项式上的取值就是导数。 -/
theorem ratFuncDerivative_algebraMap (p : Polynomial F) :
    ratFuncDerivative (F := F) (algebraMap F[X] F⟮X⟯ p) =
      algebraMap F[X] F⟮X⟯ p.derivative := by
  rw [← ratFuncD_eq_ratFuncDerivative]
  have hp : algebraMap F[X] F⟮X⟯ p =
      algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ (1 : Polynomial F) := by simp
  rw [hp, ratFuncD_div F p 1 one_ne_zero]
  simp [ratFuncDFun]

/-! ## 两条 Kähler 零化条件 -/

/-- 有限图 Kähler 零化：在 `K = F(X)` 上对任意 `δ` 成立。 -/
theorem kaehler_annihilates_ratFunc_fin :
    ∀ (δ : ringOfIntegers F (RatFunc F)),
      δ ∈ differentIdeal F[X] (ringOfIntegers F (RatFunc F)) →
      ∀ b : ringOfIntegers F (RatFunc F),
        δ • KaehlerDifferential.D F (ringOfIntegers F (RatFunc F)) b ∈
          Submodule.span (ringOfIntegers F (RatFunc F))
            {KaehlerDifferential.D F (ringOfIntegers F (RatFunc F))
              (algebraMap F[X] (ringOfIntegers F (RatFunc F)) Polynomial.X)} := by
  intro δ _ b
  classical
  set θ : ringOfIntegers F (RatFunc F) :=
    algebraMap F[X] (ringOfIntegers F (RatFunc F)) Polynomial.X with hθdef
  obtain ⟨p, hp⟩ := ratFuncIntegers_algebraMap_surjective F b
  have hDb : KaehlerDifferential.D F (ringOfIntegers F (RatFunc F)) b =
      algebraMap F[X] (ringOfIntegers F (RatFunc F)) p.derivative •
        KaehlerDifferential.D F (ringOfIntegers F (RatFunc F)) θ := by
    rw [← hp]
    simpa [hθdef] using kaehler_D_algebraMap F (RatFunc F) p
  rw [hDb]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp [hθdef])))

/-- 倒数图 Kähler 零化：在 `K = F(X)` 上对任意 `δ` 成立。 -/
theorem kaehler_annihilates_ratFunc_inf :
    ∀ (δ : InfinityIntegers F (RatFunc F)),
      δ ∈ differentIdeal ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) →
      ∀ b : InfinityIntegers F (RatFunc F),
        δ • KaehlerDifferential.D F (InfinityIntegers F (RatFunc F)) b ∈
          Submodule.span (InfinityIntegers F (RatFunc F))
            {KaehlerDifferential.D F (InfinityIntegers F (RatFunc F))
              (algebraMap ↥(infinityPolynomials F (RatFunc F))
                (InfinityIntegers F (RatFunc F)) (infinityChartX F (RatFunc F)))} := by
  intro δ _ b
  classical
  set θ : InfinityIntegers F (RatFunc F) :=
    algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))
      (infinityChartX F (RatFunc F)) with hθdef
  obtain ⟨g, hg⟩ := infinityIntegers_algebraMap_surjective F b
  have hDb : KaehlerDifferential.D F (InfinityIntegers F (RatFunc F)) b =
      algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))
          (infinityChartDerivative F (RatFunc F) g) •
        KaehlerDifferential.D F (InfinityIntegers F (RatFunc F)) θ := by
    rw [← hg]
    simpa [hθdef] using kaehler_D_algebraMap_infinity F (RatFunc F) g
  rw [hDb]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp [hθdef])))

/-! ## 分歧指数在 `K = F(X)` 上为零 -/

/-- 有限分歧指数为零：单原素 `θ = X` 的极小多项式为 `T - X`，其导数为 `1`。 -/
theorem differentExponent_ratFunc_eq_zero (P : FinitePlace F (RatFunc F)) :
    differentExponent F (RatFunc F) P = 0 := by
  classical
  set θ : ringOfIntegers F (RatFunc F) :=
    algebraMap F[X] (ringOfIntegers F (RatFunc F)) Polynomial.X with hθdef
  have hmon : (Algebra.adjoin F[X] {θ} :
      Subalgebra F[X] (ringOfIntegers F (RatFunc F))) = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    intro b
    obtain ⟨p, hp⟩ := ratFuncIntegers_algebraMap_surjective F b
    refine ⟨Polynomial.C p, ?_⟩
    rw [Polynomial.aeval_C]
    exact hp
  have hmono : Algebra.adjoin F⟮X⟯ {(θ : RatFunc F)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [show x = algebraMap F⟮X⟯ (RatFunc F) x from (Algebra.algebraMap_self_apply x).symm]
    exact Subalgebra.algebraMap_mem _ x
  have h := differentExponent_eq_placeOrder_minpoly_deriv F (RatFunc F) θ hmon hmono P
  have hmin : minpoly F[X] θ = Polynomial.X - Polynomial.C (Polynomial.X : Polynomial F) := by
    rw [hθdef]
    exact minpoly.eq_X_sub_C_of_algebraMap_inj (Polynomial.X)
      (ratFuncIntegers_algebraMap_injective F)
  have hderiv : (minpoly F[X] θ).derivative = 1 := by
    rw [hmin]; simp
  rw [hderiv] at h
  have h' : (differentExponent F (RatFunc F) P : ℤ) = 0 := by
    simpa [placeOrder_one] using h
  exact_mod_cast h'

/-- 无穷远分歧指数为零：单原素 `θ = Y` 的极小多项式为 `T - Y`，其导数为 `1`。 -/
theorem infinityDifferentExponent_ratFunc_eq_zero (Q : InfinityPlace F (RatFunc F)) :
    infinityDifferentExponent F (RatFunc F) Q = 0 := by
  classical
  set θ : InfinityIntegers F (RatFunc F) :=
    algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))
      (infinityChartX F (RatFunc F)) with hθdef
  have hmon : (Algebra.adjoin ↥(infinityPolynomials F (RatFunc F)) {θ} :
      Subalgebra ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))) = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    intro b
    obtain ⟨g, hg⟩ := infinityIntegers_algebraMap_surjective F b
    refine ⟨Polynomial.C g, ?_⟩
    rw [Polynomial.aeval_C]
    exact hg
  have hmono : Algebra.adjoin ↥(infinityChartField F (RatFunc F)) {(θ : RatFunc F)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxmem : x ∈ (infinityChartField F (RatFunc F) : Set (RatFunc F)) := by
      rw [infinityChartField_ratFunc]; trivial
    rw [show x = algebraMap ↥(infinityChartField F (RatFunc F)) (RatFunc F) ⟨x, hxmem⟩ from rfl]
    exact Subalgebra.algebraMap_mem _ _
  have h :=
    infinityDifferentExponent_eq_infinityOrder_minpoly_deriv F (RatFunc F) θ hmon hmono Q
  have hmin : minpoly ↥(infinityPolynomials F (RatFunc F)) θ =
      Polynomial.X - Polynomial.C (infinityChartX F (RatFunc F)) := by
    rw [hθdef]
    exact minpoly.eq_X_sub_C_of_algebraMap_inj (infinityChartX F (RatFunc F))
      (infinityIntegers_algebraMap_injective F)
  have hderiv : (minpoly ↥(infinityPolynomials F (RatFunc F)) θ).derivative = 1 := by
    rw [hmin]; simp
  rw [hderiv] at h
  have h' : (infinityDifferentExponent F (RatFunc F) Q : ℤ) = 0 := by
    simpa [infinityOrder_one] using h
  exact_mod_cast h'

/-! ## 典范除子的具体计算 -/

/-- 在 `K = F(X)` 上有限分歧除子为零。 -/
theorem differentDivisor_ratFunc_eq_zero : differentDivisor F (RatFunc F) = 0 := by
  ext P
  rcases P with Q | Q
  · rw [differentDivisor_inl]
    simp [differentExponent_ratFunc_eq_zero]
  · rw [differentDivisor_inr]
    simp

/-- 在 `K = F(X)` 上锐无穷远修正除子只有 `P∞` 处的值 `−2`。 -/
theorem infinityEinftySharp_ratFunc :
    infinityEinftySharp F (RatFunc F) = Finsupp.single (infinityPlace F) (-2) := by
  classical
  ext Q
  rw [infinityEinftySharp_apply]
  split_ifs with hP
  · have hQ : Q = infinityPlace F := eq_infinityPlace_of_mem_primesOver hP
    subst hQ
    rw [infinityDifferentExponent_ratFunc_eq_zero,
      show infinityOrder F (RatFunc F) (infinityPlace F)
          (functionFieldXInv F (RatFunc F)) = 1 by
        rw [← infinityCoord_eq]
        exact infinityOrder_infinityPlace_infinityCoord F,
      Finsupp.single_eq_same]
    norm_num
  · rw [Finsupp.single_eq_of_ne (by
      intro hQ
      apply hP
      rw [hQ]
      exact infinityPlace_mem_primesOver (F := F))]

/-- 典范次数条件：`deg(𝔇 + E∞) = −2`。 -/
theorem fullDivisorDegree_different_add_infinitySharp_ratFunc :
    fullDivisorDegree F (RatFunc F) (differentDivisor F (RatFunc F) +
        (infinityEinftySharp F (RatFunc F)).embDomain Function.Embedding.inr) =
      2 * (0 : ℤ) - 2 := by
  rw [differentDivisor_ratFunc_eq_zero, infinityEinftySharp_ratFunc, Finsupp.embDomain_single,
    zero_add, fullDivisorDegree, Finsupp.sum_single_index (by ring)]
  change -2 * (placeDegreeFull F (RatFunc F) (Sum.inr (infinityPlace F)) : ℤ) = 2 * 0 - 2
  rw [placeDegreeFull_inr, infinityDegree_infinityPlace]
  ring

/-! ## 端到端回归 -/

/-- **Kähler 化归管线在 `K = F(X)` 上的端到端回归**：与已有 `mason_ratFunc` 结论一致。 -/
theorem mason_classical_ratFunc {a b c W : RatFunc F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * ratFuncDerivative (F := F) a - a * ratFuncDerivative (F := F) c)
    (hW0 : W ≠ 0) :
    2 ≤ minOrderDegree F (RatFunc F) a b c + spreadSupportDegree F (RatFunc F) a b c := by
  have hmain := mason_classical_of_kaehler_annihilates_both (F := F) (K := RatFunc F)
    (ratFuncDerivative (F := F)) (ratFuncDerivative_isDerivation F)
    (ratFuncDerivative_algebraMap F)
    (kaehler_annihilates_ratFunc_fin F) (kaehler_annihilates_ratFunc_inf F)
    ha hb hc hab hW hW0 0 (fullDivisorDegree_different_add_infinitySharp_ratFunc F)
  simpa using hmain

end

end FormalDerivative
