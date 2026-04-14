import FormalDerivative.Algebra.FunctionFieldDifferentDiscriminantBridge

/-!
# 分歧除子的位置和表示与全局局部界

`differentDivisor F K : Place F K →₀ ℤ` 在无穷远位置恒为零（`differentDivisor_inr`），
本文件把它写成有限图上 `differentExponent` 的嵌入，从而把 `fullDivisorDegree`
化成有限位置的加权和：

`fullDivisorDegree (differentDivisor) = ∑ P, v_P(𝔇) · placeDegree P`。

再与 T32（`FunctionFieldDifferentDiscriminantBridge`）的局部界
`v_P(𝔇) ≤ e_P · v_p((discA))` 逐位置相乘并求和，得到全局形式

`deg 𝔇 ≤ ∑ P, placeDegree P · e_P · v_p((discA))`。

这是用户方案中「迹配对行列式 ↔ different 次数」第一座桥的全局装配接口；
把右侧进一步化成 `r · natDegree(discA)` 需要剩余域塔公式、
`∑_{P|p} e_P f_P = r` 与 `natDegree(discA)` 的因子分解公式（后续块）。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 分歧重数的有限支撑函数 -/

/-- 有限图上分歧重数组成的整系数有限支撑函数。 -/
noncomputable def differentExponentFinsupp : FinitePlace F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => (differentExponent F K P : ℤ)) (by
    have hfin : {Q : FinitePlace F K | differentExponent F K Q ≠ 0}.Finite := by
      refine Set.Finite.subset (Ideal.finite_factors (differentIdeal_ne_bot' F K)) ?_
      intro Q hQ
      exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
    refine Set.Finite.subset hfin ?_
    intro Q hQ
    exact fun h => hQ (by simp [h]))

@[simp]
theorem differentExponentFinsupp_apply (P : FinitePlace F K) :
    differentExponentFinsupp F K P = (differentExponent F K P : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 分歧除子等于有限图重数函数沿 `Sum.inl` 的嵌入。 -/
theorem differentDivisor_eq_embDomain :
    differentDivisor F K =
      (differentExponentFinsupp F K).embDomain Function.Embedding.inl := by
  ext P
  rcases P with Q | Q
  · rw [differentDivisor_inl]
    change (differentExponent F K Q : ℤ) =
      (differentExponentFinsupp F K).embDomain Function.Embedding.inl
        (Function.Embedding.inl Q)
    rw [Finsupp.embDomain_apply_self]
    exact (differentExponentFinsupp_apply F K Q).symm
  · rw [differentDivisor_inr]
    symm
    refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨Q', hQ'⟩
    exact Sum.inr_ne_inl hQ'.symm

/-- **分歧除子次数 = 有限位置的加权和**。 -/
theorem fullDivisorDegree_differentDivisor_eq :
    fullDivisorDegree F K (differentDivisor F K) =
      (differentExponentFinsupp F K).sum
        (fun P c => c * (placeDegree F K P : ℤ)) := by
  rw [differentDivisor_eq_embDomain, fullDivisorDegree, Finsupp.sum_embDomain]
  rfl

/-! ## 全局局部界 -/

/-- **分歧除子次数的全局上界**：逐位置使用 T32 的
`v_P(𝔇) ≤ e_P · v_p((discA))` 后求和。 -/
theorem fullDivisorDegree_differentDivisor_le
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    fullDivisorDegree F K (differentDivisor F K) ≤
      (differentExponentFinsupp F K).sum (fun P _ =>
        (placeDegree F K P : ℤ) *
          ((ramificationIndex F K P : ℤ) *
            (multiplicity (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))
              (Ideal.span {discA F K ι b}) : ℤ))) := by
  rw [fullDivisorDegree_differentDivisor_eq]
  refine Finsupp.sum_le_sum ?_
  intro P _
  have hloc := differentExponent_le_ramificationIndex_mul_multiplicity_discA F K ι b P
  have hloc' : (differentExponent F K P : ℤ) ≤
      (ramificationIndex F K P : ℤ) *
        (multiplicity (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))
          (Ideal.span {discA F K ι b}) : ℤ) := by
    exact_mod_cast hloc
  have hdeg : (0 : ℤ) ≤ (placeDegree F K P : ℤ) := by
    have := Nat.zero_le (placeDegree F K P)
    exact_mod_cast this
  calc (differentExponent F K P : ℤ) * (placeDegree F K P : ℤ)
      ≤ ((ramificationIndex F K P : ℤ) *
          (multiplicity (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))
            (Ideal.span {discA F K ι b}) : ℤ)) * (placeDegree F K P : ℤ) :=
        mul_le_mul_of_nonneg_right hloc' hdeg
    _ = (placeDegree F K P : ℤ) *
          ((ramificationIndex F K P : ℤ) *
            (multiplicity (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))
              (Ideal.span {discA F K ι b}) : ℤ)) := by ring

end

end FormalDerivative
