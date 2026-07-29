import FormalDerivative.Algebra.FunctionFieldCanonicalAssembly

/-!
# 极点度数的共享除子基础设施

专题无关的两图函数域机制：真实除子的 `1`/幂/负元公式、除子负极部与
通常极点次数。`formal-derivative-fermat-theorem` 与
`formal-derivative-szpiro-theorem` 都依赖本文件，不在各自包内重复定义。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

/-- `1` 的真实除子为零。无穷远图只保留 `X = ∞` 上方的位置，
因此这里直接使用无穷远部分除子的零化定理。 -/
@[simp]
theorem trueDivisorFinsupp_one : trueDivisorFinsupp F K (1 : K) = 0 := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp [trueDivisorFinsupp_inl, principalDivisor_one]
  · simp [trueDivisorFinsupp_inr, infinityPartFinsupp_one]

/-- 真实除子对幂的公式。 -/
theorem trueDivisorFinsupp_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    trueDivisorFinsupp F K (x ^ n) = n • trueDivisorFinsupp F K x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, trueDivisorFinsupp_mul F K (pow_ne_zero n hx) hx, ih,
        succ_nsmul]

/-- 负元的真实除子不变，因为所有位置阶在负元下不变。 -/
theorem trueDivisorFinsupp_neg {x : K} (hx : x ≠ 0) :
    trueDivisorFinsupp F K (-x) = trueDivisorFinsupp F K x := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp only [trueDivisorFinsupp_inl]
    rw [principalDivisor_eq_placeOrder F K P (neg_ne_zero.mpr hx),
      principalDivisor_eq_placeOrder F K P hx, placeOrder_neg]
  · simp only [trueDivisorFinsupp_inr, infinityPartFinsupp_apply]
    split_ifs with hmem
    · rw [infinityPrincipalDivisor_eq_infinityOrder F K P (neg_ne_zero.mpr hx),
        infinityPrincipalDivisor_eq_infinityOrder F K P hx, infinityOrder_neg]
    · rfl

/-- 除子的负极部：逐点 `max 0 (-D P)`。 -/
def divisorNegPart (D : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => max 0 (-D P)) (by
    refine Set.Finite.subset D.support.finite_toSet ?_
    intro P hP
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hD
    apply hP
    simp [hD])

@[simp]
theorem divisorNegPart_apply (D : Place F K →₀ ℤ) (P : Place F K) :
    divisorNegPart F K D P = max 0 (-D P) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 通常的真实极点次数：`u` 的真实除子负极部的加权次数。 -/
def poleDegree (u : K) : ℤ :=
  fullDivisorDegree F K (divisorNegPart F K (trueDivisorFinsupp F K u))

end

end FormalDerivative
