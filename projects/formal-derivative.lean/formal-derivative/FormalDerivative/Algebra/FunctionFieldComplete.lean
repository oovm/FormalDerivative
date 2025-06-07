import FormalDerivative.Algebra.FunctionFieldInfinityDegree

/-!
# 完整位置集与全除子次数

函数域 `K/F` 的位置由两部分组成：

* 有限位置：`F[X]` 在 `K` 中的整闭包 `O_K` 的 height-one 素理想；
* 无穷远位置：倒数图 `F[X⁻¹]` 的整数环的 height-one 素理想。

本文件把两者合并为 `Place F K`，并定义完整的主除子与次数。乘积公式
（主除子的全次数为零）将在后续文件用范数公式证明。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 函数域的完整位置集：有限位置与无穷远位置的无交并。 -/
abbrev Place : Type _ := FinitePlace F K ⊕ InfinityPlace F K

/-- 完整位置处的阶。 -/
noncomputable def placeOrderFull (P : Place F K) (x : K) : ℤ :=
  match P with
  | Sum.inl P => placeOrder F K P x
  | Sum.inr P => infinityOrder F K P x

/-- 完整位置的剩余次数。 -/
noncomputable def placeDegreeFull (P : Place F K) : ℕ :=
  match P with
  | Sum.inl P => placeDegree F K P
  | Sum.inr P => infinityDegree F K P

@[simp]
theorem placeOrderFull_inl (P : FinitePlace F K) (x : K) :
    placeOrderFull F K (Sum.inl P) x = placeOrder F K P x := rfl

@[simp]
theorem placeOrderFull_inr (P : InfinityPlace F K) (x : K) :
    placeOrderFull F K (Sum.inr P) x = infinityOrder F K P x := rfl

@[simp]
theorem placeDegreeFull_inl (P : FinitePlace F K) :
    placeDegreeFull F K (Sum.inl P) = placeDegree F K P := rfl

@[simp]
theorem placeDegreeFull_inr (P : InfinityPlace F K) :
    placeDegreeFull F K (Sum.inr P) = infinityDegree F K P := rfl

/-- 完整主除子：有限部分与无穷远部分的无交并。 -/
noncomputable def fullPrincipalDivisorFinsupp (x : K) : Place F K →₀ ℤ :=
  (principalDivisorFinsupp F K x).embDomain Function.Embedding.inl +
    (infinityPrincipalDivisorFinsupp F K x).embDomain Function.Embedding.inr

@[simp]
theorem fullPrincipalDivisorFinsupp_inl (x : K) (P : FinitePlace F K) :
    fullPrincipalDivisorFinsupp F K x (Sum.inl P) = principalDivisor F K x P := by
  simp [fullPrincipalDivisorFinsupp]

@[simp]
theorem fullPrincipalDivisorFinsupp_inr (x : K) (P : InfinityPlace F K) :
    fullPrincipalDivisorFinsupp F K x (Sum.inr P) = infinityPrincipalDivisor F K x P := by
  simp [fullPrincipalDivisorFinsupp]

/-- 完整除子的次数：系数乘以位置剩余次数后求和。 -/
noncomputable def fullDivisorDegree (D : Place F K →₀ ℤ) : ℤ :=
  D.sum fun P n => n * (placeDegreeFull F K P : ℤ)

@[simp]
theorem fullDivisorDegree_zero : fullDivisorDegree F K 0 = 0 := by
  simp [fullDivisorDegree]

/-- 完整除子次数对加法可加。 -/
theorem fullDivisorDegree_add (D E : Place F K →₀ ℤ) :
    fullDivisorDegree F K (D + E) =
      fullDivisorDegree F K D + fullDivisorDegree F K E := by
  simp only [fullDivisorDegree]
  rw [Finsupp.sum_add_index']
  · intro P; simp
  · intro P a b; ring

/-- 完整主除子的次数。 -/
noncomputable def fullPrincipalDivisorDegree (x : K) : ℤ :=
  fullDivisorDegree F K (fullPrincipalDivisorFinsupp F K x)

/-- 全次数分解为有限部分与无穷远部分。 -/
theorem fullPrincipalDivisorDegree_eq (x : K) :
    fullPrincipalDivisorDegree F K x =
      principalDivisorDegree F K x + infinityPrincipalDivisorDegree F K x := by
  rw [fullPrincipalDivisorDegree, fullPrincipalDivisorFinsupp, fullDivisorDegree,
    Finsupp.sum_add_index']
  · rw [Finsupp.sum_embDomain, Finsupp.sum_embDomain]
    rfl
  · intro P; simp
  · intro P a b; ring

/-- 完整主除子次数对乘法可加。 -/
theorem fullPrincipalDivisorDegree_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    fullPrincipalDivisorDegree F K (x * y) =
      fullPrincipalDivisorDegree F K x + fullPrincipalDivisorDegree F K y := by
  rw [fullPrincipalDivisorDegree_eq, fullPrincipalDivisorDegree_eq,
    fullPrincipalDivisorDegree_eq, principalDivisorDegree_mul F K hx hy,
    infinityPrincipalDivisorDegree_mul F K hx hy]
  ring

/-- 完整主除子次数对逆取负。 -/
theorem fullPrincipalDivisorDegree_inv (x : K) :
    fullPrincipalDivisorDegree F K x⁻¹ = -fullPrincipalDivisorDegree F K x := by
  rw [fullPrincipalDivisorDegree_eq, fullPrincipalDivisorDegree_eq,
    principalDivisorDegree_inv F K x, infinityPrincipalDivisorDegree_inv F K x]
  ring

/-- 标准坐标 `X` 的完整主除子次数为零。

这是乘积公式在 `x = X` 处的完整形式：有限零点次数 `[K : F(X)]` 与
无穷远极点次数 `-[K : F(X)]` 相消。 -/
theorem fullPrincipalDivisorDegree_functionFieldX :
    fullPrincipalDivisorDegree F K (functionFieldX F K) = 0 := by
  rw [fullPrincipalDivisorDegree_eq, principalDivisorDegree_functionFieldX,
    infinityPrincipalDivisorDegree_functionFieldX_eq]
  ring

end FormalDerivative
