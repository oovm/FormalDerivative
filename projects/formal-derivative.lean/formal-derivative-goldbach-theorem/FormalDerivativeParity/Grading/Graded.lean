import FormalDerivative.Algebra.MonoidAlgebra

/-!
# 因子分级与奇偶投影

一个乘法幺半群只要带有按重数计的因子个数 `Ω`，就可以抽象成 `FactorGrading`：
`grade` 在乘法上加性，单位取 `0`。

`lambda = (-1) ^ grade` 只读出分级的奇偶。于是任何只依赖 `lambda` 的观测
都无法区分次数 `1` 与次数 `3`：这是分级被投影后丢失信息的代数事实，
与具体是整数还是首一多项式无关。它本身不是筛法意义上的奇偶屏障；
后者还需要样本族、可用整除统计与误差界。
-/

namespace FormalDerivativeParity

open FormalDerivative

/-- 按重数计因子个数的分级接口。 -/
structure FactorGrading (M : Type*) [CommMonoid M] where
  /-- 因子次数。 -/
  grade : M → ℕ
  grade_one : grade 1 = 0
  grade_mul : ∀ a b : M, grade (a * b) = grade a + grade b

namespace FactorGrading

variable {M : Type*} [CommMonoid M] (G : FactorGrading M)

/-- Liouville 符号：只读出分级的奇偶。 -/
def lambda (x : M) : ℤ := (-1 : ℤ) ^ G.grade x

/-- 素对象：分级恰为 `1`。 -/
def primeLike (x : M) : Prop := G.grade x = 1

/-- 符号在乘法上乘性。 -/
theorem lambda_mul (a b : M) :
    G.lambda (a * b) = G.lambda a * G.lambda b := by
  unfold lambda
  rw [G.grade_mul, pow_add]

/-- 符号只取 `±1`。 -/
theorem lambda_eq_one_or_neg_one (x : M) :
    G.lambda x = 1 ∨ G.lambda x = -1 := by
  unfold lambda
  exact neg_one_pow_eq_or ℤ (G.grade x)

/-- 分级的奇偶相同，则符号相同。 -/
theorem lambda_eq_of_grade_mod_two_eq {a b : M}
    (h : G.grade a % 2 = G.grade b % 2) : G.lambda a = G.lambda b := by
  have hmod : ∀ n : ℕ, (-1 : ℤ) ^ n = (-1) ^ (n % 2) := by
    intro n
    rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
  unfold lambda
  rw [hmod (G.grade a), hmod (G.grade b), h]

/-- 次数相差 `2` 时符号相同：投影丢失了具体次数。 -/
theorem lambda_eq_of_grade_add_two {a b : M} (h : G.grade b = G.grade a + 2) :
    G.lambda a = G.lambda b := by
  unfold lambda
  rw [h, pow_add]
  norm_num

/-- 次数 `1` 与次数 `3` 的符号相同，但素对象判定不同。 -/
theorem primeLike_not_determined_by_lambda {a b : M}
    (ha : G.grade a = 1) (hb : G.grade b = 3) :
    G.primeLike a ∧ ¬ G.primeLike b ∧ G.lambda a = G.lambda b := by
  refine ⟨ha, ?_, ?_⟩
  · simp [primeLike, hb]
  · simp [lambda, ha, hb]

/-- 按分级加权的 Euler 导子：`E [x] = grade x • [x]`。 -/
noncomputable def euler (R : Type*) [CommSemiring R] : WeightedEnd R M :=
  weightedDerivation fun m => (G.grade m : R)

/-- Euler 导子满足 Leibniz 律。 -/
theorem euler_leibniz (R : Type*) [CommSemiring R]
    (f g : MonoidAlgebra R M) :
    G.euler R (f * g) = G.euler R f * g + f * G.euler R g :=
  weightedDerivation_leibniz (fun m => (G.grade m : R))
    (fun a b => by rw [G.grade_mul]; push_cast; rfl) f g

/-- Euler 导子在单个乘法符号上的取值。 -/
@[simp]
theorem euler_single (R : Type*) [CommSemiring R] (x : M) (r : R) :
    G.euler R (MonoidAlgebra.single x r) =
      MonoidAlgebra.single x (r * (G.grade x : R)) :=
  weightedDerivation_single (fun m => (G.grade m : R)) x r

end FactorGrading

end FormalDerivativeParity
