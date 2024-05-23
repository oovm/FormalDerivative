import FormalDerivativeParity.Families.Finite

/-!
# 局部整除观测

一次筛法型观测只记录有限多个小素数在坐标上的整除标志。
本模块把这类观测写成素数的有限集合 `P` 与“`P` 中哪些素数整除 `n`”的
有限集合。它不记录因子次数，也不记录次数奇偶。
-/

namespace FormalDerivativeParity

/-- 观测到的整除素因子：`P` 中整除 `n` 的素数。 -/
def localDivisors (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter fun p => p ∣ n

/-- 一个配对在观测 `P` 下的数据：两端的局部整除素因子集合。 -/
def observation (P : Finset ℕ) (x : ℕ × ℕ) : Finset ℕ × Finset ℕ :=
  (localDivisors P x.1, localDivisors P x.2)

/-- 两个配对在观测 `P` 下不可区分。 -/
def Indistinguishable (P : Finset ℕ) (x y : ℕ × ℕ) : Prop :=
  observation P x = observation P y

/-- 观测不可区分，则任何只依赖该观测的判别函数取值相同。 -/
theorem observation_agrees {α : Type*} {P : Finset ℕ} {x y : ℕ × ℕ}
    (h : Indistinguishable P x y) (f : Finset ℕ × Finset ℕ → α) :
    f (observation P x) = f (observation P y) := by
  rw [h]

end FormalDerivativeParity
