import FormalDerivativeParity

/-!
# 小窗口核对

打印固定和、固定差与多坐标样本的可手算计数，并核对两个观测反例。
-/

open FormalDerivativeParity

-- 偶数 N = 4, 6, …, 30 的有序素数分拆个数
#eval (List.range 14).map fun k =>
  let N := 2 * (k + 2)
  (N, (goldbachSample N).targetMass)

-- 上界 X = 1, 2, …, 30 内的孪生素数对个数
#eval (List.range 30).map fun k =>
  let X := k + 1
  (X, (twinSample X).targetMass)

-- 只观察 2、3、5 时，两对配对的局部整除集合都为空
#eval (localDivisors {2, 3, 5} 47, localDivisors {2, 3, 5} 49,
  localDivisors {2, 3, 5} 59, localDivisors {2, 3, 5} 61)

-- 相应的因子次数：左对是 (1, 2)，右对是 (1, 1)
#eval (omega 47, omega 49, omega 59, omega 61)

-- 符号投影相同、目标系数不同
#eval (signedPairMass (Sample.pairSingleton 2 3),
  signedPairMass (Sample.pairSingleton 4 9),
  (Sample.pairSingleton 2 3).targetMass,
  (Sample.pairSingleton 4 9).targetMass)

-- 偏移组 {0, 2, 4} 在 X = 10 时只剩 (3, 5, 7)
#eval (tupleSample 3 offset024 10).targetMass

-- 多项式侧：判别式观测分开 `T ^ 2 + 2` 与 `T ^ 2 + 1`
example : omegaPoly fIrr = 1 := omega_fIrr
example : omegaPoly fRed = 2 := omega_fRed
example : Polynomial.discr fIrr = 2 := discr_fIrr
example : Polynomial.discr fRed = 1 := discr_fRed
example : lambdaPoly fIrr = lambdaPoly fTriple := by
  rw [lambda_fIrr, lambda_fTriple]
