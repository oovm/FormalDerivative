import FormalDerivativeRiemann.KummerNormGen

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的 `m` 列权重与循环卷积（逻辑块 S60）

把 `u=Σ_{j<m} A_j(X)y^j` 的第 `j` 列权重记为 `j·d+m·deg A_j`。
乘法中 `y^m=D`，所以下标按模 `m` 循环；若 `i+j≥m`，对应的底多项式
额外乘入 `D`，其 `d` 恰好补上指数从 `i+j` 降到 `i+j−m` 所损失的权重。

本文件只证明这套记账的核心恒等式与次数估计，不声称已经证明
一般 `m` 的范数非零或 Bombieri–Stepanov 界。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- 第 `j` 列在无穷远处的权重。 -/
def kummerWeight (d m j : ℕ) (A : F[X]) : ℕ :=
  j * d + m * A.natDegree

/-- 用次数预算 `a` 表示的第 `j` 列权重。 -/
def kummerWeightBound (d m j a : ℕ) : ℕ :=
  j * d + m * a

/-- 两个列指标的循环乘积下标。 -/
def kummerMulIdx (m i j : ℕ) : ℕ := (i + j) % m

/-- 循环卷积中由 `y^m=D` 产生的 `D` 的幂次。 -/
def kummerDPow (m i j : ℕ) : ℕ := (i + j) / m

/-- 未跨 `m` 时的下标与 `D` 幂次。 -/
theorem kummerDPow_eq_zero {m i j : ℕ} (hij : i + j < m) :
    kummerDPow m i j = 0 := by
  exact Nat.div_eq_of_lt hij

/-- 跨一次 `m` 时的 `D` 幂次（要求 `i+j<2m`，由 `i,j<m` 自动成立）。 -/
theorem kummerDPow_eq_one {m i j : ℕ} (hm : 0 < m) (hij : i + j < 2 * m)
    (hwrap : m ≤ i + j) : kummerDPow m i j = 1 := by
  exact Nat.div_eq_of_lt_le (by simpa using hwrap) hij

/-- **卷积项的统一次数上界**：若 `deg A≤a`、`deg B≤b`，则
`D^k A B` 的次数不超过 `k·d+a+b`。 -/
theorem natDegree_Dpow_mul_mul_le {d k a b : ℕ} {D A B : F[X]}
    (hD : D.natDegree ≤ d) (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    ((D ^ k * A * B).natDegree) ≤ k * d + a + b := by
  calc
    (D ^ k * A * B).natDegree ≤ (D ^ k).natDegree + A.natDegree + B.natDegree := by
      have h1 := Polynomial.natDegree_mul_le (p := D ^ k * A) (q := B)
      have h2 := Polynomial.natDegree_mul_le (p := D ^ k) (q := A)
      omega
    _ ≤ k * d + a + b := by
      have hk : (D ^ k).natDegree ≤ k * d :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hD)
      omega

/-- **列权重的次可加性**：`D^kAB` 的权重不超过两因子权重之和，
其中 `k=(i+j)/m`、输出列 `r=(i+j)%m`。 -/
theorem kummerWeight_conv_le {m d i j a b : ℕ} {D A B : F[X]}
    (hD : D.natDegree ≤ d) (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    kummerWeight d m ((i + j) % m) (D ^ kummerDPow m i j * A * B)
      ≤ kummerWeightBound d m i a + kummerWeightBound d m j b := by
  have hdeg := natDegree_Dpow_mul_mul_le (d := d) (k := kummerDPow m i j)
    (a := a) (b := b) hD hA hB
  have hdiv := Nat.div_add_mod (i + j) m
  unfold kummerWeight kummerDPow
  calc
    (i + j) % m * d + m * (D ^ ((i + j) / m) * A * B).natDegree
        ≤ (i + j) % m * d + m * (((i + j) / m) * d + a + b) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left m hdeg) _
    _ = ((i + j) % m + m * ((i + j) / m)) * d + m * (a + b) := by ring
    _ = (i + j) * d + m * (a + b) := by
      have hsum : (i + j) % m + m * ((i + j) / m) = i + j := by
        rw [add_comm]
        exact hdiv
      rw [hsum]
    _ = kummerWeightBound d m i a + kummerWeightBound d m j b := by
      unfold kummerWeightBound
      ring

end Kummer
end FormalDerivativeRiemann
