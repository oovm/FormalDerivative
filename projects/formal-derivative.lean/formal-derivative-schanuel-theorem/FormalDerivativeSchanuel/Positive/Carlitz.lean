import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Carlitz 模与 Carlitz 指数（25 号 · 第 2 步·定义层）

Carlitz 模取 `C_θ(X) = θX + X^q` 归一化（本文件先做 `q = 2`，验收推广到所有素数幂）。
Carlitz 指数为形式幂级数 `exp_C(z) = Σ_i z^{2^i} / D_i`，分母递归

```
D_0 = 1,  D_{n+1} = (θ^{2^{n+1}} − θ) · D_n²
```

它编码了 `C_θ` 的相容性 `exp_C(θz) = θ·exp_C(z) + exp_C(z)²` 的全部系数内容：
`2^m + 2^m = 2^{m+1}` 给出平方层的对角贡献，递归式给出逐层匹配。
本块交付定义、分母非零、系数刻画与一次项为 `z`；
函数方程与 Ω 构造在后续逻辑块。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Carlitz

variable {K : Type*} [Field K] [CharP K 2]

/-- Carlitz 分母：`D_0 = 1`，`D_{n+1} = (θ^{2^{n+1}} − θ) · D_n²`。 -/
noncomputable def carlitzD (θ : K) : ℕ → K
  | 0 => 1
  | n + 1 => (θ ^ 2 ^ (n + 1) - θ) * carlitzD θ n ^ 2

@[simp]
theorem carlitzD_zero (θ : K) : carlitzD θ 0 = 1 := rfl

theorem carlitzD_succ (θ : K) (n : ℕ) :
    carlitzD θ (n + 1) = (θ ^ 2 ^ (n + 1) - θ) * carlitzD θ n ^ 2 := rfl

/-- 分母非零：若 `θ^{2^m} ≠ θ`（`m ≥ 1`），则所有 `D_n ≠ 0`。 -/
theorem carlitzD_ne_zero (θ : K) (hD : ∀ m, 1 ≤ m → θ ^ 2 ^ m ≠ θ) (n : ℕ) :
    carlitzD θ n ≠ 0 := by
  induction n with
  | zero => simp [carlitzD]
  | succ n ih =>
      rw [carlitzD_succ]
      refine mul_ne_zero (sub_ne_zero.mpr (hD (n + 1) (by omega))) (pow_ne_zero 2 ih)

/-- Carlitz 指数：`exp_C(z) = Σ_i z^{2^i} / D_i` 作为形式幂级数。 -/
noncomputable def expCarlitz (θ : K) : PowerSeries K :=
  by
  classical
  exact PowerSeries.mk fun n =>
    if h : ∃ i, n = 2 ^ i then (carlitzD θ (Nat.log 2 n))⁻¹ else 0

/-- `exp_C` 在 `2^i` 次项的系数为 `D_i⁻¹`。 -/
theorem coeff_expCarlitz_pow (θ : K) (i : ℕ) :
    PowerSeries.coeff (2 ^ i) (expCarlitz θ) = (carlitzD θ i)⁻¹ := by
  classical
  rw [expCarlitz, PowerSeries.coeff_mk, dif_pos ⟨i, rfl⟩, Nat.log_pow (by norm_num : 1 < 2) i]

/-- `exp_C` 在非 `2` 的幂次项系数为零。 -/
theorem coeff_expCarlitz_not_pow (θ : K) (n : ℕ) (hn : ∀ i, n ≠ 2 ^ i) :
    PowerSeries.coeff n (expCarlitz θ) = 0 := by
  rw [expCarlitz, PowerSeries.coeff_mk, dif_neg (fun ⟨i, hi⟩ => hn i hi)]

/-- 一次项系数为 `1`：`exp_C` 满足归一化 `z` 的线性项。 -/
theorem coeff_expCarlitz_one (θ : K) : PowerSeries.coeff 1 (expCarlitz θ) = 1 := by
  show PowerSeries.coeff (2 ^ 0) (expCarlitz θ) = 1
  rw [coeff_expCarlitz_pow θ 0, carlitzD_zero, inv_one]

end Carlitz
end Positive
end FormalDerivativeSchanuel
