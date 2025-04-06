import FormalDerivativeRiemann.FunctionFieldRH
import Mathlib.FieldTheory.Finite.Extension

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 扩域曲线点数与二次特征根

把 `FiniteField.Extension k p r`（`#k = q` 的 `r` 次扩域）作为 `F_{q^r}` 的具体实现，
定义曲线 `y² = x(x−1)(x−2)` 的**射影点数**

`N_r = #C(F_{q^r}) = N_aff(F_{q^r}) + 1`，

并证明闭式

`N_r = q^r + 1 − (ρ^r + ρ̄^r)`，

其中 `ρ, ρ̄` 是 `1 + S_q u + q u²` 的两根（`ρ + ρ̄ = −S_q`，`ρρ̄ = q`）。
这里 `+1` 是射影闭包 `y²z = x(x−z)(x−2z)` 在 `z = 0` 处的唯一无穷远点。

这些点数是函数域 ζ 函数 `Z_C(u) = exp(Σ_{r≥1} N_r u^r/r)` 的输入；下一文件
`FunctionFieldZeta` 证明它与 `L_Q(u)/((1−u)(1−qu))` 相等。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

section ExtensionPointCount

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- 曲线 `y² = x(x−1)(x−2)` 在扩域 `F_{q^r}` 上的**射影**点数：
仿射点数加唯一无穷远点。`r = 0` 的值不参与 ζ 级数，约定为 `1`。 -/
noncomputable def Nproj (r : ℕ) : ℕ :=
  if h : r = 0 then 1 else
    haveI : NeZero r := ⟨h⟩
    letI : Fintype (FiniteField.Extension k p r) := Fintype.ofFinite _
    letI : DecidableEq (FiniteField.Extension k p r) := Classical.decEq _
    NaffM (FiniteField.Extension k p r) + 1

/-- 扩域点数闭式（BQ 形式）：`N_r = q^r + 1 + B_r`。 -/
theorem Nproj_eq (r : ℕ) (hr : 1 ≤ r) (h2 : ringChar k ≠ 2) :
    (Nproj (k := k) p r : ℂ)
      = (Fintype.card k : ℂ) ^ r + 1 + BQ (chiQC k) r := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  haveI : NeZero r := ⟨hr0⟩
  letI : Fintype (FiniteField.Extension k p r) := Fintype.ofFinite _
  letI : DecidableEq (FiniteField.Extension k p r) := Classical.decEq _
  have hcard : Fintype.card (FiniteField.Extension k p r) = Fintype.card k ^ r := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have h := NaffM_eq_card_add_BQ (k := k) (K := FiniteField.Extension k p r)
    r hr h2 hcard
  simp only [Nproj, dif_neg hr0]
  push_cast
  rw [h, hcard]
  push_cast
  ring

end ExtensionPointCount

/-! ## 二次特征根 -/

section Roots

variable (k : Type*) [Field k] [Fintype k] [DecidableEq k]

/-- `u² + S_q u + q = 0` 的一个复根：
`ρ = (−S_q + i√(4q − S_q²))/2`。判别式非正由 `Sq_sq_le` 保证。 -/
noncomputable def rhoC : ℂ :=
  (-(Sq k : ℂ)
    + Complex.I * ((Real.sqrt (4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2) : ℝ) : ℂ)) / 2

/-- 另一个根 `ρ̄ = −S_q − ρ`。 -/
noncomputable def rho2C : ℂ :=
  -(Sq k : ℂ) - rhoC k

/-- `ρ` 是 `u² + S_q u + q` 的根。 -/
theorem rhoC_root (h2 : ringChar k ≠ 2) :
    rhoC k ^ 2 + (Sq k : ℂ) * rhoC k + (Fintype.card k : ℂ) = 0 := by
  have hle : (Sq k : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    have h := Sq_sq_le (F := k) h2
    exact_mod_cast h
  have hd : 0 ≤ 4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2 := by linarith
  set d : ℂ := ((Real.sqrt (4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2) : ℝ) : ℂ) with hddef
  have hd2 : d ^ 2 = ((4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hddef, ← Complex.ofReal_pow, Real.sq_sqrt hd]
  have hI2 : (Complex.I * d) ^ 2 = -d ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  have hx2 : (-(Sq k : ℂ) + Complex.I * d) ^ 2
      = (Sq k : ℂ) ^ 2 - 2 * (Sq k : ℂ) * (Complex.I * d) - d ^ 2 := by
    calc (-(Sq k : ℂ) + Complex.I * d) ^ 2
        = (Sq k : ℂ) ^ 2 - 2 * (Sq k : ℂ) * (Complex.I * d)
            + (Complex.I * d) ^ 2 := by ring
      _ = (Sq k : ℂ) ^ 2 - 2 * (Sq k : ℂ) * (Complex.I * d) - d ^ 2 := by
        rw [hI2]
        ring
  have hkey : (-(Sq k : ℂ) + Complex.I * d) ^ 2
      + (Sq k : ℂ) * 2 * (-(Sq k : ℂ) + Complex.I * d)
      + 4 * (Fintype.card k : ℂ) = 0 := by
    rw [hx2, hd2]
    push_cast
    ring
  have hrho : rhoC k = (-(Sq k : ℂ) + Complex.I * d) / 2 := by
    rw [rhoC, hddef]
  rw [hrho]
  field_simp
  linear_combination hkey

/-- 两根之和：`ρ + ρ̄ = −S_q`。 -/
theorem rhoC_add_rho2C : rhoC k + rho2C k = -(Sq k : ℂ) := by
  rw [rho2C]
  ring

/-- 两根之积：`ρ · ρ̄ = q`。 -/
theorem rhoC_mul_rho2C (h2 : ringChar k ≠ 2) :
    rhoC k * rho2C k = (Fintype.card k : ℂ) := by
  have h := rhoC_root k h2
  rw [rho2C]
  linear_combination -h

/-- 导数系数用二次根表示：`B_j = −(ρ^j + ρ̄^j)`。 -/
theorem BQ_eq_rhoC (h2 : ringChar k ≠ 2) (j : ℕ) (hj : 1 ≤ j) :
    BQ (chiQC k) j = -(rhoC k ^ j + rho2C k ^ j) := by
  have h := BQ_closed_form (k := k) h2 (ρ := rhoC k) (rhoC_root k h2) j hj
  rw [h]
  rfl

/-- 扩域点数闭式（根形式）：
`N_r = q^r + 1 − (ρ^r + ρ̄^r)`。 -/
theorem Nproj_eq_rhoC (p : ℕ) [Fact p.Prime] [CharP k p]
    (r : ℕ) (hr : 1 ≤ r) (h2 : ringChar k ≠ 2) :
    (Nproj (k := k) p r : ℂ)
      = (Fintype.card k : ℂ) ^ r + 1 - (rhoC k ^ r + rho2C k ^ r) := by
  rw [Nproj_eq (k := k) p r hr h2, BQ_eq_rhoC k h2 r hr]
  ring

end Roots

/-! ## 点数与扩域模型无关 -/

section ModelIndependence

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **点数与扩域模型无关**：任何 `#K = q^r` 的有限扩域 `K/k`，其射影点数
（仿射点数加唯一无穷远点）都等于 `Nproj r`。这把 `Z_C` 的点数输入从
`FiniteField.Extension` 这一具体模型提升为“任意实现”。 -/
theorem NaffM_add_one_eq_Nproj (r : ℕ) (hr : 1 ≤ r) (h2 : ringChar k ≠ 2)
    (hcard : Fintype.card K = Fintype.card k ^ r) :
    NaffM K + 1 = Nproj (k := k) p r := by
  have h1 := NaffM_eq_card_add_BQ (k := k) (K := K) r hr h2 hcard
  have h2' := Nproj_eq (k := k) p r hr h2
  have hc : (Fintype.card K : ℂ) = (Fintype.card k : ℂ) ^ r := by
    exact_mod_cast hcard
  have hcast : ((NaffM K + 1 : ℕ) : ℂ) = (Nproj (k := k) p r : ℂ) := by
    push_cast
    rw [h1, h2', hc]
    ring
  exact Nat.cast_injective hcast

end ModelIndependence

end FormalDerivativeRiemann
