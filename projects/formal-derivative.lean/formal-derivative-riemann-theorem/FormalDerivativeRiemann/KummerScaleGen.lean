import FormalDerivativeRiemann.KummerMonoFamilyGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Bombieri 参数尺度的算术（逻辑块 S84）

实际取 `f=p^j`，通常 `f≡1 mod m` 而非 `m∣f`。因此矩形族每列个数取

`K=f/m+K₀+1`。

令 `ρ=m-f%m`（`f%m≠0` 时 `1≤ρ≤m`），则

`mK-f=ρ+mK₀`，`V≤f+(m-1)d+mK₀`。

若 `E=s+r`、`j=s-r`，则 `ef=p^{2s}` 且 `e=p^r p^s`。
所以 `eV≤Q+C p^r√Q`，其中 `C=(m-1)d+mK₀`，而额外的 `t=p^s`
只贡献 `√Q` 阶。碰撞不等式本身仍作为显式前提；其 `K₀` 纯算术选择
与整塔一致性由后续块处理。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `K=f/m+K₀+1` 时 `mK-f=ρ+mK₀`。 -/
theorem m_mul_div_add_succ_sub_eq {m f K₀ : ℕ} (hm : 0 < m)
    (hrem : f % m ≠ 0) :
    m * (f / m + K₀ + 1) - f = m - f % m + m * K₀ := by
  have hdiv : m * (f / m) + f % m = f := Nat.div_add_mod f m
  have hmodlt : f % m < m := Nat.mod_lt f hm
  have hpos : 0 < f % m := Nat.pos_of_ne_zero hrem
  have hle : f ≤ m * (f / m + K₀ + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rw [show m * (f / m + K₀ + 1) = f + (m - f % m) + m * K₀ by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega]
  rw [Nat.add_assoc]
  exact Nat.add_sub_cancel_left f ((m - f % m) + m * K₀)

/-- `K=f/m+K₀+1` 时 `mK=f+ρ+mK₀`。 -/
theorem m_mul_div_add_succ_eq {m f K₀ : ℕ} (hm : 0 < m) :
    m * (f / m + K₀ + 1) = f + (m - f % m) + m * K₀ := by
  have hdiv : m * (f / m) + f % m = f := Nat.div_add_mod f m
  have hmodlt : f % m < m := Nat.mod_lt f hm
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  by_cases hrem : f % m = 0
  · rw [hrem, Nat.sub_zero]
    omega
  · have hsub : m - f % m + f % m = m := Nat.sub_add_cancel hmodlt.le
    omega

/-- `f≤mK`（无需整除假设）。 -/
theorem le_mul_div_add_succ {m f K₀ : ℕ} (hm : 0 < m) :
    f ≤ m * (f / m + K₀ + 1) := by
  have h := m_mul_div_add_succ_eq (m := m) (f := f) (K₀ := K₀) hm
  omega

/-- 矩形权重 `V≤f+(m-1)d+mK₀`。 -/
theorem kummerRectV_le_of_scale {m d f K₀ : ℕ} (hm : 0 < m) :
    kummerRectV m d (f / m + K₀ + 1) ≤ f + (m - 1) * d + m * K₀ := by
  unfold kummerRectV
  have hKsub : f / m + K₀ + 1 - 1 = f / m + K₀ :=
    Nat.add_sub_cancel (f / m + K₀) 1
  rw [hKsub, Nat.mul_add]
  have hdiv : m * (f / m) + f % m = f := Nat.div_add_mod f m
  have hmodlt : f % m < m := Nat.mod_lt f hm
  have hmul : m * (f / m) ≤ f := by omega
  have hmodle : f % m ≤ m - 1 := by omega
  calc
    (m - 1) * d + (m * (f / m) + m * K₀)
        ≤ f + (m - 1) * d + m * K₀ := by omega

/-- `E=s+r`、`j=s-r` 时 `p^E p^j=p^{2s}`。 -/
theorem pow_E_mul_pow_j_eq {p s r : ℕ} (hr : r ≤ s) :
    p ^ (s + r) * p ^ (s - r) = p ^ (2 * s) := by
  rw [← pow_add]
  congr 1
  omega

/-- `p^E=p^r p^s`。 -/
theorem pow_E_eq_pow_r_mul_pow_s (p s r : ℕ) :
    p ^ (s + r) = p ^ r * p ^ s := by
  rw [pow_add, Nat.mul_comm]

end Kummer
end FormalDerivativeRiemann
