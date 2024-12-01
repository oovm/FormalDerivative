import FormalDerivativeFermat.Comparison.IntegerBudget

/-!
# 有符号导数差的高度信息障碍

对 `c = a + b`、两两互素、配平权重 `w`，令

`W_w(a,b) = a·D_w(b) − b·D_w(a)`。

已有整除链给出 `abc/rad(abc) ∣ W_w`，因此只要 `W_w ≠ 0` 就有

`abc/rad(abc) ≤ |W_w|`。

另一方面，`W_w = ab·Δ_w`，其中 `Δ_w = D_w(b)/b − D_w(a)/a`。所以

`c/rad(abc) ≤ |Δ_w|`。

这说明：想用“存在 `|Δ_w| ≤ K·rad(abc)` 的好权重”推出
`c ≤ K·rad(abc)^2`，在逻辑上与原目标等价；而权重层只提供下界，
不能提供所需的 `|Δ_w|` 上界。本文件把这一循环写成 Lean 定理。
-/

open UniqueFactorizationMonoid

namespace FormalDerivative

/-- 若 `K·R^2 < c`，则任何配平非退化权重的 Wronskian 都严格大于
`K·R·ab`；即不存在 `|Δ_w| ≤ K·R` 的权重。 -/
theorem no_small_wronskian_of_large_height
    {a b c : NatPos} (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1)
    (hc : c.1 = a.1 + b.1) (w : ℕ → ℤ)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0)
    {K : ℕ} (hK : K * radical (a.1 * b.1 * c.1) ^ 2 < c.1) :
    K * radical (a.1 * b.1 * c.1) * (a.1 * b.1) <
      ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs := by
  set R := radical (a.1 * b.1 * c.1) with hR
  have hRpos : 0 < R := by
    rw [hR]
    exact Nat.radical_pos _
  have hRdvd : R ∣ a.1 * b.1 * c.1 := by
    rw [hR]
    exact radical_dvd_self
  have habpos : 0 < a.1 * b.1 :=
    Nat.mul_pos (Nat.pos_of_ne_zero a.2) (Nat.pos_of_ne_zero b.2)
  have hchain : (a.1 * b.1 * c.1) / R ≤
      ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs := by
    rw [hR]
    exact abc_div_radical_le_wronskian_natAbs w hab hbc hc hbal hW
  have hleft_mul : (K * R * (a.1 * b.1)) * R <
      ((a.1 * b.1 * c.1) / R) * R := by
    rw [Nat.div_mul_cancel hRdvd]
    calc (K * R * (a.1 * b.1)) * R = K * R ^ 2 * (a.1 * b.1) := by ring
      _ < c.1 * (a.1 * b.1) := Nat.mul_lt_mul_of_pos_right hK habpos
      _ = a.1 * b.1 * c.1 := by ring
  have hleft : K * R * (a.1 * b.1) < (a.1 * b.1 * c.1) / R :=
    Nat.lt_of_mul_lt_mul_right hleft_mul
  exact lt_of_lt_of_le hleft hchain

/-- 反过来，若 Wronskian 有 `K·R·ab` 的上界，则直接得到高度界
`c ≤ K·R^2`。这说明“有符号差小”正是所需的高度输入。 -/
theorem height_of_wronskian_upper
    {a b c : NatPos} (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1)
    (hc : c.1 = a.1 + b.1) (w : ℕ → ℤ)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0)
    {K : ℕ}
    (hWle : ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs ≤
      K * radical (a.1 * b.1 * c.1) * (a.1 * b.1)) :
    c.1 ≤ K * radical (a.1 * b.1 * c.1) ^ 2 := by
  set R := radical (a.1 * b.1 * c.1) with hR
  have hRdvd : R ∣ a.1 * b.1 * c.1 := by
    rw [hR]
    exact radical_dvd_self
  have habpos : 0 < a.1 * b.1 :=
    Nat.mul_pos (Nat.pos_of_ne_zero a.2) (Nat.pos_of_ne_zero b.2)
  have hchain : (a.1 * b.1 * c.1) / R ≤
      ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs := by
    rw [hR]
    exact abc_div_radical_le_wronskian_natAbs w hab hbc hc hbal hW
  have h1 : a.1 * b.1 * c.1 ≤ (K * R * (a.1 * b.1)) * R := by
    calc a.1 * b.1 * c.1 = (a.1 * b.1 * c.1) / R * R :=
          (Nat.div_mul_cancel hRdvd).symm
      _ ≤ (K * R * (a.1 * b.1)) * R :=
          Nat.mul_le_mul_right _ (le_trans hchain hWle)
  have h2 : (K * R * (a.1 * b.1)) * R = (a.1 * b.1) * (K * R ^ 2) := by ring
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_left h1 habpos

/-- 更强的障碍：不仅 Wronskian，整个权重成本 `M_w(a)+M_w(b)` 都被 `c/R` 顶住。
若 `K·R^2 < c`，则任何配平非退化权重的成本都严格大于 `K·R`。 -/
theorem no_small_cost_of_large_height
    {a b c : NatPos} (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1)
    (hc : c.1 = a.1 + b.1) (w : ℕ → ℤ)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0)
    {K : ℕ} (hK : K * radical (a.1 * b.1 * c.1) ^ 2 < c.1) :
    K * radical (a.1 * b.1 * c.1) <
      weightedLogSize w a.1 + weightedLogSize w b.1 := by
  by_contra hle
  push_neg at hle
  have h := abc_le_radical_mul_weightedLogSize w hab hbc hc hbal hW
  have hcK : c.1 ≤ K * radical (a.1 * b.1 * c.1) ^ 2 := by
    calc c.1 ≤ radical (a.1 * b.1 * c.1) *
          (weightedLogSize w a.1 + weightedLogSize w b.1) := h
      _ ≤ radical (a.1 * b.1 * c.1) *
            (K * radical (a.1 * b.1 * c.1)) :=
          Nat.mul_le_mul_left _ hle
      _ = K * radical (a.1 * b.1 * c.1) ^ 2 := by ring
  omega

end FormalDerivative
