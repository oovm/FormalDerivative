import FormalDerivativeSylvester.CaseThreeExponents

/-!
# Case 3 的次数算术工具

把 `δ=deg P=deg Q`、`D=deg R`、`E=deg S` 作为自然数变量。
本文件只做次数方程和导数下界的消元，不依赖具体多项式，便于逐个处理
文献 3A/3B 的二进制指数分支。
-/

namespace FormalDerivativeSylvester

noncomputable section

/-- 由 S 行次数方程与 `c4` 为奇数时的导数下界得到 `E<D+2δ`。
这里显式允许 `a4+b4<2`，此时自然数截断只会让下界更弱，需单独讨论。 -/
theorem case3_odd_c4_gap
    {δ D E c4 A : ℕ} (hc4 : 0 < c4)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : E > (c4 - 1) * D + (A - 2) * δ) :
    E < D + 2 * δ := by
  by_cases hA : 2 ≤ A
  · have hc4eq : c4 = (c4 - 1) + 1 := by omega
    have hAeq : A = (A - 2) + 2 := by omega
    rw [hc4eq, hAeq, Nat.add_mul, Nat.add_mul, Nat.one_mul] at hSdeg
    nlinarith
  · have hA2 : A - 2 = 0 := by omega
    rw [hA2, Nat.zero_mul, add_zero] at hder
    have hc4eq : c4 = (c4 - 1) + 1 := by omega
    rw [hc4eq, Nat.add_mul, Nat.one_mul] at hSdeg
    nlinarith

/-- 若 `D=kδ`、`E=lδ` 且 `D<E<D+2δ`，则 `l=k+1`。 -/
theorem eq_succ_of_multiple_degree_gap
    {δ D E k l : ℕ} (hδ : 0 < δ)
    (hD : D = k * δ) (hE : E = l * δ)
    (hDE : D < E) (hgap : E < D + 2 * δ) : l = k + 1 := by
  rw [hD, hE] at hDE hgap
  have hk : k < l := (Nat.mul_lt_mul_right hδ).mp hDE
  have hl : l < k + 2 := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      l * δ < k * δ + 2 * δ := hgap
      _ = (k + 2) * δ := by rw [Nat.add_mul]
  omega

end

end FormalDerivativeSylvester
