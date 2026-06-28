import FormalDerivativeSylvester.CaseThreeExponents

/-!
# Case 3 的次数算术工具

把 `δ=deg P=deg Q`、`D=deg R`、`E=deg S` 作为自然数变量。
本文件只做次数方程和导数下界的消元，不依赖具体多项式，便于逐个处理
文献 3A/3B 的二进制指数分支。
-/

namespace FormalDerivativeSylvester

noncomputable section

/-- 由 S 行次数方程与 `c4` 为奇数时的导数下界得到 `E<D+2δ`。 -/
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

/-- 文献 3A12a 消去 `4ac` 后的纯算术矛盾。
`X=2a-1`, `Y=2b-1`, `U=a3+b3`, `A=a4+b4`。 -/
theorem case3A12a_arithmetic
    {δ X Y U A c c0 : ℕ}
    (hδ : 0 < δ) (hXgt1 : 1 < X) (hXY : X < Y)
    (hXodd : Odd X) (hYodd : Odd Y)
    (hc : c = c0 + 1)
    (hAplusU : A + U = X + Y)
    (hRdeg : 2 * c * X = U + Y)
    (hSdeg : 2 * (Y * δ) = A * δ + (2 * c - 1) * (X * δ))
    (hder : Y * δ > ((2 * c - 1) - 1) * (X * δ) + (A - 2) * δ) : False := by
  have hc4 : 2 * c - 1 = 2 * c0 + 1 := by omega
  have hc4pred : (2 * c - 1) - 1 = 2 * c0 := by omega
  rw [hc4] at hSdeg
  rw [hc4] at hder
  rw [show 2 * c0 + 1 - 1 = 2 * c0 by omega] at hder
  have hRdeg' : 2 * c0 * X + 2 * X = U + Y := by
    rw [hc] at hRdeg
    nlinarith
  by_cases hA : 2 ≤ A
  · have hAeq : A = (A - 2) + 2 := by omega
    have hder' : (2 * c0 * X + (A - 2)) * δ < Y * δ := by
      have hassoc : 2 * c0 * (X * δ) = (2 * c0 * X) * δ := by ring
      rw [hassoc] at hder
      rw [Nat.add_mul]
      exact hder
    have hcancel : 2 * c0 * X + (A - 2) < Y :=
      (Nat.mul_lt_mul_right hδ).mp hder'
    obtain ⟨x0, hx⟩ := hXodd
    obtain ⟨y0, hy⟩ := hYodd
    omega
  · have hA1 : A ≤ 1 := by omega
    have hA0 : A - 2 = 0 := by omega
    rw [hA0, Nat.zero_mul, add_zero] at hder
    by_cases hc0 : c0 = 0
    · subst c0
      nlinarith
    · have hc0pos : 0 < c0 := by omega
      have hSdeg' : 2 * Y = A + (2 * c0 + 1) * X := by
        apply (Nat.mul_right_cancel hδ)
        calc
          2 * Y * δ = 2 * (Y * δ) := by ring
          _ = A * δ + (2 * c0 + 1) * (X * δ) := hSdeg
          _ = (A + (2 * c0 + 1) * X) * δ := by ring
      have hYlower : 2 * c0 * X < Y := by
        apply (Nat.mul_lt_mul_right hδ).mp
        calc
          (2 * c0 * X) * δ = 2 * c0 * (X * δ) := by ring
          _ < Y * δ := hder
      nlinarith

end

end FormalDerivativeSylvester
