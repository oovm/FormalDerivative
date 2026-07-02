import FormalDerivativeSylvester.CaseThreeArithmetic

/-!
# Case 3A13a 的指数数值链

在 `E1=R`、`a3=0`、`d=1` 后，记 `δ=deg P=deg Q`。本文件只处理自然数
次数与重数方程，不把待证的 `b=a+1` 作为输入。导数间隙与 S 行次数方程
先给出 `E<D+2δ`，而 `D<E` 给出反向间隙，故 `b=a+1`；其余方程随后给出
`c=1`、`b4=3`、`b3=2a-1`、`a4=2a-1`、`c4=1`。
-/

namespace FormalDerivativeSylvester

noncomputable section

/-- 3A13a 约化系统的纯算术消元。 -/
theorem case3A13a_exponent_arithmetic
    {δ a b c a4 b3 b4 c4 : ℕ}
    (hδ : 0 < δ) (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hDE : 2 * a * δ < (2 * b - 1) * δ)
    (hSdeg : 2 * ((2 * b - 1) * δ) =
      (a4 + b4) * δ + c4 * (2 * a * δ))
    (hder : (c4 - 1) * (2 * a * δ) + ((a4 + b4) - 2) * δ <
      (2 * b - 1) * δ)
    (hconsP : 2 * a = 1 + a4)
    (hconsQ : 2 * b = b3 + b4)
    (hconsR : 2 * c = 1 + c4)
    (hRdeg : 2 * c * (2 * a * δ) = b3 * δ + (2 * b - 1) * δ) :
    b = a + 1 ∧ c = 1 ∧ b4 = 3 ∧
      b3 = 2 * a - 1 ∧ a4 = 2 * a - 1 ∧ c4 = 1 := by
  have hc4pos : 0 < c4 := by omega
  have hElt : (2 * b - 1) * δ < 2 * a * δ + 2 * δ := by
    exact case3_odd_c4_gap (δ := δ) (D := 2 * a * δ)
      (E := (2 * b - 1) * δ) (A := a4 + b4) hc4pos hSdeg hder
  have hDEcoef : 2 * a < 2 * b - 1 :=
    (Nat.mul_lt_mul_right hδ).mp hDE
  have hEltcoef : 2 * b - 1 < 2 * a + 2 := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      (2 * b - 1) * δ < 2 * a * δ + 2 * δ := hElt
      _ = (2 * a + 2) * δ := by ring
  have hb : b = a + 1 := by omega

  have hRdeg' : (2 * c * (2 * a)) * δ =
      (b3 + (2 * b - 1)) * δ := by
    calc
      (2 * c * (2 * a)) * δ = 2 * c * (2 * a * δ) := by ring
      _ = b3 * δ + (2 * b - 1) * δ := hRdeg
      _ = (b3 + (2 * b - 1)) * δ := by rw [Nat.add_mul]
  have hRnat : 2 * c * (2 * a) = b3 + (2 * b - 1) :=
    (Nat.mul_right_cancel hδ) hRdeg'
  have hmain : 4 * a * c + b4 + 1 = 4 * b := by
    have hRnat' : 4 * a * c = b3 + (2 * b - 1) := by
      calc
        4 * a * c = 2 * c * (2 * a) := by ring
        _ = b3 + (2 * b - 1) := hRnat
    omega
  have hmain' : 4 * a * c + b4 = 4 * a + 3 := by
    rw [hb] at hmain
    omega

  have hc : c = 1 := by
    by_contra hcne
    have hc2 : 2 ≤ c := by omega
    have hmul : 4 * a * 2 ≤ 4 * a * c := Nat.mul_le_mul_left (4 * a) hc2
    have h8a : 8 * a ≤ 4 * a + 3 := by omega
    omega
  rw [hc] at hmain'
  ring_nf at hmain'
  have hb4 : b4 = 3 := by omega
  have ha4 : a4 = 2 * a - 1 := by omega
  have hc4 : c4 = 1 := by omega
  have hb3 : b3 = 2 * a - 1 := by omega
  exact ⟨hb, hc, hb4, hb3, ha4, hc4⟩

end

end FormalDerivativeSylvester
