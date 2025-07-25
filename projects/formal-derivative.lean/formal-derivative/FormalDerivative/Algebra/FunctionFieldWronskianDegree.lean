import FormalDerivative.Algebra.WronskianChain

/-!
# 首项相消：等次数时 Wronskian 的次数界

设 `A + B = C` 且 `deg A = deg C`。Mason–Stothers 在无穷远位置（`X = ∞`）的局部界
在“三值次数全相等”的情形需要比 `degree_wronskian_lt_add` 更强的估计：

`deg W(A,C) + 2 ≤ deg A + deg C`。

证明用首项相消：取 `λ = lc C / lc A`，令 `D = C − λ·A`，则 `deg D < deg A` 且
`W(A,C) = W(A,D)`（因为 `W(A,A) = 0`），故
`deg W(A,D) ≤ (deg A − 1) + (deg D − 1) ≤ 2·deg A − 2`。
-/

namespace FormalDerivative

open Polynomial

noncomputable section

set_option maxHeartbeats 2000000

variable {F : Type*} [Field F]

/-- 自然数不等式经减法的最佳常数提升到整数。 -/
theorem int_le_sub_of_nat_le_sub {a b c : ℕ} (hb : c ≤ b) (h : a ≤ b - c) :
    (a : ℤ) ≤ (b : ℤ) - c := by
  have h1 : (a : ℤ) ≤ ((b - c : ℕ) : ℤ) := by exact_mod_cast h
  rwa [Nat.cast_sub hb] at h1

/-- 等次数时 Wronskian 的强次数界（整数形式）。 -/
theorem natDegree_wronskian_add_two_le {A C : Polynomial F} (hA : A ≠ 0)
    (hdeg : A.natDegree = C.natDegree)
    (hW : Polynomial.derivative A * C - A * Polynomial.derivative C ≠ 0) :
    ((Polynomial.derivative A * C - A * Polynomial.derivative C).natDegree : ℤ) + 2 ≤
      (A.natDegree : ℤ) + (C.natDegree : ℤ) := by
  classical
  have hα : 1 ≤ A.natDegree := by
    rcases Nat.eq_zero_or_pos A.natDegree with h0 | hpos
    · exfalso
      apply hW
      obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h0
      obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp (hdeg ▸ h0)
      rw [← ha, ← hb, Polynomial.derivative_C, Polynomial.derivative_C]
      ring
    · exact hpos
  set lam : F := C.leadingCoeff / A.leadingCoeff with hlam
  set D : Polynomial F := C - Polynomial.C lam * A with hD
  have hCeq : C = Polynomial.C lam * A + D := by
    rw [hD]; ring
  -- `deg D < deg A`
  have hDdeg : D.natDegree ≤ A.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hD, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hAm : A.natDegree ≤ m := by
      calc A.natDegree = A.natDegree - 1 + 1 := (Nat.sub_add_cancel hα).symm
        _ ≤ m := hm
    rcases lt_or_eq_of_le hAm with hlt | heq
    · have hmC : C.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmA : A.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hmC, hmA, mul_zero, sub_zero]
    · have h1 : C.coeff m = C.leadingCoeff := by
        rw [← heq, hdeg]
        rfl
      have h2 : A.coeff m = A.leadingCoeff := by
        rw [← heq]
        rfl
      rw [h1, h2, hlam]
      have hlcA : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA
      field_simp
      ring
  -- Wronskian 与 `D` 的恒等式
  have hident : Polynomial.derivative A * C - A * Polynomial.derivative C =
      Polynomial.derivative A * D - A * Polynomial.derivative D := by
    conv_lhs => rw [hCeq]
    rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C]
    ring
  rw [hident] at hW ⊢
  -- 次数估计
  have hDle : (D.natDegree : ℤ) ≤ (A.natDegree : ℤ) - 1 :=
    int_le_sub_of_nat_le_sub hα hDdeg
  have hA'le : ((Polynomial.derivative A).natDegree : ℤ) ≤ (A.natDegree : ℤ) - 1 :=
    int_le_sub_of_nat_le_sub hα (Polynomial.natDegree_derivative_le (p := A))
  have h1 : ((Polynomial.derivative A * D).natDegree : ℤ) ≤ 2 * (A.natDegree : ℤ) - 2 := by
    have h := Polynomial.natDegree_mul_le (p := Polynomial.derivative A) (q := D)
    omega
  have h2 : ((A * Polynomial.derivative D).natDegree : ℤ) ≤ 2 * (A.natDegree : ℤ) - 2 := by
    rcases eq_or_ne (Polynomial.derivative D) 0 with h0 | hne
    · rw [h0, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hDpos : 1 ≤ D.natDegree := by
        rcases Nat.eq_zero_or_pos D.natDegree with hz | hp
        · exfalso
          obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hz
          rw [← ha, Polynomial.derivative_C] at hne
          exact hne rfl
        · exact hp
      have hα2 : 2 ≤ A.natDegree := by omega
      have hD'nat : (Polynomial.derivative D).natDegree ≤ A.natDegree - 2 := by
        have h := Polynomial.natDegree_derivative_le (p := D)
        have h' : D.natDegree - 1 ≤ A.natDegree - 1 - 1 := Nat.sub_le_sub_right hDdeg 1
        omega
      have hD'le : ((Polynomial.derivative D).natDegree : ℤ) ≤ (A.natDegree : ℤ) - 2 :=
        int_le_sub_of_nat_le_sub (by omega) hD'nat
      have h := Polynomial.natDegree_mul_le (p := A) (q := Polynomial.derivative D)
      omega
  have h3 : ((Polynomial.derivative A * D - A * Polynomial.derivative D).natDegree : ℤ) ≤
      2 * (A.natDegree : ℤ) - 2 := by
    have h := Polynomial.natDegree_sub_le (Polynomial.derivative A * D) (A * Polynomial.derivative D)
    have h' : ((max (Polynomial.derivative A * D).natDegree
        (A * Polynomial.derivative D).natDegree : ℕ) : ℤ) ≤ 2 * (A.natDegree : ℤ) - 2 := by
      rw [Nat.cast_max]
      exact max_le h1 h2
    omega
  have hfin : (A.natDegree : ℤ) + (C.natDegree : ℤ) = 2 * (A.natDegree : ℤ) := by
    rw [hdeg]; ring
  linarith

end

end FormalDerivative
