import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import FormalDerivativeParity.Problems.F3H3CoverTemplates

/-!
# $(8,9)$ 窗口覆盖：$a=0$ 的 9 个目标
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- ---------- target (0,0,0): template T1 shift 0 ----------
noncomputable def Q000z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q000 : (ZMod 3)[X] := Polynomial.map I3 Q000z

theorem Q000z_monic : Q000z.Monic := by
  unfold Q000z
  rw [show (2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q000z_deg : Q000z.natDegree = 9 := by
  unfold Q000z
  compute_degree!

theorem Q000_monic : Q000.Monic := by
  unfold Q000
  exact Q000z_monic.map I3

theorem Q000_deg : Q000.natDegree = 9 := by
  unfold Q000
  rw [natDegree_map_I3 Q000z_monic, Q000z_deg]

noncomputable def Q000R0z : ℤ[X] := X
noncomputable def Q000R0 : (ZMod 3)[X] := Polynomial.map I3 Q000R0z
noncomputable def Q000R1z : ℤ[X] := X ^ 3
noncomputable def Q000R1 : (ZMod 3)[X] := Polynomial.map I3 Q000R1z
noncomputable def Q000R2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def Q000R2 : (ZMod 3)[X] := Polynomial.map I3 Q000R2z
noncomputable def Q000R3z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q000R3 : (ZMod 3)[X] := Polynomial.map I3 Q000R3z
noncomputable def Q000R4z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q000R4 : (ZMod 3)[X] := Polynomial.map I3 Q000R4z
noncomputable def Q000R5z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 8
noncomputable def Q000R5 : (ZMod 3)[X] := Polynomial.map I3 Q000R5z
noncomputable def Q000R6z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q000R6 : (ZMod 3)[X] := Polynomial.map I3 Q000R6z
noncomputable def Q000R7z : ℤ[X] := 1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 7 + 2 * X ^ 8
noncomputable def Q000R7 : (ZMod 3)[X] := Polynomial.map I3 Q000R7z
noncomputable def Q000R8z : ℤ[X] := 2 * X + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q000R8 : (ZMod 3)[X] := Polynomial.map I3 Q000R8z
noncomputable def Q000R9z : ℤ[X] := X
noncomputable def Q000R9 : (ZMod 3)[X] := Polynomial.map I3 Q000R9z

noncomputable def Q000Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q000Q0 : (ZMod 3)[X] := Polynomial.map I3 Q000Q0z
noncomputable def Q000E0z : ℤ[X] := (0 : ℤ[X])

theorem Q000_step_0 :
    Q000 ∣ Q000R0 ^ 3 - Q000R1 := by
  have hZ : Q000R0z ^ 3 = Q000z * Q000Q0z + Q000R1z + 3 * Q000E0z := by
    simp only [Q000R0z, Q000z, Q000Q0z, Q000R1z, Q000E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q0, ?_⟩
  change (Polynomial.map I3 Q000R0z) ^ 3 - Polynomial.map I3 Q000R1z =
    Q000 * Polynomial.map I3 Q000Q0z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q1z : ℤ[X] := 1
noncomputable def Q000Q1 : (ZMod 3)[X] := Polynomial.map I3 Q000Q1z
noncomputable def Q000E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 7 - X ^ 8

theorem Q000_step_1 :
    Q000 ∣ Q000R1 ^ 3 - Q000R2 := by
  have hZ : Q000R1z ^ 3 = Q000z * Q000Q1z + Q000R2z + 3 * Q000E1z := by
    simp only [Q000R1z, Q000z, Q000Q1z, Q000R2z, Q000E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q1, ?_⟩
  change (Polynomial.map I3 Q000R1z) ^ 3 - Polynomial.map I3 Q000R2z =
    Q000 * Polynomial.map I3 Q000Q1z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q2z : ℤ[X] := 2 + 2 * X + X ^ 2 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q000Q2 : (ZMod 3)[X] := Polynomial.map I3 Q000Q2z
noncomputable def Q000E2z : ℤ[X] := (-1) - 2 * X - X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 9 * X ^ 6 + 6 * X ^ 7 + 10 * X ^ 8 + 8 * X ^ 9 + 13 * X ^ 10 + 12 * X ^ 11 + 13 * X ^ 12 + 10 * X ^ 13 + 11 * X ^ 14 + 6 * X ^ 15 + 4 * X ^ 16 + 3 * X ^ 17 + 5 * X ^ 18 + 4 * X ^ 19 - 2 * X ^ 21 - X ^ 22

theorem Q000_step_2 :
    Q000 ∣ Q000R2 ^ 3 - Q000R3 := by
  have hZ : Q000R2z ^ 3 = Q000z * Q000Q2z + Q000R3z + 3 * Q000E2z := by
    simp only [Q000R2z, Q000z, Q000Q2z, Q000R3z, Q000E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q2, ?_⟩
  change (Polynomial.map I3 Q000R2z) ^ 3 - Polynomial.map I3 Q000R3z =
    Q000 * Polynomial.map I3 Q000Q2z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q3z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q000Q3 : (ZMod 3)[X] := Polynomial.map I3 Q000Q3z
noncomputable def Q000E3z : ℤ[X] := (-1) - 2 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + X ^ 6 + 4 * X ^ 7 + 20 * X ^ 8 + 24 * X ^ 9 + 20 * X ^ 10 + 22 * X ^ 11 + 27 * X ^ 12 + 28 * X ^ 13 + 35 * X ^ 14 + 39 * X ^ 15 + 29 * X ^ 16 + 23 * X ^ 17 + 22 * X ^ 18 + 19 * X ^ 19 + 16 * X ^ 20 + 14 * X ^ 21 + 7 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q000_step_3 :
    Q000 ∣ Q000R3 ^ 3 - Q000R4 := by
  have hZ : Q000R3z ^ 3 = Q000z * Q000Q3z + Q000R4z + 3 * Q000E3z := by
    simp only [Q000R3z, Q000z, Q000Q3z, Q000R4z, Q000E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q3, ?_⟩
  change (Polynomial.map I3 Q000R3z) ^ 3 - Polynomial.map I3 Q000R4z =
    Q000 * Polynomial.map I3 Q000Q3z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q4z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q000Q4 : (ZMod 3)[X] := Polynomial.map I3 Q000Q4z
noncomputable def Q000E4z : ℤ[X] := (-1) - 2 * X - X ^ 2 - 4 * X ^ 3 - 2 * X ^ 5 + 3 * X ^ 6 - X ^ 7 + 6 * X ^ 8 - 2 * X ^ 9 + 9 * X ^ 10 + X ^ 11 + 15 * X ^ 12 + 3 * X ^ 13 + 14 * X ^ 14 + 6 * X ^ 15 + 16 * X ^ 16 + 4 * X ^ 17 + 10 * X ^ 18 + 6 * X ^ 19 + 9 * X ^ 20 + 2 * X ^ 21 + 3 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q000_step_4 :
    Q000 ∣ Q000R4 ^ 3 - Q000R5 := by
  have hZ : Q000R4z ^ 3 = Q000z * Q000Q4z + Q000R5z + 3 * Q000E4z := by
    simp only [Q000R4z, Q000z, Q000Q4z, Q000R5z, Q000E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q4, ?_⟩
  change (Polynomial.map I3 Q000R4z) ^ 3 - Polynomial.map I3 Q000R5z =
    Q000 * Polynomial.map I3 Q000Q4z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q5z : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q000Q5 : (ZMod 3)[X] := Polynomial.map I3 Q000Q5z
noncomputable def Q000E5z : ℤ[X] := (-1) - X - X ^ 2 + X ^ 3 + 6 * X ^ 4 + 14 * X ^ 5 + 24 * X ^ 6 + 30 * X ^ 7 + 27 * X ^ 8 + 24 * X ^ 9 + 17 * X ^ 10 + 12 * X ^ 11 + 12 * X ^ 12 + 11 * X ^ 13 + 8 * X ^ 14 + 4 * X ^ 15 + X ^ 16 - X ^ 17 - X ^ 18 - 2 * X ^ 21 - 2 * X ^ 22 - X ^ 23

theorem Q000_step_5 :
    Q000 ∣ Q000R5 ^ 3 - Q000R6 := by
  have hZ : Q000R5z ^ 3 = Q000z * Q000Q5z + Q000R6z + 3 * Q000E5z := by
    simp only [Q000R5z, Q000z, Q000Q5z, Q000R6z, Q000E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q5, ?_⟩
  change (Polynomial.map I3 Q000R5z) ^ 3 - Polynomial.map I3 Q000R6z =
    Q000 * Polynomial.map I3 Q000Q5z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q6z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q000Q6 : (ZMod 3)[X] := Polynomial.map I3 Q000Q6z
noncomputable def Q000E6z : ℤ[X] := 3 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 + 7 * X ^ 5 + 11 * X ^ 6 + 13 * X ^ 7 + 17 * X ^ 8 + 19 * X ^ 9 + 21 * X ^ 10 + 21 * X ^ 11 + 26 * X ^ 12 + 20 * X ^ 13 + 23 * X ^ 14 + 22 * X ^ 15 + 15 * X ^ 16 + 9 * X ^ 17 + 16 * X ^ 18 + 6 * X ^ 19 + 5 * X ^ 20 + 6 * X ^ 21 + X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q000_step_6 :
    Q000 ∣ Q000R6 ^ 3 - Q000R7 := by
  have hZ : Q000R6z ^ 3 = Q000z * Q000Q6z + Q000R7z + 3 * Q000E6z := by
    simp only [Q000R6z, Q000z, Q000Q6z, Q000R7z, Q000E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q6, ?_⟩
  change (Polynomial.map I3 Q000R6z) ^ 3 - Polynomial.map I3 Q000R7z =
    Q000 * Polynomial.map I3 Q000Q6z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q000Q7 : (ZMod 3)[X] := Polynomial.map I3 Q000Q7z
noncomputable def Q000E7z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 8 * X ^ 7 + 11 * X ^ 8 + 7 * X ^ 9 + 9 * X ^ 10 + 19 * X ^ 11 + 19 * X ^ 12 + 8 * X ^ 13 + 12 * X ^ 14 + 21 * X ^ 15 + 14 * X ^ 16 + 3 * X ^ 17 + 6 * X ^ 18 + 13 * X ^ 19 + 6 * X ^ 20 - 2 * X ^ 21 - X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q000_step_7 :
    Q000 ∣ Q000R7 ^ 3 - Q000R8 := by
  have hZ : Q000R7z ^ 3 = Q000z * Q000Q7z + Q000R8z + 3 * Q000E7z := by
    simp only [Q000R7z, Q000z, Q000Q7z, Q000R8z, Q000E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q7, ?_⟩
  change (Polynomial.map I3 Q000R7z) ^ 3 - Polynomial.map I3 Q000R8z =
    Q000 * Polynomial.map I3 Q000Q7z
  rw [hm]
  unfold Q000
  ring

noncomputable def Q000Q8z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q000Q8 : (ZMod 3)[X] := Polynomial.map I3 Q000Q8z
noncomputable def Q000E8z : ℤ[X] := -X + X ^ 3 - 2 * X ^ 4 - X ^ 5 - 2 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 6 * X ^ 10 + 4 * X ^ 11 + 11 * X ^ 12 + 22 * X ^ 13 + 30 * X ^ 14 + 23 * X ^ 15 + 20 * X ^ 16 + 20 * X ^ 17 + 24 * X ^ 18 + 30 * X ^ 19 + 30 * X ^ 20 + 24 * X ^ 21 + 13 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q000_step_8 :
    Q000 ∣ Q000R8 ^ 3 - Q000R9 := by
  have hZ : Q000R8z ^ 3 = Q000z * Q000Q8z + Q000R9z + 3 * Q000E8z := by
    simp only [Q000R8z, Q000z, Q000Q8z, Q000R9z, Q000E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q000Q8, ?_⟩
  change (Polynomial.map I3 Q000R8z) ^ 3 - Polynomial.map I3 Q000R9z =
    Q000 * Polynomial.map I3 Q000Q8z
  rw [hm]
  unfold Q000
  ring

theorem Q000_chain_0 : Q000 ∣ X ^ (3 ^ 0) - Q000R0 := by
  have hR0 : Q000R0 = X := by
    unfold Q000R0
    simp [Q000R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q000

theorem Q000_chain_1 : Q000 ∣ X ^ (3 ^ 1) - Q000R1 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 0)
    (R := Q000R0) (R' := Q000R1) Q000_chain_0 Q000_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_2 : Q000 ∣ X ^ (3 ^ 2) - Q000R2 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 1)
    (R := Q000R1) (R' := Q000R2) Q000_chain_1 Q000_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_3 : Q000 ∣ X ^ (3 ^ 3) - Q000R3 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 2)
    (R := Q000R2) (R' := Q000R3) Q000_chain_2 Q000_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_4 : Q000 ∣ X ^ (3 ^ 4) - Q000R4 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 3)
    (R := Q000R3) (R' := Q000R4) Q000_chain_3 Q000_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_5 : Q000 ∣ X ^ (3 ^ 5) - Q000R5 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 4)
    (R := Q000R4) (R' := Q000R5) Q000_chain_4 Q000_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_6 : Q000 ∣ X ^ (3 ^ 6) - Q000R6 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 5)
    (R := Q000R5) (R' := Q000R6) Q000_chain_5 Q000_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_7 : Q000 ∣ X ^ (3 ^ 7) - Q000R7 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 6)
    (R := Q000R6) (R' := Q000R7) Q000_chain_6 Q000_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_8 : Q000 ∣ X ^ (3 ^ 8) - Q000R8 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 7)
    (R := Q000R7) (R' := Q000R8) Q000_chain_7 Q000_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_chain_9 : Q000 ∣ X ^ (3 ^ 9) - Q000R9 := by
  have h := dvd_pow_three_step (f := Q000) (n := 3 ^ 8)
    (R := Q000R8) (R' := Q000R9) Q000_chain_8 Q000_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q000_dvd_X_pow_sub_X : Q000 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q000_chain_9
  have hR : Q000R9 = X := by
    unfold Q000R9
    simp [Q000R9z]
  rw [hR] at h
  exact h

noncomputable def Q000U1z : ℤ[X] := 2 + 2 * X + X ^ 2
noncomputable def Q000V1z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q000C1z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q000_coprime_R1 : IsCoprime Q000 (Q000R1 - X) := by
  have hZ : Q000U1z * Q000z + Q000V1z * (Q000R1z - X) =
      1 + 3 * Q000C1z := by
    simp only [Q000U1z, Q000V1z, Q000z, Q000R1z, Q000C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q000U1z, Polynomial.map I3 Q000V1z, hm⟩

theorem Q000_coprime_1 : IsCoprime Q000 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q000_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q000R1 - X) + Q000 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q000_coprime_R1

noncomputable def Q000U3z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q000V3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q000C3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 + 3 * X ^ 5 + 6 * X ^ 6 + 8 * X ^ 7 + 8 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 5 * X ^ 11 + 6 * X ^ 12 + 4 * X ^ 13 + 4 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q000_coprime_R3 : IsCoprime Q000 (Q000R3 - X) := by
  have hZ : Q000U3z * Q000z + Q000V3z * (Q000R3z - X) =
      1 + 3 * Q000C3z := by
    simp only [Q000U3z, Q000V3z, Q000z, Q000R3z, Q000C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q000U3z, Polynomial.map I3 Q000V3z, hm⟩

theorem Q000_coprime_3 : IsCoprime Q000 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q000_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q000R3 - X) + Q000 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q000_coprime_R3

theorem Q000_irreducible : Irreducible Q000 := by
  refine irreducible_of_rabin3 (f := Q000) Q000_deg (by norm_num : 0 < 9)
    Q000_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q000_coprime_1
  · norm_num at hm
  · simpa using Q000_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q000sz : ℤ[X] := X ^ 9
noncomputable def Q000Iz : ℤ[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q000 :
    S1_0 + Q000 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q000z = Q000sz - S1_0z + 3 * Q000Iz := by
    unfold Q000z Q000sz S1_0z Q000Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (0 : ZMod 3) (0 : ZMod 3)]
  unfold Q000 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q000sz, Polynomial.C_ofNat] <;> ring

theorem cover_000 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q000, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q000_monic, Q000_deg, Q000_irreducible, S1_0_add_Q000⟩

-- ---------- target (0,0,1): template T1 shift 2 ----------
noncomputable def Q001z : ℤ[X] := 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 9
noncomputable def Q001 : (ZMod 3)[X] := Polynomial.map I3 Q001z

theorem Q001z_monic : Q001z.Monic := by
  unfold Q001z
  rw [show (2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q001z_deg : Q001z.natDegree = 9 := by
  unfold Q001z
  compute_degree!

theorem Q001_monic : Q001.Monic := by
  unfold Q001
  exact Q001z_monic.map I3

theorem Q001_deg : Q001.natDegree = 9 := by
  unfold Q001
  rw [natDegree_map_I3 Q001z_monic, Q001z_deg]

noncomputable def Q001R0z : ℤ[X] := X
noncomputable def Q001R0 : (ZMod 3)[X] := Polynomial.map I3 Q001R0z
noncomputable def Q001R1z : ℤ[X] := X ^ 3
noncomputable def Q001R1 : (ZMod 3)[X] := Polynomial.map I3 Q001R1z
noncomputable def Q001R2z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def Q001R2 : (ZMod 3)[X] := Polynomial.map I3 Q001R2z
noncomputable def Q001R3z : ℤ[X] := 1 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q001R3 : (ZMod 3)[X] := Polynomial.map I3 Q001R3z
noncomputable def Q001R4z : ℤ[X] := 1 + X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q001R4 : (ZMod 3)[X] := Polynomial.map I3 Q001R4z
noncomputable def Q001R5z : ℤ[X] := 2 + X + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q001R5 : (ZMod 3)[X] := Polynomial.map I3 Q001R5z
noncomputable def Q001R6z : ℤ[X] := 2 * X + X ^ 4 + X ^ 7 + 2 * X ^ 8
noncomputable def Q001R6 : (ZMod 3)[X] := Polynomial.map I3 Q001R6z
noncomputable def Q001R7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q001R7 : (ZMod 3)[X] := Polynomial.map I3 Q001R7z
noncomputable def Q001R8z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 8
noncomputable def Q001R8 : (ZMod 3)[X] := Polynomial.map I3 Q001R8z
noncomputable def Q001R9z : ℤ[X] := X
noncomputable def Q001R9 : (ZMod 3)[X] := Polynomial.map I3 Q001R9z

noncomputable def Q001Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q001Q0 : (ZMod 3)[X] := Polynomial.map I3 Q001Q0z
noncomputable def Q001E0z : ℤ[X] := (0 : ℤ[X])

theorem Q001_step_0 :
    Q001 ∣ Q001R0 ^ 3 - Q001R1 := by
  have hZ : Q001R0z ^ 3 = Q001z * Q001Q0z + Q001R1z + 3 * Q001E0z := by
    simp only [Q001R0z, Q001z, Q001Q0z, Q001R1z, Q001E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q0, ?_⟩
  change (Polynomial.map I3 Q001R0z) ^ 3 - Polynomial.map I3 Q001R1z =
    Q001 * Polynomial.map I3 Q001Q0z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q1z : ℤ[X] := 1
noncomputable def Q001Q1 : (ZMod 3)[X] := Polynomial.map I3 Q001Q1z
noncomputable def Q001E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 8

theorem Q001_step_1 :
    Q001 ∣ Q001R1 ^ 3 - Q001R2 := by
  have hZ : Q001R1z ^ 3 = Q001z * Q001Q1z + Q001R2z + 3 * Q001E1z := by
    simp only [Q001R1z, Q001z, Q001Q1z, Q001R2z, Q001E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q1, ?_⟩
  change (Polynomial.map I3 Q001R1z) ^ 3 - Polynomial.map I3 Q001R2z =
    Q001 * Polynomial.map I3 Q001Q1z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q2z : ℤ[X] := 2 * X ^ 4 + 2 * X ^ 6 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q001Q2 : (ZMod 3)[X] := Polynomial.map I3 Q001Q2z
noncomputable def Q001E2z : ℤ[X] := X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 7 * X ^ 8 + 9 * X ^ 9 + 12 * X ^ 10 + 14 * X ^ 11 + 17 * X ^ 12 + 21 * X ^ 13 + 25 * X ^ 14 + 24 * X ^ 15 + 23 * X ^ 16 + 17 * X ^ 17 + 12 * X ^ 18 + 7 * X ^ 19 + 5 * X ^ 20 + X ^ 21 + X ^ 22 - X ^ 23

theorem Q001_step_2 :
    Q001 ∣ Q001R2 ^ 3 - Q001R3 := by
  have hZ : Q001R2z ^ 3 = Q001z * Q001Q2z + Q001R3z + 3 * Q001E2z := by
    simp only [Q001R2z, Q001z, Q001Q2z, Q001R3z, Q001E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q2, ?_⟩
  change (Polynomial.map I3 Q001R2z) ^ 3 - Polynomial.map I3 Q001R3z =
    Q001 * Polynomial.map I3 Q001Q2z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q3z : ℤ[X] := X ^ 3 + X ^ 5 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q001Q3 : (ZMod 3)[X] := Polynomial.map I3 Q001Q3z
noncomputable def Q001E3z : ℤ[X] := -X ^ 3 + 2 * X ^ 4 - X ^ 5 + X ^ 6 + X ^ 7 + 3 * X ^ 8 - 2 * X ^ 9 + 7 * X ^ 10 + 5 * X ^ 11 + 11 * X ^ 12 + 4 * X ^ 13 + 16 * X ^ 14 + 12 * X ^ 15 + 16 * X ^ 16 + 11 * X ^ 17 + 22 * X ^ 18 + 21 * X ^ 19 + 21 * X ^ 20 + 16 * X ^ 21 + 14 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q001_step_3 :
    Q001 ∣ Q001R3 ^ 3 - Q001R4 := by
  have hZ : Q001R3z ^ 3 = Q001z * Q001Q3z + Q001R4z + 3 * Q001E3z := by
    simp only [Q001R3z, Q001z, Q001Q3z, Q001R4z, Q001E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q3, ?_⟩
  change (Polynomial.map I3 Q001R3z) ^ 3 - Polynomial.map I3 Q001R4z =
    Q001 * Polynomial.map I3 Q001Q3z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q4z : ℤ[X] := 1 + X + 2 * X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q001Q4 : (ZMod 3)[X] := Polynomial.map I3 Q001Q4z
noncomputable def Q001E4z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + 2 * X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + 7 * X ^ 13 + 8 * X ^ 14 + 8 * X ^ 15 + 9 * X ^ 16 + 7 * X ^ 17 + 10 * X ^ 18 + 11 * X ^ 19 + 11 * X ^ 20 + 12 * X ^ 21 + 10 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q001_step_4 :
    Q001 ∣ Q001R4 ^ 3 - Q001R5 := by
  have hZ : Q001R4z ^ 3 = Q001z * Q001Q4z + Q001R5z + 3 * Q001E4z := by
    simp only [Q001R4z, Q001z, Q001Q4z, Q001R5z, Q001E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q4, ?_⟩
  change (Polynomial.map I3 Q001R4z) ^ 3 - Polynomial.map I3 Q001R5z =
    Q001 * Polynomial.map I3 Q001Q4z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q5z : ℤ[X] := 1 + 2 * X + X ^ 3 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q001Q5 : (ZMod 3)[X] := Polynomial.map I3 Q001Q5z
noncomputable def Q001E5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 - X ^ 3 - 2 * X ^ 4 + 7 * X ^ 5 + 9 * X ^ 6 + 12 * X ^ 7 + 10 * X ^ 8 + 2 * X ^ 9 + 7 * X ^ 10 + 9 * X ^ 11 + 18 * X ^ 12 + 23 * X ^ 13 + 17 * X ^ 14 + 13 * X ^ 15 + 7 * X ^ 16 + 8 * X ^ 17 + 10 * X ^ 18 + 13 * X ^ 19 + 11 * X ^ 20 + 7 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q001_step_5 :
    Q001 ∣ Q001R5 ^ 3 - Q001R6 := by
  have hZ : Q001R5z ^ 3 = Q001z * Q001Q5z + Q001R6z + 3 * Q001E5z := by
    simp only [Q001R5z, Q001z, Q001Q5z, Q001R6z, Q001E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q5, ?_⟩
  change (Polynomial.map I3 Q001R5z) ^ 3 - Polynomial.map I3 Q001R6z =
    Q001 * Polynomial.map I3 Q001Q5z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q6z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 8 + X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q001Q6 : (ZMod 3)[X] := Polynomial.map I3 Q001Q6z
noncomputable def Q001E6z : ℤ[X] := (-2) - 2 * X - 2 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 - 4 * X ^ 8 + 4 * X ^ 9 + 6 * X ^ 10 - 2 * X ^ 11 + 3 * X ^ 12 + 6 * X ^ 13 - 2 * X ^ 14 + X ^ 15 + 7 * X ^ 16 + 5 * X ^ 17 - 2 * X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 - 2 * X ^ 21 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q001_step_6 :
    Q001 ∣ Q001R6 ^ 3 - Q001R7 := by
  have hZ : Q001R6z ^ 3 = Q001z * Q001Q6z + Q001R7z + 3 * Q001E6z := by
    simp only [Q001R6z, Q001z, Q001Q6z, Q001R7z, Q001E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q6, ?_⟩
  change (Polynomial.map I3 Q001R6z) ^ 3 - Polynomial.map I3 Q001R7z =
    Q001 * Polynomial.map I3 Q001Q6z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q7z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q001Q7 : (ZMod 3)[X] := Polynomial.map I3 Q001Q7z
noncomputable def Q001E7z : ℤ[X] := 2 + 8 * X + 15 * X ^ 2 + 20 * X ^ 3 + 22 * X ^ 4 + 23 * X ^ 5 + 18 * X ^ 6 + 23 * X ^ 7 + 35 * X ^ 8 + 46 * X ^ 9 + 51 * X ^ 10 + 40 * X ^ 11 + 30 * X ^ 12 + 24 * X ^ 13 + 23 * X ^ 14 + 32 * X ^ 15 + 33 * X ^ 16 + 27 * X ^ 17 + 14 * X ^ 18 + 5 * X ^ 19 + 5 * X ^ 20 + 4 * X ^ 21 + 6 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q001_step_7 :
    Q001 ∣ Q001R7 ^ 3 - Q001R8 := by
  have hZ : Q001R7z ^ 3 = Q001z * Q001Q7z + Q001R8z + 3 * Q001E7z := by
    simp only [Q001R7z, Q001z, Q001Q7z, Q001R8z, Q001E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q7, ?_⟩
  change (Polynomial.map I3 Q001R7z) ^ 3 - Polynomial.map I3 Q001R8z =
    Q001 * Polynomial.map I3 Q001Q7z
  rw [hm]
  unfold Q001
  ring

noncomputable def Q001Q8z : ℤ[X] := X + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q001Q8 : (ZMod 3)[X] := Polynomial.map I3 Q001Q8z
noncomputable def Q001E8z : ℤ[X] := -X - 2 * X ^ 4 - X ^ 5 - X ^ 7 + 3 * X ^ 8 + 5 * X ^ 9 + X ^ 10 - X ^ 11 + 3 * X ^ 13 + 8 * X ^ 14 + 4 * X ^ 15 - 2 * X ^ 16 - 3 * X ^ 17 + 4 * X ^ 19 + 2 * X ^ 20 - 2 * X ^ 21 - 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q001_step_8 :
    Q001 ∣ Q001R8 ^ 3 - Q001R9 := by
  have hZ : Q001R8z ^ 3 = Q001z * Q001Q8z + Q001R9z + 3 * Q001E8z := by
    simp only [Q001R8z, Q001z, Q001Q8z, Q001R9z, Q001E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q001Q8, ?_⟩
  change (Polynomial.map I3 Q001R8z) ^ 3 - Polynomial.map I3 Q001R9z =
    Q001 * Polynomial.map I3 Q001Q8z
  rw [hm]
  unfold Q001
  ring

theorem Q001_chain_0 : Q001 ∣ X ^ (3 ^ 0) - Q001R0 := by
  have hR0 : Q001R0 = X := by
    unfold Q001R0
    simp [Q001R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q001

theorem Q001_chain_1 : Q001 ∣ X ^ (3 ^ 1) - Q001R1 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 0)
    (R := Q001R0) (R' := Q001R1) Q001_chain_0 Q001_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_2 : Q001 ∣ X ^ (3 ^ 2) - Q001R2 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 1)
    (R := Q001R1) (R' := Q001R2) Q001_chain_1 Q001_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_3 : Q001 ∣ X ^ (3 ^ 3) - Q001R3 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 2)
    (R := Q001R2) (R' := Q001R3) Q001_chain_2 Q001_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_4 : Q001 ∣ X ^ (3 ^ 4) - Q001R4 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 3)
    (R := Q001R3) (R' := Q001R4) Q001_chain_3 Q001_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_5 : Q001 ∣ X ^ (3 ^ 5) - Q001R5 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 4)
    (R := Q001R4) (R' := Q001R5) Q001_chain_4 Q001_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_6 : Q001 ∣ X ^ (3 ^ 6) - Q001R6 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 5)
    (R := Q001R5) (R' := Q001R6) Q001_chain_5 Q001_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_7 : Q001 ∣ X ^ (3 ^ 7) - Q001R7 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 6)
    (R := Q001R6) (R' := Q001R7) Q001_chain_6 Q001_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_8 : Q001 ∣ X ^ (3 ^ 8) - Q001R8 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 7)
    (R := Q001R7) (R' := Q001R8) Q001_chain_7 Q001_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_chain_9 : Q001 ∣ X ^ (3 ^ 9) - Q001R9 := by
  have h := dvd_pow_three_step (f := Q001) (n := 3 ^ 8)
    (R := Q001R8) (R' := Q001R9) Q001_chain_8 Q001_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q001_dvd_X_pow_sub_X : Q001 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q001_chain_9
  have hR : Q001R9 = X := by
    unfold Q001R9
    simp [Q001R9z]
  rw [hR] at h
  exact h

noncomputable def Q001U1z : ℤ[X] := 2 + X + X ^ 2
noncomputable def Q001V1z : ℤ[X] := 2 + 2 * X + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q001C1z : ℤ[X] := 1 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11

theorem Q001_coprime_R1 : IsCoprime Q001 (Q001R1 - X) := by
  have hZ : Q001U1z * Q001z + Q001V1z * (Q001R1z - X) =
      1 + 3 * Q001C1z := by
    simp only [Q001U1z, Q001V1z, Q001z, Q001R1z, Q001C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q001U1z, Polynomial.map I3 Q001V1z, hm⟩

theorem Q001_coprime_1 : IsCoprime Q001 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q001_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q001R1 - X) + Q001 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q001_coprime_R1

noncomputable def Q001U3z : ℤ[X] := 1 + X ^ 2 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q001V3z : ℤ[X] := 2 + 2 * X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q001C3z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + 4 * X ^ 7 + 6 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 5 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + 3 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q001_coprime_R3 : IsCoprime Q001 (Q001R3 - X) := by
  have hZ : Q001U3z * Q001z + Q001V3z * (Q001R3z - X) =
      1 + 3 * Q001C3z := by
    simp only [Q001U3z, Q001V3z, Q001z, Q001R3z, Q001C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q001U3z, Polynomial.map I3 Q001V3z, hm⟩

theorem Q001_coprime_3 : IsCoprime Q001 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q001_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q001R3 - X) + Q001 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q001_coprime_R3

theorem Q001_irreducible : Irreducible Q001 := by
  refine irreducible_of_rabin3 (f := Q001) Q001_deg (by norm_num : 0 < 9)
    Q001_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q001_coprime_1
  · norm_num at hm
  · simpa using Q001_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q001sz : ℤ[X] := 1 + X ^ 9
noncomputable def Q001Iz : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8

theorem S1_2_add_Q001 :
    S1_2 + Q001 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q001z = Q001sz - S1_2z + 3 * Q001Iz := by
    unfold Q001z Q001sz S1_2z Q001Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (0 : ZMod 3) (1 : ZMod 3)]
  unfold Q001 S1_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q001sz, Polynomial.C_ofNat] <;> ring

theorem cover_001 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S1_2, Q001, S1_2_monic, S1_2_deg, S1_2_irreducible,
    Q001_monic, Q001_deg, Q001_irreducible, S1_2_add_Q001⟩

-- ---------- target (0,0,2): template T1 shift 1 ----------
noncomputable def Q002z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q002 : (ZMod 3)[X] := Polynomial.map I3 Q002z

theorem Q002z_monic : Q002z.Monic := by
  unfold Q002z
  rw [show (1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q002z_deg : Q002z.natDegree = 9 := by
  unfold Q002z
  compute_degree!

theorem Q002_monic : Q002.Monic := by
  unfold Q002
  exact Q002z_monic.map I3

theorem Q002_deg : Q002.natDegree = 9 := by
  unfold Q002
  rw [natDegree_map_I3 Q002z_monic, Q002z_deg]

noncomputable def Q002R0z : ℤ[X] := X
noncomputable def Q002R0 : (ZMod 3)[X] := Polynomial.map I3 Q002R0z
noncomputable def Q002R1z : ℤ[X] := X ^ 3
noncomputable def Q002R1 : (ZMod 3)[X] := Polynomial.map I3 Q002R1z
noncomputable def Q002R2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q002R2 : (ZMod 3)[X] := Polynomial.map I3 Q002R2z
noncomputable def Q002R3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 8
noncomputable def Q002R3 : (ZMod 3)[X] := Polynomial.map I3 Q002R3z
noncomputable def Q002R4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q002R4 : (ZMod 3)[X] := Polynomial.map I3 Q002R4z
noncomputable def Q002R5z : ℤ[X] := 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q002R5 : (ZMod 3)[X] := Polynomial.map I3 Q002R5z
noncomputable def Q002R6z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q002R6 : (ZMod 3)[X] := Polynomial.map I3 Q002R6z
noncomputable def Q002R7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q002R7 : (ZMod 3)[X] := Polynomial.map I3 Q002R7z
noncomputable def Q002R8z : ℤ[X] := 2 + X + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q002R8 : (ZMod 3)[X] := Polynomial.map I3 Q002R8z
noncomputable def Q002R9z : ℤ[X] := X
noncomputable def Q002R9 : (ZMod 3)[X] := Polynomial.map I3 Q002R9z

noncomputable def Q002Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q002Q0 : (ZMod 3)[X] := Polynomial.map I3 Q002Q0z
noncomputable def Q002E0z : ℤ[X] := (0 : ℤ[X])

theorem Q002_step_0 :
    Q002 ∣ Q002R0 ^ 3 - Q002R1 := by
  have hZ : Q002R0z ^ 3 = Q002z * Q002Q0z + Q002R1z + 3 * Q002E0z := by
    simp only [Q002R0z, Q002z, Q002Q0z, Q002R1z, Q002E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q0, ?_⟩
  change (Polynomial.map I3 Q002R0z) ^ 3 - Polynomial.map I3 Q002R1z =
    Q002 * Polynomial.map I3 Q002Q0z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q1z : ℤ[X] := 1
noncomputable def Q002Q1 : (ZMod 3)[X] := Polynomial.map I3 Q002Q1z
noncomputable def Q002E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 7 - X ^ 8

theorem Q002_step_1 :
    Q002 ∣ Q002R1 ^ 3 - Q002R2 := by
  have hZ : Q002R1z ^ 3 = Q002z * Q002Q1z + Q002R2z + 3 * Q002E1z := by
    simp only [Q002R1z, Q002z, Q002Q1z, Q002R2z, Q002E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q1, ?_⟩
  change (Polynomial.map I3 Q002R1z) ^ 3 - Polynomial.map I3 Q002R2z =
    Q002 * Polynomial.map I3 Q002Q1z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q2z : ℤ[X] := X + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + 2 * X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q002Q2 : (ZMod 3)[X] := Polynomial.map I3 Q002Q2z
noncomputable def Q002E2z : ℤ[X] := 2 + 7 * X + 7 * X ^ 2 + 10 * X ^ 3 + 19 * X ^ 4 + 19 * X ^ 5 + 19 * X ^ 6 + 27 * X ^ 7 + 36 * X ^ 8 + 31 * X ^ 9 + 28 * X ^ 10 + 37 * X ^ 11 + 29 * X ^ 12 + 25 * X ^ 13 + 22 * X ^ 14 + 26 * X ^ 15 + 15 * X ^ 16 + 12 * X ^ 17 + 11 * X ^ 18 + 7 * X ^ 19 + 3 * X ^ 20 + 3 * X ^ 21 + 3 * X ^ 22 + X ^ 23

theorem Q002_step_2 :
    Q002 ∣ Q002R2 ^ 3 - Q002R3 := by
  have hZ : Q002R2z ^ 3 = Q002z * Q002Q2z + Q002R3z + 3 * Q002E2z := by
    simp only [Q002R2z, Q002z, Q002Q2z, Q002R3z, Q002E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q2, ?_⟩
  change (Polynomial.map I3 Q002R2z) ^ 3 - Polynomial.map I3 Q002R3z =
    Q002 * Polynomial.map I3 Q002Q2z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q3z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q002Q3 : (ZMod 3)[X] := Polynomial.map I3 Q002Q3z
noncomputable def Q002E3z : ℤ[X] := 2 + 7 * X + 16 * X ^ 2 + 26 * X ^ 3 + 38 * X ^ 4 + 50 * X ^ 5 + 57 * X ^ 6 + 58 * X ^ 7 + 60 * X ^ 8 + 60 * X ^ 9 + 56 * X ^ 10 + 51 * X ^ 11 + 49 * X ^ 12 + 43 * X ^ 13 + 32 * X ^ 14 + 21 * X ^ 15 + 21 * X ^ 16 + 14 * X ^ 17 + 8 * X ^ 18 + 5 * X ^ 19 + 6 * X ^ 20 + 3 * X ^ 21 - 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q002_step_3 :
    Q002 ∣ Q002R3 ^ 3 - Q002R4 := by
  have hZ : Q002R3z ^ 3 = Q002z * Q002Q3z + Q002R4z + 3 * Q002E3z := by
    simp only [Q002R3z, Q002z, Q002Q3z, Q002R4z, Q002E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q3, ?_⟩
  change (Polynomial.map I3 Q002R3z) ^ 3 - Polynomial.map I3 Q002R4z =
    Q002 * Polynomial.map I3 Q002Q3z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q4z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q002Q4 : (ZMod 3)[X] := Polynomial.map I3 Q002Q4z
noncomputable def Q002E4z : ℤ[X] := (-1) + X + 3 * X ^ 2 + X ^ 3 + 6 * X ^ 5 + 15 * X ^ 6 + 13 * X ^ 7 + 10 * X ^ 8 + 19 * X ^ 9 + 32 * X ^ 10 + 30 * X ^ 11 + 27 * X ^ 12 + 36 * X ^ 13 + 37 * X ^ 14 + 32 * X ^ 15 + 25 * X ^ 16 + 29 * X ^ 17 + 24 * X ^ 18 + 13 * X ^ 19 + 14 * X ^ 20 + 7 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q002_step_4 :
    Q002 ∣ Q002R4 ^ 3 - Q002R5 := by
  have hZ : Q002R4z ^ 3 = Q002z * Q002Q4z + Q002R5z + 3 * Q002E4z := by
    simp only [Q002R4z, Q002z, Q002Q4z, Q002R5z, Q002E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q4, ?_⟩
  change (Polynomial.map I3 Q002R4z) ^ 3 - Polynomial.map I3 Q002R5z =
    Q002 * Polynomial.map I3 Q002Q4z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q5z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 11 + X ^ 14 + X ^ 15
noncomputable def Q002Q5 : (ZMod 3)[X] := Polynomial.map I3 Q002Q5z
noncomputable def Q002E5z : ℤ[X] := 2 - X - X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + X ^ 7 + 3 * X ^ 8 + X ^ 9 + 3 * X ^ 10 + 5 * X ^ 11 + 2 * X ^ 12 + 7 * X ^ 13 + 7 * X ^ 14 + 4 * X ^ 15 + 4 * X ^ 16 + 4 * X ^ 17 + 4 * X ^ 18 + 3 * X ^ 19 + 3 * X ^ 20 + 3 * X ^ 21 + X ^ 22

theorem Q002_step_5 :
    Q002 ∣ Q002R5 ^ 3 - Q002R6 := by
  have hZ : Q002R5z ^ 3 = Q002z * Q002Q5z + Q002R6z + 3 * Q002E5z := by
    simp only [Q002R5z, Q002z, Q002Q5z, Q002R6z, Q002E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q5, ?_⟩
  change (Polynomial.map I3 Q002R5z) ^ 3 - Polynomial.map I3 Q002R6z =
    Q002 * Polynomial.map I3 Q002Q5z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q6z : ℤ[X] := X + X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 11 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q002Q6 : (ZMod 3)[X] := Polynomial.map I3 Q002Q6z
noncomputable def Q002E6z : ℤ[X] := 2 + 7 * X + 15 * X ^ 2 + 22 * X ^ 3 + 30 * X ^ 4 + 38 * X ^ 5 + 43 * X ^ 6 + 48 * X ^ 7 + 58 * X ^ 8 + 69 * X ^ 9 + 70 * X ^ 10 + 67 * X ^ 11 + 68 * X ^ 12 + 60 * X ^ 13 + 49 * X ^ 14 + 48 * X ^ 15 + 48 * X ^ 16 + 36 * X ^ 17 + 23 * X ^ 18 + 20 * X ^ 19 + 14 * X ^ 20 + 6 * X ^ 21 + 6 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q002_step_6 :
    Q002 ∣ Q002R6 ^ 3 - Q002R7 := by
  have hZ : Q002R6z ^ 3 = Q002z * Q002Q6z + Q002R7z + 3 * Q002E6z := by
    simp only [Q002R6z, Q002z, Q002Q6z, Q002R7z, Q002E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q6, ?_⟩
  change (Polynomial.map I3 Q002R6z) ^ 3 - Polynomial.map I3 Q002R7z =
    Q002 * Polynomial.map I3 Q002Q6z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q7z : ℤ[X] := 2 * X + X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q002Q7 : (ZMod 3)[X] := Polynomial.map I3 Q002Q7z
noncomputable def Q002E7z : ℤ[X] := 2 + 7 * X + 15 * X ^ 2 + 22 * X ^ 3 + 31 * X ^ 4 + 41 * X ^ 5 + 53 * X ^ 6 + 60 * X ^ 7 + 67 * X ^ 8 + 72 * X ^ 9 + 78 * X ^ 10 + 72 * X ^ 11 + 67 * X ^ 12 + 63 * X ^ 13 + 57 * X ^ 14 + 41 * X ^ 15 + 36 * X ^ 16 + 28 * X ^ 17 + 22 * X ^ 18 + 9 * X ^ 19 + 8 * X ^ 20 + 7 * X ^ 21 + 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q002_step_7 :
    Q002 ∣ Q002R7 ^ 3 - Q002R8 := by
  have hZ : Q002R7z ^ 3 = Q002z * Q002Q7z + Q002R8z + 3 * Q002E7z := by
    simp only [Q002R7z, Q002z, Q002Q7z, Q002R8z, Q002E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q7, ?_⟩
  change (Polynomial.map I3 Q002R7z) ^ 3 - Polynomial.map I3 Q002R8z =
    Q002 * Polynomial.map I3 Q002Q7z
  rw [hm]
  unfold Q002
  ring

noncomputable def Q002Q8z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q002Q8 : (ZMod 3)[X] := Polynomial.map I3 Q002Q8z
noncomputable def Q002E8z : ℤ[X] := 2 + 3 * X + 2 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 12 * X ^ 6 + 11 * X ^ 7 + 14 * X ^ 8 + 16 * X ^ 9 + 8 * X ^ 10 + 16 * X ^ 11 + 18 * X ^ 12 + 20 * X ^ 13 + 28 * X ^ 14 + 19 * X ^ 15 + 18 * X ^ 16 + 15 * X ^ 17 + 10 * X ^ 18 + 13 * X ^ 19 + 11 * X ^ 20 + 11 * X ^ 21 + 8 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q002_step_8 :
    Q002 ∣ Q002R8 ^ 3 - Q002R9 := by
  have hZ : Q002R8z ^ 3 = Q002z * Q002Q8z + Q002R9z + 3 * Q002E8z := by
    simp only [Q002R8z, Q002z, Q002Q8z, Q002R9z, Q002E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q002Q8, ?_⟩
  change (Polynomial.map I3 Q002R8z) ^ 3 - Polynomial.map I3 Q002R9z =
    Q002 * Polynomial.map I3 Q002Q8z
  rw [hm]
  unfold Q002
  ring

theorem Q002_chain_0 : Q002 ∣ X ^ (3 ^ 0) - Q002R0 := by
  have hR0 : Q002R0 = X := by
    unfold Q002R0
    simp [Q002R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q002

theorem Q002_chain_1 : Q002 ∣ X ^ (3 ^ 1) - Q002R1 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 0)
    (R := Q002R0) (R' := Q002R1) Q002_chain_0 Q002_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_2 : Q002 ∣ X ^ (3 ^ 2) - Q002R2 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 1)
    (R := Q002R1) (R' := Q002R2) Q002_chain_1 Q002_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_3 : Q002 ∣ X ^ (3 ^ 3) - Q002R3 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 2)
    (R := Q002R2) (R' := Q002R3) Q002_chain_2 Q002_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_4 : Q002 ∣ X ^ (3 ^ 4) - Q002R4 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 3)
    (R := Q002R3) (R' := Q002R4) Q002_chain_3 Q002_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_5 : Q002 ∣ X ^ (3 ^ 5) - Q002R5 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 4)
    (R := Q002R4) (R' := Q002R5) Q002_chain_4 Q002_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_6 : Q002 ∣ X ^ (3 ^ 6) - Q002R6 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 5)
    (R := Q002R5) (R' := Q002R6) Q002_chain_5 Q002_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_7 : Q002 ∣ X ^ (3 ^ 7) - Q002R7 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 6)
    (R := Q002R6) (R' := Q002R7) Q002_chain_6 Q002_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_8 : Q002 ∣ X ^ (3 ^ 8) - Q002R8 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 7)
    (R := Q002R7) (R' := Q002R8) Q002_chain_7 Q002_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_chain_9 : Q002 ∣ X ^ (3 ^ 9) - Q002R9 := by
  have h := dvd_pow_three_step (f := Q002) (n := 3 ^ 8)
    (R := Q002R8) (R' := Q002R9) Q002_chain_8 Q002_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q002_dvd_X_pow_sub_X : Q002 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q002_chain_9
  have hR : Q002R9 = X := by
    unfold Q002R9
    simp [Q002R9z]
  rw [hR] at h
  exact h

noncomputable def Q002U1z : ℤ[X] := 1 + X ^ 2
noncomputable def Q002V1z : ℤ[X] := 1 + X + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8
noncomputable def Q002C1z : ℤ[X] := X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 10 + X ^ 11

theorem Q002_coprime_R1 : IsCoprime Q002 (Q002R1 - X) := by
  have hZ : Q002U1z * Q002z + Q002V1z * (Q002R1z - X) =
      1 + 3 * Q002C1z := by
    simp only [Q002U1z, Q002V1z, Q002z, Q002R1z, Q002C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q002U1z, Polynomial.map I3 Q002V1z, hm⟩

theorem Q002_coprime_1 : IsCoprime Q002 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q002_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q002R1 - X) + Q002 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q002_coprime_R1

noncomputable def Q002U3z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7
noncomputable def Q002V3z : ℤ[X] := 2 + X + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q002C3z : ℤ[X] := 1 + 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 6 * X ^ 6 + 6 * X ^ 7 + 8 * X ^ 8 + 8 * X ^ 9 + 7 * X ^ 10 + 5 * X ^ 11 + 4 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q002_coprime_R3 : IsCoprime Q002 (Q002R3 - X) := by
  have hZ : Q002U3z * Q002z + Q002V3z * (Q002R3z - X) =
      1 + 3 * Q002C3z := by
    simp only [Q002U3z, Q002V3z, Q002z, Q002R3z, Q002C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q002U3z, Polynomial.map I3 Q002V3z, hm⟩

theorem Q002_coprime_3 : IsCoprime Q002 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q002_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q002R3 - X) + Q002 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q002_coprime_R3

theorem Q002_irreducible : Irreducible Q002 := by
  refine irreducible_of_rabin3 (f := Q002) Q002_deg (by norm_num : 0 < 9)
    Q002_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q002_coprime_1
  · norm_num at hm
  · simpa using Q002_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q002sz : ℤ[X] := 2 + X ^ 9
noncomputable def Q002Iz : ℤ[X] := X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S1_1_add_Q002 :
    S1_1 + Q002 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q002z = Q002sz - S1_1z + 3 * Q002Iz := by
    unfold Q002z Q002sz S1_1z Q002Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (0 : ZMod 3) (2 : ZMod 3)]
  unfold Q002 S1_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q002sz, Polynomial.C_ofNat] <;> ring

theorem cover_002 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_1, Q002, S1_1_monic, S1_1_deg, S1_1_irreducible,
    Q002_monic, Q002_deg, Q002_irreducible, S1_1_add_Q002⟩

-- ---------- target (0,1,0): template T1 shift 1 ----------
noncomputable def Q010z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q010 : (ZMod 3)[X] := Polynomial.map I3 Q010z

theorem Q010z_monic : Q010z.Monic := by
  unfold Q010z
  rw [show (2 + X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q010z_deg : Q010z.natDegree = 9 := by
  unfold Q010z
  compute_degree!

theorem Q010_monic : Q010.Monic := by
  unfold Q010
  exact Q010z_monic.map I3

theorem Q010_deg : Q010.natDegree = 9 := by
  unfold Q010
  rw [natDegree_map_I3 Q010z_monic, Q010z_deg]

noncomputable def Q010R0z : ℤ[X] := X
noncomputable def Q010R0 : (ZMod 3)[X] := Polynomial.map I3 Q010R0z
noncomputable def Q010R1z : ℤ[X] := X ^ 3
noncomputable def Q010R1 : (ZMod 3)[X] := Polynomial.map I3 Q010R1z
noncomputable def Q010R2z : ℤ[X] := 1 + 2 * X + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q010R2 : (ZMod 3)[X] := Polynomial.map I3 Q010R2z
noncomputable def Q010R3z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q010R3 : (ZMod 3)[X] := Polynomial.map I3 Q010R3z
noncomputable def Q010R4z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q010R4 : (ZMod 3)[X] := Polynomial.map I3 Q010R4z
noncomputable def Q010R5z : ℤ[X] := 2 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def Q010R5 : (ZMod 3)[X] := Polynomial.map I3 Q010R5z
noncomputable def Q010R6z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7
noncomputable def Q010R6 : (ZMod 3)[X] := Polynomial.map I3 Q010R6z
noncomputable def Q010R7z : ℤ[X] := X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q010R7 : (ZMod 3)[X] := Polynomial.map I3 Q010R7z
noncomputable def Q010R8z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q010R8 : (ZMod 3)[X] := Polynomial.map I3 Q010R8z
noncomputable def Q010R9z : ℤ[X] := X
noncomputable def Q010R9 : (ZMod 3)[X] := Polynomial.map I3 Q010R9z

noncomputable def Q010Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q010Q0 : (ZMod 3)[X] := Polynomial.map I3 Q010Q0z
noncomputable def Q010E0z : ℤ[X] := (0 : ℤ[X])

theorem Q010_step_0 :
    Q010 ∣ Q010R0 ^ 3 - Q010R1 := by
  have hZ : Q010R0z ^ 3 = Q010z * Q010Q0z + Q010R1z + 3 * Q010E0z := by
    simp only [Q010R0z, Q010z, Q010Q0z, Q010R1z, Q010E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q0, ?_⟩
  change (Polynomial.map I3 Q010R0z) ^ 3 - Polynomial.map I3 Q010R1z =
    Q010 * Polynomial.map I3 Q010Q0z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q1z : ℤ[X] := 1
noncomputable def Q010Q1 : (ZMod 3)[X] := Polynomial.map I3 Q010Q1z
noncomputable def Q010E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 7 - X ^ 8

theorem Q010_step_1 :
    Q010 ∣ Q010R1 ^ 3 - Q010R2 := by
  have hZ : Q010R1z ^ 3 = Q010z * Q010Q1z + Q010R2z + 3 * Q010E1z := by
    simp only [Q010R1z, Q010z, Q010Q1z, Q010R2z, Q010E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q1, ?_⟩
  change (Polynomial.map I3 Q010R1z) ^ 3 - Polynomial.map I3 Q010R2z =
    Q010 * Polynomial.map I3 Q010Q1z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q2z : ℤ[X] := 2 * X + X ^ 3 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q010Q2 : (ZMod 3)[X] := Polynomial.map I3 Q010Q2z
noncomputable def Q010E2z : ℤ[X] := 3 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 8 * X ^ 7 + 11 * X ^ 8 + 17 * X ^ 9 + 11 * X ^ 10 + 14 * X ^ 11 + 16 * X ^ 12 + 15 * X ^ 13 + 11 * X ^ 14 + 16 * X ^ 15 + 12 * X ^ 16 + 8 * X ^ 17 + 7 * X ^ 18 + 6 * X ^ 19 + 3 * X ^ 20 + 3 * X ^ 21 + 3 * X ^ 22 + X ^ 23

theorem Q010_step_2 :
    Q010 ∣ Q010R2 ^ 3 - Q010R3 := by
  have hZ : Q010R2z ^ 3 = Q010z * Q010Q2z + Q010R3z + 3 * Q010E2z := by
    simp only [Q010R2z, Q010z, Q010Q2z, Q010R3z, Q010E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q2, ?_⟩
  change (Polynomial.map I3 Q010R2z) ^ 3 - Polynomial.map I3 Q010R3z =
    Q010 * Polynomial.map I3 Q010Q2z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q3z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 11 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q010Q3 : (ZMod 3)[X] := Polynomial.map I3 Q010Q3z
noncomputable def Q010E3z : ℤ[X] := 2 * X + 4 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 8 * X ^ 6 + 12 * X ^ 7 + 16 * X ^ 8 + 26 * X ^ 9 + 25 * X ^ 10 + 18 * X ^ 11 + 21 * X ^ 12 + 30 * X ^ 13 + 31 * X ^ 14 + 31 * X ^ 15 + 32 * X ^ 16 + 25 * X ^ 17 + 15 * X ^ 18 + 14 * X ^ 19 + 16 * X ^ 20 + 14 * X ^ 21 + 10 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q010_step_3 :
    Q010 ∣ Q010R3 ^ 3 - Q010R4 := by
  have hZ : Q010R3z ^ 3 = Q010z * Q010Q3z + Q010R4z + 3 * Q010E3z := by
    simp only [Q010R3z, Q010z, Q010Q3z, Q010R4z, Q010E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q3, ?_⟩
  change (Polynomial.map I3 Q010R3z) ^ 3 - Polynomial.map I3 Q010R4z =
    Q010 * Polynomial.map I3 Q010Q3z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q4z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q010Q4 : (ZMod 3)[X] := Polynomial.map I3 Q010Q4z
noncomputable def Q010E4z : ℤ[X] := (-1) - 2 * X - X ^ 2 - 3 * X ^ 3 - X ^ 4 - 3 * X ^ 5 + X ^ 6 - 2 * X ^ 7 + 6 * X ^ 8 + 4 * X ^ 9 + 16 * X ^ 10 + 11 * X ^ 11 + 24 * X ^ 12 + 21 * X ^ 13 + 32 * X ^ 14 + 22 * X ^ 15 + 34 * X ^ 16 + 22 * X ^ 17 + 28 * X ^ 18 + 13 * X ^ 19 + 14 * X ^ 20 + 7 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q010_step_4 :
    Q010 ∣ Q010R4 ^ 3 - Q010R5 := by
  have hZ : Q010R4z ^ 3 = Q010z * Q010Q4z + Q010R5z + 3 * Q010E4z := by
    simp only [Q010R4z, Q010z, Q010Q4z, Q010R5z, Q010E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q4, ?_⟩
  change (Polynomial.map I3 Q010R4z) ^ 3 - Polynomial.map I3 Q010R5z =
    Q010 * Polynomial.map I3 Q010Q4z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q5z : ℤ[X] := X + X ^ 4 + 2 * X ^ 9 + X ^ 11 + X ^ 12
noncomputable def Q010Q5 : (ZMod 3)[X] := Polynomial.map I3 Q010Q5z
noncomputable def Q010E5z : ℤ[X] := 2 + 3 * X + 9 * X ^ 2 + 16 * X ^ 3 + 16 * X ^ 4 + 25 * X ^ 5 + 22 * X ^ 6 + 24 * X ^ 7 + 23 * X ^ 8 + 17 * X ^ 9 + 21 * X ^ 10 + 12 * X ^ 11 + 11 * X ^ 12 + 6 * X ^ 13 + 4 * X ^ 14 + 4 * X ^ 15 + X ^ 17 - X ^ 18 - X ^ 20

theorem Q010_step_5 :
    Q010 ∣ Q010R5 ^ 3 - Q010R6 := by
  have hZ : Q010R5z ^ 3 = Q010z * Q010Q5z + Q010R6z + 3 * Q010E5z := by
    simp only [Q010R5z, Q010z, Q010Q5z, Q010R6z, Q010E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q5, ?_⟩
  change (Polynomial.map I3 Q010R5z) ^ 3 - Polynomial.map I3 Q010R6z =
    Q010 * Polynomial.map I3 Q010Q5z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q6z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 9 + X ^ 11 + X ^ 12
noncomputable def Q010Q6 : (ZMod 3)[X] := Polynomial.map I3 Q010Q6z
noncomputable def Q010E6z : ℤ[X] := 2 + 3 * X + 8 * X ^ 2 + 11 * X ^ 3 + 20 * X ^ 4 + 16 * X ^ 5 + 22 * X ^ 6 + 22 * X ^ 7 + 23 * X ^ 8 + 15 * X ^ 9 + 13 * X ^ 10 + 15 * X ^ 11 + 7 * X ^ 12 + 5 * X ^ 13 + 2 * X ^ 14 + 3 * X ^ 15 - X ^ 17 + X ^ 18 - X ^ 19 - X ^ 20

theorem Q010_step_6 :
    Q010 ∣ Q010R6 ^ 3 - Q010R7 := by
  have hZ : Q010R6z ^ 3 = Q010z * Q010Q6z + Q010R7z + 3 * Q010E6z := by
    simp only [Q010R6z, Q010z, Q010Q6z, Q010R7z, Q010E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q6, ?_⟩
  change (Polynomial.map I3 Q010R6z) ^ 3 - Polynomial.map I3 Q010R7z =
    Q010 * Polynomial.map I3 Q010Q6z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q7z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 8 + 2 * X ^ 9
noncomputable def Q010Q7 : (ZMod 3)[X] := Polynomial.map I3 Q010Q7z
noncomputable def Q010E7z : ℤ[X] := -2 * X - 2 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 4 * X ^ 5 - 4 * X ^ 6 - 2 * X ^ 7 - 5 * X ^ 8 - 3 * X ^ 9 - 2 * X ^ 10 - 3 * X ^ 11 + 4 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15 + 6 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem Q010_step_7 :
    Q010 ∣ Q010R7 ^ 3 - Q010R8 := by
  have hZ : Q010R7z ^ 3 = Q010z * Q010Q7z + Q010R8z + 3 * Q010E7z := by
    simp only [Q010R7z, Q010z, Q010Q7z, Q010R8z, Q010E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q7, ?_⟩
  change (Polynomial.map I3 Q010R7z) ^ 3 - Polynomial.map I3 Q010R8z =
    Q010 * Polynomial.map I3 Q010Q7z
  rw [hm]
  unfold Q010
  ring

noncomputable def Q010Q8z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q010Q8 : (ZMod 3)[X] := Polynomial.map I3 Q010Q8z
noncomputable def Q010E8z : ℤ[X] := -X - X ^ 2 + X ^ 3 + 6 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 10 * X ^ 7 + 18 * X ^ 8 + 20 * X ^ 9 + 15 * X ^ 10 + 18 * X ^ 11 + 21 * X ^ 12 + 15 * X ^ 13 + 12 * X ^ 14 + 12 * X ^ 15 + 10 * X ^ 16 + 4 * X ^ 17 + 5 * X ^ 18 + 3 * X ^ 19 - X ^ 20 + X ^ 21 - X ^ 23

theorem Q010_step_8 :
    Q010 ∣ Q010R8 ^ 3 - Q010R9 := by
  have hZ : Q010R8z ^ 3 = Q010z * Q010Q8z + Q010R9z + 3 * Q010E8z := by
    simp only [Q010R8z, Q010z, Q010Q8z, Q010R9z, Q010E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q010Q8, ?_⟩
  change (Polynomial.map I3 Q010R8z) ^ 3 - Polynomial.map I3 Q010R9z =
    Q010 * Polynomial.map I3 Q010Q8z
  rw [hm]
  unfold Q010
  ring

theorem Q010_chain_0 : Q010 ∣ X ^ (3 ^ 0) - Q010R0 := by
  have hR0 : Q010R0 = X := by
    unfold Q010R0
    simp [Q010R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q010

theorem Q010_chain_1 : Q010 ∣ X ^ (3 ^ 1) - Q010R1 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 0)
    (R := Q010R0) (R' := Q010R1) Q010_chain_0 Q010_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_2 : Q010 ∣ X ^ (3 ^ 2) - Q010R2 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 1)
    (R := Q010R1) (R' := Q010R2) Q010_chain_1 Q010_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_3 : Q010 ∣ X ^ (3 ^ 3) - Q010R3 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 2)
    (R := Q010R2) (R' := Q010R3) Q010_chain_2 Q010_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_4 : Q010 ∣ X ^ (3 ^ 4) - Q010R4 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 3)
    (R := Q010R3) (R' := Q010R4) Q010_chain_3 Q010_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_5 : Q010 ∣ X ^ (3 ^ 5) - Q010R5 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 4)
    (R := Q010R4) (R' := Q010R5) Q010_chain_4 Q010_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_6 : Q010 ∣ X ^ (3 ^ 6) - Q010R6 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 5)
    (R := Q010R5) (R' := Q010R6) Q010_chain_5 Q010_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_7 : Q010 ∣ X ^ (3 ^ 7) - Q010R7 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 6)
    (R := Q010R6) (R' := Q010R7) Q010_chain_6 Q010_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_8 : Q010 ∣ X ^ (3 ^ 8) - Q010R8 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 7)
    (R := Q010R7) (R' := Q010R8) Q010_chain_7 Q010_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_chain_9 : Q010 ∣ X ^ (3 ^ 9) - Q010R9 := by
  have h := dvd_pow_three_step (f := Q010) (n := 3 ^ 8)
    (R := Q010R8) (R' := Q010R9) Q010_chain_8 Q010_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q010_dvd_X_pow_sub_X : Q010 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q010_chain_9
  have hR : Q010R9 = X := by
    unfold Q010R9
    simp [Q010R9z]
  rw [hR] at h
  exact h

noncomputable def Q010U1z : ℤ[X] := 2 + X + X ^ 2
noncomputable def Q010V1z : ℤ[X] := 1 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 8
noncomputable def Q010C1z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11

theorem Q010_coprime_R1 : IsCoprime Q010 (Q010R1 - X) := by
  have hZ : Q010U1z * Q010z + Q010V1z * (Q010R1z - X) =
      1 + 3 * Q010C1z := by
    simp only [Q010U1z, Q010V1z, Q010z, Q010R1z, Q010C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q010U1z, Polynomial.map I3 Q010V1z, hm⟩

theorem Q010_coprime_1 : IsCoprime Q010 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q010_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q010R1 - X) + Q010 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q010_coprime_R1

noncomputable def Q010U3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q010V3z : ℤ[X] := 2 * X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q010C3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 6 * X ^ 6 + 7 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 8 * X ^ 10 + 7 * X ^ 11 + 4 * X ^ 12 + 3 * X ^ 13 + 4 * X ^ 14 + 4 * X ^ 15 + 2 * X ^ 16

theorem Q010_coprime_R3 : IsCoprime Q010 (Q010R3 - X) := by
  have hZ : Q010U3z * Q010z + Q010V3z * (Q010R3z - X) =
      1 + 3 * Q010C3z := by
    simp only [Q010U3z, Q010V3z, Q010z, Q010R3z, Q010C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q010U3z, Polynomial.map I3 Q010V3z, hm⟩

theorem Q010_coprime_3 : IsCoprime Q010 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q010_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q010R3 - X) + Q010 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q010_coprime_R3

theorem Q010_irreducible : Irreducible Q010 := by
  refine irreducible_of_rabin3 (f := Q010) Q010_deg (by norm_num : 0 < 9)
    Q010_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q010_coprime_1
  · norm_num at hm
  · simpa using Q010_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q010sz : ℤ[X] := X ^ 3 + X ^ 9
noncomputable def Q010Iz : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S1_1_add_Q010 :
    S1_1 + Q010 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q010z = Q010sz - S1_1z + 3 * Q010Iz := by
    unfold Q010z Q010sz S1_1z Q010Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (1 : ZMod 3) (0 : ZMod 3)]
  unfold Q010 S1_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q010sz, Polynomial.C_ofNat] <;> ring

theorem cover_010 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_1, Q010, S1_1_monic, S1_1_deg, S1_1_irreducible,
    Q010_monic, Q010_deg, Q010_irreducible, S1_1_add_Q010⟩

-- ---------- target (0,1,1): template T1 shift 2 ----------
noncomputable def Q011z : ℤ[X] := 2 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 9
noncomputable def Q011 : (ZMod 3)[X] := Polynomial.map I3 Q011z

theorem Q011z_monic : Q011z.Monic := by
  unfold Q011z
  rw [show (2 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q011z_deg : Q011z.natDegree = 9 := by
  unfold Q011z
  compute_degree!

theorem Q011_monic : Q011.Monic := by
  unfold Q011
  exact Q011z_monic.map I3

theorem Q011_deg : Q011.natDegree = 9 := by
  unfold Q011
  rw [natDegree_map_I3 Q011z_monic, Q011z_deg]

noncomputable def Q011R0z : ℤ[X] := X
noncomputable def Q011R0 : (ZMod 3)[X] := Polynomial.map I3 Q011R0z
noncomputable def Q011R1z : ℤ[X] := X ^ 3
noncomputable def Q011R1 : (ZMod 3)[X] := Polynomial.map I3 Q011R1z
noncomputable def Q011R2z : ℤ[X] := 1 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def Q011R2 : (ZMod 3)[X] := Polynomial.map I3 Q011R2z
noncomputable def Q011R3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q011R3 : (ZMod 3)[X] := Polynomial.map I3 Q011R3z
noncomputable def Q011R4z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q011R4 : (ZMod 3)[X] := Polynomial.map I3 Q011R4z
noncomputable def Q011R5z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q011R5 : (ZMod 3)[X] := Polynomial.map I3 Q011R5z
noncomputable def Q011R6z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 6 + X ^ 7
noncomputable def Q011R6 : (ZMod 3)[X] := Polynomial.map I3 Q011R6z
noncomputable def Q011R7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q011R7 : (ZMod 3)[X] := Polynomial.map I3 Q011R7z
noncomputable def Q011R8z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q011R8 : (ZMod 3)[X] := Polynomial.map I3 Q011R8z
noncomputable def Q011R9z : ℤ[X] := X
noncomputable def Q011R9 : (ZMod 3)[X] := Polynomial.map I3 Q011R9z

noncomputable def Q011Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q011Q0 : (ZMod 3)[X] := Polynomial.map I3 Q011Q0z
noncomputable def Q011E0z : ℤ[X] := (0 : ℤ[X])

theorem Q011_step_0 :
    Q011 ∣ Q011R0 ^ 3 - Q011R1 := by
  have hZ : Q011R0z ^ 3 = Q011z * Q011Q0z + Q011R1z + 3 * Q011E0z := by
    simp only [Q011R0z, Q011z, Q011Q0z, Q011R1z, Q011E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q0, ?_⟩
  change (Polynomial.map I3 Q011R0z) ^ 3 - Polynomial.map I3 Q011R1z =
    Q011 * Polynomial.map I3 Q011Q0z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q1z : ℤ[X] := 1
noncomputable def Q011Q1 : (ZMod 3)[X] := Polynomial.map I3 Q011Q1z
noncomputable def Q011E1z : ℤ[X] := (-1) - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 8

theorem Q011_step_1 :
    Q011 ∣ Q011R1 ^ 3 - Q011R2 := by
  have hZ : Q011R1z ^ 3 = Q011z * Q011Q1z + Q011R2z + 3 * Q011E1z := by
    simp only [Q011R1z, Q011z, Q011Q1z, Q011R2z, Q011E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q1, ?_⟩
  change (Polynomial.map I3 Q011R1z) ^ 3 - Polynomial.map I3 Q011R2z =
    Q011 * Polynomial.map I3 Q011Q1z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q011Q2 : (ZMod 3)[X] := Polynomial.map I3 Q011Q2z
noncomputable def Q011E2z : ℤ[X] := (-1) - 2 * X - 2 * X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 - 2 * X ^ 7 + X ^ 8 + 5 * X ^ 9 + 9 * X ^ 10 + 6 * X ^ 11 + 9 * X ^ 12 + 10 * X ^ 13 + 18 * X ^ 14 + 17 * X ^ 15 + 19 * X ^ 16 + 14 * X ^ 17 + 13 * X ^ 18 + 6 * X ^ 19 + 5 * X ^ 20 + X ^ 21 + X ^ 22 - X ^ 23

theorem Q011_step_2 :
    Q011 ∣ Q011R2 ^ 3 - Q011R3 := by
  have hZ : Q011R2z ^ 3 = Q011z * Q011Q2z + Q011R3z + 3 * Q011E2z := by
    simp only [Q011R2z, Q011z, Q011Q2z, Q011R3z, Q011E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q2, ?_⟩
  change (Polynomial.map I3 Q011R2z) ^ 3 - Polynomial.map I3 Q011R3z =
    Q011 * Polynomial.map I3 Q011Q2z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q3z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q011Q3 : (ZMod 3)[X] := Polynomial.map I3 Q011Q3z
noncomputable def Q011E3z : ℤ[X] := 1 + 6 * X + 15 * X ^ 2 + 21 * X ^ 3 + 22 * X ^ 4 + 17 * X ^ 5 + 14 * X ^ 6 + 15 * X ^ 7 + 25 * X ^ 8 + 35 * X ^ 9 + 41 * X ^ 10 + 33 * X ^ 11 + 19 * X ^ 12 + 10 * X ^ 13 + 14 * X ^ 14 + 20 * X ^ 15 + 26 * X ^ 16 + 18 * X ^ 17 + 10 * X ^ 18 + 3 * X ^ 19 + X ^ 20 + 2 * X ^ 21 + 4 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q011_step_3 :
    Q011 ∣ Q011R3 ^ 3 - Q011R4 := by
  have hZ : Q011R3z ^ 3 = Q011z * Q011Q3z + Q011R4z + 3 * Q011E3z := by
    simp only [Q011R3z, Q011z, Q011Q3z, Q011R4z, Q011E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q3, ?_⟩
  change (Polynomial.map I3 Q011R3z) ^ 3 - Polynomial.map I3 Q011R4z =
    Q011 * Polynomial.map I3 Q011Q3z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q4z : ℤ[X] := 2 + X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q011Q4 : (ZMod 3)[X] := Polynomial.map I3 Q011Q4z
noncomputable def Q011E4z : ℤ[X] := (-1) + 2 * X + 4 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 + 8 * X ^ 6 + 13 * X ^ 7 + 21 * X ^ 8 + 29 * X ^ 9 + 30 * X ^ 10 + 27 * X ^ 11 + 22 * X ^ 12 + 24 * X ^ 13 + 30 * X ^ 14 + 33 * X ^ 15 + 35 * X ^ 16 + 24 * X ^ 17 + 15 * X ^ 18 + 11 * X ^ 19 + 11 * X ^ 20 + 12 * X ^ 21 + 10 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q011_step_4 :
    Q011 ∣ Q011R4 ^ 3 - Q011R5 := by
  have hZ : Q011R4z ^ 3 = Q011z * Q011Q4z + Q011R5z + 3 * Q011E4z := by
    simp only [Q011R4z, Q011z, Q011Q4z, Q011R5z, Q011E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q4, ?_⟩
  change (Polynomial.map I3 Q011R4z) ^ 3 - Polynomial.map I3 Q011R5z =
    Q011 * Polynomial.map I3 Q011Q4z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q011Q5 : (ZMod 3)[X] := Polynomial.map I3 Q011Q5z
noncomputable def Q011E5z : ℤ[X] := (-1) - 2 * X - 2 * X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - 2 * X ^ 6 + 4 * X ^ 8 + 8 * X ^ 9 + 15 * X ^ 10 + 23 * X ^ 11 + 30 * X ^ 12 + 33 * X ^ 13 + 31 * X ^ 14 + 27 * X ^ 15 + 22 * X ^ 16 + 13 * X ^ 17 + 7 * X ^ 18 + 4 * X ^ 19 + X ^ 20

theorem Q011_step_5 :
    Q011 ∣ Q011R5 ^ 3 - Q011R6 := by
  have hZ : Q011R5z ^ 3 = Q011z * Q011Q5z + Q011R6z + 3 * Q011E5z := by
    simp only [Q011R5z, Q011z, Q011Q5z, Q011R6z, Q011E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q5, ?_⟩
  change (Polynomial.map I3 Q011R5z) ^ 3 - Polynomial.map I3 Q011R6z =
    Q011 * Polynomial.map I3 Q011Q5z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q6z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q011Q6 : (ZMod 3)[X] := Polynomial.map I3 Q011Q6z
noncomputable def Q011E6z : ℤ[X] := (-1) + 4 * X ^ 2 + 10 * X ^ 3 + 15 * X ^ 4 + 13 * X ^ 5 + 10 * X ^ 6 + 13 * X ^ 7 + 20 * X ^ 8 + 24 * X ^ 9 + 22 * X ^ 10 + 12 * X ^ 11 + 8 * X ^ 12 + 11 * X ^ 13 + 14 * X ^ 14 + 12 * X ^ 15 + 5 * X ^ 16 - X ^ 17 + X ^ 18 + 3 * X ^ 19 + X ^ 20

theorem Q011_step_6 :
    Q011 ∣ Q011R6 ^ 3 - Q011R7 := by
  have hZ : Q011R6z ^ 3 = Q011z * Q011Q6z + Q011R7z + 3 * Q011E6z := by
    simp only [Q011R6z, Q011z, Q011Q6z, Q011R7z, Q011E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q6, ?_⟩
  change (Polynomial.map I3 Q011R6z) ^ 3 - Polynomial.map I3 Q011R7z =
    Q011 * Polynomial.map I3 Q011Q6z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q7z : ℤ[X] := 1 + X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9
noncomputable def Q011Q7 : (ZMod 3)[X] := Polynomial.map I3 Q011Q7z
noncomputable def Q011E7z : ℤ[X] := 2 + 8 * X + 15 * X ^ 2 + 22 * X ^ 3 + 31 * X ^ 4 + 43 * X ^ 5 + 58 * X ^ 6 + 68 * X ^ 7 + 71 * X ^ 8 + 70 * X ^ 9 + 72 * X ^ 10 + 68 * X ^ 11 + 58 * X ^ 12 + 41 * X ^ 13 + 29 * X ^ 14 + 20 * X ^ 15 + 14 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem Q011_step_7 :
    Q011 ∣ Q011R7 ^ 3 - Q011R8 := by
  have hZ : Q011R7z ^ 3 = Q011z * Q011Q7z + Q011R8z + 3 * Q011E7z := by
    simp only [Q011R7z, Q011z, Q011Q7z, Q011R8z, Q011E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q7, ?_⟩
  change (Polynomial.map I3 Q011R7z) ^ 3 - Polynomial.map I3 Q011R8z =
    Q011 * Polynomial.map I3 Q011Q7z
  rw [hm]
  unfold Q011
  ring

noncomputable def Q011Q8z : ℤ[X] := X + X ^ 5 + X ^ 7 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q011Q8 : (ZMod 3)[X] := Polynomial.map I3 Q011Q8z
noncomputable def Q011E8z : ℤ[X] := -X - X ^ 5 + X ^ 7 + 4 * X ^ 8 + X ^ 9 + 7 * X ^ 11 + 12 * X ^ 12 + 6 * X ^ 13 + 6 * X ^ 14 + 9 * X ^ 15 + 11 * X ^ 16 + 10 * X ^ 17 + 5 * X ^ 18 + 3 * X ^ 19 + 4 * X ^ 20 + 3 * X ^ 21 + 2 * X ^ 22

theorem Q011_step_8 :
    Q011 ∣ Q011R8 ^ 3 - Q011R9 := by
  have hZ : Q011R8z ^ 3 = Q011z * Q011Q8z + Q011R9z + 3 * Q011E8z := by
    simp only [Q011R8z, Q011z, Q011Q8z, Q011R9z, Q011E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q011Q8, ?_⟩
  change (Polynomial.map I3 Q011R8z) ^ 3 - Polynomial.map I3 Q011R9z =
    Q011 * Polynomial.map I3 Q011Q8z
  rw [hm]
  unfold Q011
  ring

theorem Q011_chain_0 : Q011 ∣ X ^ (3 ^ 0) - Q011R0 := by
  have hR0 : Q011R0 = X := by
    unfold Q011R0
    simp [Q011R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q011

theorem Q011_chain_1 : Q011 ∣ X ^ (3 ^ 1) - Q011R1 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 0)
    (R := Q011R0) (R' := Q011R1) Q011_chain_0 Q011_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_2 : Q011 ∣ X ^ (3 ^ 2) - Q011R2 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 1)
    (R := Q011R1) (R' := Q011R2) Q011_chain_1 Q011_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_3 : Q011 ∣ X ^ (3 ^ 3) - Q011R3 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 2)
    (R := Q011R2) (R' := Q011R3) Q011_chain_2 Q011_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_4 : Q011 ∣ X ^ (3 ^ 4) - Q011R4 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 3)
    (R := Q011R3) (R' := Q011R4) Q011_chain_3 Q011_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_5 : Q011 ∣ X ^ (3 ^ 5) - Q011R5 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 4)
    (R := Q011R4) (R' := Q011R5) Q011_chain_4 Q011_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_6 : Q011 ∣ X ^ (3 ^ 6) - Q011R6 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 5)
    (R := Q011R5) (R' := Q011R6) Q011_chain_5 Q011_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_7 : Q011 ∣ X ^ (3 ^ 7) - Q011R7 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 6)
    (R := Q011R6) (R' := Q011R7) Q011_chain_6 Q011_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_8 : Q011 ∣ X ^ (3 ^ 8) - Q011R8 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 7)
    (R := Q011R7) (R' := Q011R8) Q011_chain_7 Q011_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_chain_9 : Q011 ∣ X ^ (3 ^ 9) - Q011R9 := by
  have h := dvd_pow_three_step (f := Q011) (n := 3 ^ 8)
    (R := Q011R8) (R' := Q011R9) Q011_chain_8 Q011_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q011_dvd_X_pow_sub_X : Q011 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q011_chain_9
  have hR : Q011R9 = X := by
    unfold Q011R9
    simp [Q011R9z]
  rw [hR] at h
  exact h

noncomputable def Q011U1z : ℤ[X] := 2 + 2 * X + X ^ 2
noncomputable def Q011V1z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q011C1z : ℤ[X] := 1 + X + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q011_coprime_R1 : IsCoprime Q011 (Q011R1 - X) := by
  have hZ : Q011U1z * Q011z + Q011V1z * (Q011R1z - X) =
      1 + 3 * Q011C1z := by
    simp only [Q011U1z, Q011V1z, Q011z, Q011R1z, Q011C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q011U1z, Polynomial.map I3 Q011V1z, hm⟩

theorem Q011_coprime_1 : IsCoprime Q011 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q011_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q011R1 - X) + Q011 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q011_coprime_R1

noncomputable def Q011U3z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 7
noncomputable def Q011V3z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q011C3z : ℤ[X] := 1 + 2 * X + 4 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + 5 * X ^ 7 + 7 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 5 * X ^ 11 + 4 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15 + 2 * X ^ 16

theorem Q011_coprime_R3 : IsCoprime Q011 (Q011R3 - X) := by
  have hZ : Q011U3z * Q011z + Q011V3z * (Q011R3z - X) =
      1 + 3 * Q011C3z := by
    simp only [Q011U3z, Q011V3z, Q011z, Q011R3z, Q011C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q011U3z, Polynomial.map I3 Q011V3z, hm⟩

theorem Q011_coprime_3 : IsCoprime Q011 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q011_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q011R3 - X) + Q011 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q011_coprime_R3

theorem Q011_irreducible : Irreducible Q011 := by
  refine irreducible_of_rabin3 (f := Q011) Q011_deg (by norm_num : 0 < 9)
    Q011_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q011_coprime_1
  · norm_num at hm
  · simpa using Q011_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q011sz : ℤ[X] := 1 + X ^ 3 + X ^ 9
noncomputable def Q011Iz : ℤ[X] := 1 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8

theorem S1_2_add_Q011 :
    S1_2 + Q011 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q011z = Q011sz - S1_2z + 3 * Q011Iz := by
    unfold Q011z Q011sz S1_2z Q011Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (1 : ZMod 3) (1 : ZMod 3)]
  unfold Q011 S1_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q011sz, Polynomial.C_ofNat] <;> ring

theorem cover_011 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S1_2, Q011, S1_2_monic, S1_2_deg, S1_2_irreducible,
    Q011_monic, Q011_deg, Q011_irreducible, S1_2_add_Q011⟩

-- ---------- target (0,1,2): template T1 shift 0 ----------
noncomputable def Q012z : ℤ[X] := 1 + X ^ 2 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q012 : (ZMod 3)[X] := Polynomial.map I3 Q012z

theorem Q012z_monic : Q012z.Monic := by
  unfold Q012z
  rw [show (1 + X ^ 2 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X ^ 2 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q012z_deg : Q012z.natDegree = 9 := by
  unfold Q012z
  compute_degree!

theorem Q012_monic : Q012.Monic := by
  unfold Q012
  exact Q012z_monic.map I3

theorem Q012_deg : Q012.natDegree = 9 := by
  unfold Q012
  rw [natDegree_map_I3 Q012z_monic, Q012z_deg]

noncomputable def Q012R0z : ℤ[X] := X
noncomputable def Q012R0 : (ZMod 3)[X] := Polynomial.map I3 Q012R0z
noncomputable def Q012R1z : ℤ[X] := X ^ 3
noncomputable def Q012R1 : (ZMod 3)[X] := Polynomial.map I3 Q012R1z
noncomputable def Q012R2z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def Q012R2 : (ZMod 3)[X] := Polynomial.map I3 Q012R2z
noncomputable def Q012R3z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q012R3 : (ZMod 3)[X] := Polynomial.map I3 Q012R3z
noncomputable def Q012R4z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q012R4 : (ZMod 3)[X] := Polynomial.map I3 Q012R4z
noncomputable def Q012R5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q012R5 : (ZMod 3)[X] := Polynomial.map I3 Q012R5z
noncomputable def Q012R6z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7
noncomputable def Q012R6 : (ZMod 3)[X] := Polynomial.map I3 Q012R6z
noncomputable def Q012R7z : ℤ[X] := 1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q012R7 : (ZMod 3)[X] := Polynomial.map I3 Q012R7z
noncomputable def Q012R8z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q012R8 : (ZMod 3)[X] := Polynomial.map I3 Q012R8z
noncomputable def Q012R9z : ℤ[X] := X
noncomputable def Q012R9 : (ZMod 3)[X] := Polynomial.map I3 Q012R9z

noncomputable def Q012Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q012Q0 : (ZMod 3)[X] := Polynomial.map I3 Q012Q0z
noncomputable def Q012E0z : ℤ[X] := (0 : ℤ[X])

theorem Q012_step_0 :
    Q012 ∣ Q012R0 ^ 3 - Q012R1 := by
  have hZ : Q012R0z ^ 3 = Q012z * Q012Q0z + Q012R1z + 3 * Q012E0z := by
    simp only [Q012R0z, Q012z, Q012Q0z, Q012R1z, Q012E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q0, ?_⟩
  change (Polynomial.map I3 Q012R0z) ^ 3 - Polynomial.map I3 Q012R1z =
    Q012 * Polynomial.map I3 Q012Q0z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q1z : ℤ[X] := 1
noncomputable def Q012Q1 : (ZMod 3)[X] := Polynomial.map I3 Q012Q1z
noncomputable def Q012E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 4 - X ^ 7 - X ^ 8

theorem Q012_step_1 :
    Q012 ∣ Q012R1 ^ 3 - Q012R2 := by
  have hZ : Q012R1z ^ 3 = Q012z * Q012Q1z + Q012R2z + 3 * Q012E1z := by
    simp only [Q012R1z, Q012z, Q012Q1z, Q012R2z, Q012E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q1, ?_⟩
  change (Polynomial.map I3 Q012R1z) ^ 3 - Polynomial.map I3 Q012R2z =
    Q012 * Polynomial.map I3 Q012Q1z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q2z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q012Q2 : (ZMod 3)[X] := Polynomial.map I3 Q012Q2z
noncomputable def Q012E2z : ℤ[X] := 2 - X + 7 * X ^ 2 - X ^ 3 + 15 * X ^ 4 - 2 * X ^ 5 + 17 * X ^ 6 + 2 * X ^ 7 + 16 * X ^ 8 + 4 * X ^ 9 + 13 * X ^ 10 + 9 * X ^ 11 + 12 * X ^ 12 + 5 * X ^ 13 + 7 * X ^ 14 + 4 * X ^ 15 + 4 * X ^ 16 + X ^ 17 + 3 * X ^ 18 + 3 * X ^ 19 - 2 * X ^ 21 - X ^ 22

theorem Q012_step_2 :
    Q012 ∣ Q012R2 ^ 3 - Q012R3 := by
  have hZ : Q012R2z ^ 3 = Q012z * Q012Q2z + Q012R3z + 3 * Q012E2z := by
    simp only [Q012R2z, Q012z, Q012Q2z, Q012R3z, Q012E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q2, ?_⟩
  change (Polynomial.map I3 Q012R2z) ^ 3 - Polynomial.map I3 Q012R3z =
    Q012 * Polynomial.map I3 Q012Q2z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q3z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 8 + 2 * X ^ 10 + X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q012Q3 : (ZMod 3)[X] := Polynomial.map I3 Q012Q3z
noncomputable def Q012E3z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 6 * X ^ 6 + 8 * X ^ 7 + 10 * X ^ 8 + 9 * X ^ 9 + 10 * X ^ 10 + 15 * X ^ 11 + 15 * X ^ 12 + 18 * X ^ 13 + 18 * X ^ 14 + 16 * X ^ 15 + 18 * X ^ 16 + 9 * X ^ 17 + 12 * X ^ 18 + 14 * X ^ 19 + 7 * X ^ 20 + 6 * X ^ 21 + 5 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q012_step_3 :
    Q012 ∣ Q012R3 ^ 3 - Q012R4 := by
  have hZ : Q012R3z ^ 3 = Q012z * Q012Q3z + Q012R4z + 3 * Q012E3z := by
    simp only [Q012R3z, Q012z, Q012Q3z, Q012R4z, Q012E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q3, ?_⟩
  change (Polynomial.map I3 Q012R3z) ^ 3 - Polynomial.map I3 Q012R4z =
    Q012 * Polynomial.map I3 Q012Q3z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q012Q4 : (ZMod 3)[X] := Polynomial.map I3 Q012Q4z
noncomputable def Q012E4z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - X ^ 5 + X ^ 6 - 2 * X ^ 7 + 6 * X ^ 8 - 4 * X ^ 9 + 10 * X ^ 10 + 16 * X ^ 12 + 5 * X ^ 13 + 19 * X ^ 14 + 5 * X ^ 15 + 17 * X ^ 16 + 9 * X ^ 17 + 15 * X ^ 18 + 6 * X ^ 19 + 9 * X ^ 20 + 2 * X ^ 21 + 3 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q012_step_4 :
    Q012 ∣ Q012R4 ^ 3 - Q012R5 := by
  have hZ : Q012R4z ^ 3 = Q012z * Q012Q4z + Q012R5z + 3 * Q012E4z := by
    simp only [Q012R4z, Q012z, Q012Q4z, Q012R5z, Q012E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q4, ?_⟩
  change (Polynomial.map I3 Q012R4z) ^ 3 - Polynomial.map I3 Q012R5z =
    Q012 * Polynomial.map I3 Q012Q4z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q5z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q012Q5 : (ZMod 3)[X] := Polynomial.map I3 Q012Q5z
noncomputable def Q012E5z : ℤ[X] := 2 + 7 * X + 7 * X ^ 2 + 9 * X ^ 3 + 19 * X ^ 4 + 19 * X ^ 5 + 23 * X ^ 6 + 31 * X ^ 7 + 29 * X ^ 8 + 27 * X ^ 9 + 27 * X ^ 10 + 25 * X ^ 11 + 20 * X ^ 12 + 20 * X ^ 13 + 15 * X ^ 14 + 11 * X ^ 15 + 7 * X ^ 16 + 4 * X ^ 17 + X ^ 18

theorem Q012_step_5 :
    Q012 ∣ Q012R5 ^ 3 - Q012R6 := by
  have hZ : Q012R5z ^ 3 = Q012z * Q012Q5z + Q012R6z + 3 * Q012E5z := by
    simp only [Q012R5z, Q012z, Q012Q5z, Q012R6z, Q012E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q5, ?_⟩
  change (Polynomial.map I3 Q012R5z) ^ 3 - Polynomial.map I3 Q012R6z =
    Q012 * Polynomial.map I3 Q012Q5z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q6z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q012Q6 : (ZMod 3)[X] := Polynomial.map I3 Q012Q6z
noncomputable def Q012E6z : ℤ[X] := 2 + 8 * X + 15 * X ^ 2 + 26 * X ^ 3 + 34 * X ^ 4 + 38 * X ^ 5 + 40 * X ^ 6 + 42 * X ^ 7 + 40 * X ^ 8 + 38 * X ^ 9 + 34 * X ^ 10 + 26 * X ^ 11 + 18 * X ^ 12 + 14 * X ^ 13 + 10 * X ^ 14 + 8 * X ^ 15 + 6 * X ^ 16 + 2 * X ^ 17 - X ^ 18 - X ^ 19

theorem Q012_step_6 :
    Q012 ∣ Q012R6 ^ 3 - Q012R7 := by
  have hZ : Q012R6z ^ 3 = Q012z * Q012Q6z + Q012R7z + 3 * Q012E6z := by
    simp only [Q012R6z, Q012z, Q012Q6z, Q012R7z, Q012E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q6, ?_⟩
  change (Polynomial.map I3 Q012R6z) ^ 3 - Polynomial.map I3 Q012R7z =
    Q012 * Polynomial.map I3 Q012Q6z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q7z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9
noncomputable def Q012Q7 : (ZMod 3)[X] := Polynomial.map I3 Q012Q7z
noncomputable def Q012E7z : ℤ[X] := (-1) - 2 * X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 - 3 * X ^ 7 - 2 * X ^ 8 + X ^ 9 + 4 * X ^ 10 + 5 * X ^ 11 + 3 * X ^ 12 + 4 * X ^ 14 + 8 * X ^ 15 + 9 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem Q012_step_7 :
    Q012 ∣ Q012R7 ^ 3 - Q012R8 := by
  have hZ : Q012R7z ^ 3 = Q012z * Q012Q7z + Q012R8z + 3 * Q012E7z := by
    simp only [Q012R7z, Q012z, Q012Q7z, Q012R8z, Q012E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q7, ?_⟩
  change (Polynomial.map I3 Q012R7z) ^ 3 - Polynomial.map I3 Q012R8z =
    Q012 * Polynomial.map I3 Q012Q7z
  rw [hm]
  unfold Q012
  ring

noncomputable def Q012Q8z : ℤ[X] := 2 + 2 * X + X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q012Q8 : (ZMod 3)[X] := Polynomial.map I3 Q012Q8z
noncomputable def Q012E8z : ℤ[X] := 2 - X + 7 * X ^ 2 + 3 * X ^ 3 + 15 * X ^ 4 + 11 * X ^ 5 + 28 * X ^ 6 + 26 * X ^ 7 + 39 * X ^ 8 + 41 * X ^ 9 + 53 * X ^ 10 + 55 * X ^ 11 + 61 * X ^ 12 + 61 * X ^ 13 + 60 * X ^ 14 + 54 * X ^ 15 + 48 * X ^ 16 + 39 * X ^ 17 + 31 * X ^ 18 + 22 * X ^ 19 + 15 * X ^ 20 + 9 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q012_step_8 :
    Q012 ∣ Q012R8 ^ 3 - Q012R9 := by
  have hZ : Q012R8z ^ 3 = Q012z * Q012Q8z + Q012R9z + 3 * Q012E8z := by
    simp only [Q012R8z, Q012z, Q012Q8z, Q012R9z, Q012E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q012Q8, ?_⟩
  change (Polynomial.map I3 Q012R8z) ^ 3 - Polynomial.map I3 Q012R9z =
    Q012 * Polynomial.map I3 Q012Q8z
  rw [hm]
  unfold Q012
  ring

theorem Q012_chain_0 : Q012 ∣ X ^ (3 ^ 0) - Q012R0 := by
  have hR0 : Q012R0 = X := by
    unfold Q012R0
    simp [Q012R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q012

theorem Q012_chain_1 : Q012 ∣ X ^ (3 ^ 1) - Q012R1 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 0)
    (R := Q012R0) (R' := Q012R1) Q012_chain_0 Q012_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_2 : Q012 ∣ X ^ (3 ^ 2) - Q012R2 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 1)
    (R := Q012R1) (R' := Q012R2) Q012_chain_1 Q012_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_3 : Q012 ∣ X ^ (3 ^ 3) - Q012R3 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 2)
    (R := Q012R2) (R' := Q012R3) Q012_chain_2 Q012_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_4 : Q012 ∣ X ^ (3 ^ 4) - Q012R4 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 3)
    (R := Q012R3) (R' := Q012R4) Q012_chain_3 Q012_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_5 : Q012 ∣ X ^ (3 ^ 5) - Q012R5 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 4)
    (R := Q012R4) (R' := Q012R5) Q012_chain_4 Q012_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_6 : Q012 ∣ X ^ (3 ^ 6) - Q012R6 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 5)
    (R := Q012R5) (R' := Q012R6) Q012_chain_5 Q012_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_7 : Q012 ∣ X ^ (3 ^ 7) - Q012R7 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 6)
    (R := Q012R6) (R' := Q012R7) Q012_chain_6 Q012_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_8 : Q012 ∣ X ^ (3 ^ 8) - Q012R8 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 7)
    (R := Q012R7) (R' := Q012R8) Q012_chain_7 Q012_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_chain_9 : Q012 ∣ X ^ (3 ^ 9) - Q012R9 := by
  have h := dvd_pow_three_step (f := Q012) (n := 3 ^ 8)
    (R := Q012R8) (R' := Q012R9) Q012_chain_8 Q012_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q012_dvd_X_pow_sub_X : Q012 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q012_chain_9
  have hR : Q012R9 = X := by
    unfold Q012R9
    simp [Q012R9z]
  rw [hR] at h
  exact h

noncomputable def Q012U1z : ℤ[X] := 1 + X ^ 2
noncomputable def Q012V1z : ℤ[X] := 2 * X + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q012C1z : ℤ[X] := X ^ 4 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11

theorem Q012_coprime_R1 : IsCoprime Q012 (Q012R1 - X) := by
  have hZ : Q012U1z * Q012z + Q012V1z * (Q012R1z - X) =
      1 + 3 * Q012C1z := by
    simp only [Q012U1z, Q012V1z, Q012z, Q012R1z, Q012C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q012U1z, Polynomial.map I3 Q012V1z, hm⟩

theorem Q012_coprime_1 : IsCoprime Q012 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q012_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q012R1 - X) + Q012 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q012_coprime_R1

noncomputable def Q012U3z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7
noncomputable def Q012V3z : ℤ[X] := 1 + X + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q012C3z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 5 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 6 * X ^ 11 + 3 * X ^ 12 + 5 * X ^ 13 + 4 * X ^ 14 + 3 * X ^ 15 + 2 * X ^ 16

theorem Q012_coprime_R3 : IsCoprime Q012 (Q012R3 - X) := by
  have hZ : Q012U3z * Q012z + Q012V3z * (Q012R3z - X) =
      1 + 3 * Q012C3z := by
    simp only [Q012U3z, Q012V3z, Q012z, Q012R3z, Q012C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q012U3z, Polynomial.map I3 Q012V3z, hm⟩

theorem Q012_coprime_3 : IsCoprime Q012 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q012_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q012R3 - X) + Q012 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q012_coprime_R3

theorem Q012_irreducible : Irreducible Q012 := by
  refine irreducible_of_rabin3 (f := Q012) Q012_deg (by norm_num : 0 < 9)
    Q012_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q012_coprime_1
  · norm_num at hm
  · simpa using Q012_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q012sz : ℤ[X] := 2 + X ^ 3 + X ^ 9
noncomputable def Q012Iz : ℤ[X] := X ^ 2 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q012 :
    S1_0 + Q012 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q012z = Q012sz - S1_0z + 3 * Q012Iz := by
    unfold Q012z Q012sz S1_0z Q012Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (1 : ZMod 3) (2 : ZMod 3)]
  unfold Q012 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q012sz, Polynomial.C_ofNat] <;> ring

theorem cover_012 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q012, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q012_monic, Q012_deg, Q012_irreducible, S1_0_add_Q012⟩

-- ---------- target (0,2,0): template T2 shift 0 ----------
noncomputable def Q020z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q020 : (ZMod 3)[X] := Polynomial.map I3 Q020z

theorem Q020z_monic : Q020z.Monic := by
  unfold Q020z
  rw [show (2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q020z_deg : Q020z.natDegree = 9 := by
  unfold Q020z
  compute_degree!

theorem Q020_monic : Q020.Monic := by
  unfold Q020
  exact Q020z_monic.map I3

theorem Q020_deg : Q020.natDegree = 9 := by
  unfold Q020
  rw [natDegree_map_I3 Q020z_monic, Q020z_deg]

noncomputable def Q020R0z : ℤ[X] := X
noncomputable def Q020R0 : (ZMod 3)[X] := Polynomial.map I3 Q020R0z
noncomputable def Q020R1z : ℤ[X] := X ^ 3
noncomputable def Q020R1 : (ZMod 3)[X] := Polynomial.map I3 Q020R1z
noncomputable def Q020R2z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q020R2 : (ZMod 3)[X] := Polynomial.map I3 Q020R2z
noncomputable def Q020R3z : ℤ[X] := X + X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q020R3 : (ZMod 3)[X] := Polynomial.map I3 Q020R3z
noncomputable def Q020R4z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q020R4 : (ZMod 3)[X] := Polynomial.map I3 Q020R4z
noncomputable def Q020R5z : ℤ[X] := 2 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 8
noncomputable def Q020R5 : (ZMod 3)[X] := Polynomial.map I3 Q020R5z
noncomputable def Q020R6z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7
noncomputable def Q020R6 : (ZMod 3)[X] := Polynomial.map I3 Q020R6z
noncomputable def Q020R7z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 7 + X ^ 8
noncomputable def Q020R7 : (ZMod 3)[X] := Polynomial.map I3 Q020R7z
noncomputable def Q020R8z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 6 + X ^ 8
noncomputable def Q020R8 : (ZMod 3)[X] := Polynomial.map I3 Q020R8z
noncomputable def Q020R9z : ℤ[X] := X
noncomputable def Q020R9 : (ZMod 3)[X] := Polynomial.map I3 Q020R9z

noncomputable def Q020Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q020Q0 : (ZMod 3)[X] := Polynomial.map I3 Q020Q0z
noncomputable def Q020E0z : ℤ[X] := (0 : ℤ[X])

theorem Q020_step_0 :
    Q020 ∣ Q020R0 ^ 3 - Q020R1 := by
  have hZ : Q020R0z ^ 3 = Q020z * Q020Q0z + Q020R1z + 3 * Q020E0z := by
    simp only [Q020R0z, Q020z, Q020Q0z, Q020R1z, Q020E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q0, ?_⟩
  change (Polynomial.map I3 Q020R0z) ^ 3 - Polynomial.map I3 Q020R1z =
    Q020 * Polynomial.map I3 Q020Q0z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q1z : ℤ[X] := 1
noncomputable def Q020Q1 : (ZMod 3)[X] := Polynomial.map I3 Q020Q1z
noncomputable def Q020E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q020_step_1 :
    Q020 ∣ Q020R1 ^ 3 - Q020R2 := by
  have hZ : Q020R1z ^ 3 = Q020z * Q020Q1z + Q020R2z + 3 * Q020E1z := by
    simp only [Q020R1z, Q020z, Q020Q1z, Q020R2z, Q020E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q1, ?_⟩
  change (Polynomial.map I3 Q020R1z) ^ 3 - Polynomial.map I3 Q020R2z =
    Q020 * Polynomial.map I3 Q020Q1z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q2z : ℤ[X] := 2 + X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 10 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q020Q2 : (ZMod 3)[X] := Polynomial.map I3 Q020Q2z
noncomputable def Q020E2z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - X ^ 6 - 2 * X ^ 7 + 3 * X ^ 9 + 5 * X ^ 10 + 10 * X ^ 11 + 12 * X ^ 12 + 13 * X ^ 13 + 17 * X ^ 14 + 20 * X ^ 15 + 23 * X ^ 16 + 22 * X ^ 17 + 19 * X ^ 18 + 15 * X ^ 19 + 9 * X ^ 20 + 4 * X ^ 21 + X ^ 22

theorem Q020_step_2 :
    Q020 ∣ Q020R2 ^ 3 - Q020R3 := by
  have hZ : Q020R2z ^ 3 = Q020z * Q020Q2z + Q020R3z + 3 * Q020E2z := by
    simp only [Q020R2z, Q020z, Q020Q2z, Q020R3z, Q020E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q2, ?_⟩
  change (Polynomial.map I3 Q020R2z) ^ 3 - Polynomial.map I3 Q020R3z =
    Q020 * Polynomial.map I3 Q020Q2z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q3z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q020Q3 : (ZMod 3)[X] := Polynomial.map I3 Q020Q3z
noncomputable def Q020E3z : ℤ[X] := (-1) - 2 * X - X ^ 2 - X ^ 3 - 3 * X ^ 4 - 3 * X ^ 5 - X ^ 6 - X ^ 7 + X ^ 8 + X ^ 9 + 6 * X ^ 10 + 10 * X ^ 11 + 9 * X ^ 12 + 13 * X ^ 13 + 19 * X ^ 14 + 17 * X ^ 15 + 16 * X ^ 16 + 20 * X ^ 17 + 16 * X ^ 18 + 10 * X ^ 19 + 11 * X ^ 20 + 9 * X ^ 21 + 3 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q020_step_3 :
    Q020 ∣ Q020R3 ^ 3 - Q020R4 := by
  have hZ : Q020R3z ^ 3 = Q020z * Q020Q3z + Q020R4z + 3 * Q020E3z := by
    simp only [Q020R3z, Q020z, Q020Q3z, Q020R4z, Q020E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q3, ?_⟩
  change (Polynomial.map I3 Q020R3z) ^ 3 - Polynomial.map I3 Q020R4z =
    Q020 * Polynomial.map I3 Q020Q3z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q020Q4 : (ZMod 3)[X] := Polynomial.map I3 Q020Q4z
noncomputable def Q020E4z : ℤ[X] := (-1) + X + 3 * X ^ 2 + 6 * X ^ 3 + 13 * X ^ 4 + 19 * X ^ 5 + 27 * X ^ 6 + 37 * X ^ 7 + 49 * X ^ 8 + 55 * X ^ 9 + 61 * X ^ 10 + 66 * X ^ 11 + 63 * X ^ 12 + 63 * X ^ 13 + 58 * X ^ 14 + 44 * X ^ 15 + 35 * X ^ 16 + 28 * X ^ 17 + 16 * X ^ 18 + 9 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21

theorem Q020_step_4 :
    Q020 ∣ Q020R4 ^ 3 - Q020R5 := by
  have hZ : Q020R4z ^ 3 = Q020z * Q020Q4z + Q020R5z + 3 * Q020E4z := by
    simp only [Q020R4z, Q020z, Q020Q4z, Q020R5z, Q020E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q4, ?_⟩
  change (Polynomial.map I3 Q020R4z) ^ 3 - Polynomial.map I3 Q020R5z =
    Q020 * Polynomial.map I3 Q020Q4z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q020Q5 : (ZMod 3)[X] := Polynomial.map I3 Q020Q5z
noncomputable def Q020E5z : ℤ[X] := 2 + 2 * X + 8 * X ^ 2 + 15 * X ^ 3 + 14 * X ^ 4 + 23 * X ^ 5 + 19 * X ^ 6 + 16 * X ^ 7 + 20 * X ^ 8 + 9 * X ^ 9 + 13 * X ^ 10 + 12 * X ^ 11 + 5 * X ^ 12 + 8 * X ^ 13 - 2 * X ^ 15 - 5 * X ^ 17 - 3 * X ^ 18 - 3 * X ^ 19 - 4 * X ^ 20 - 2 * X ^ 21 - 2 * X ^ 22 - X ^ 23

theorem Q020_step_5 :
    Q020 ∣ Q020R5 ^ 3 - Q020R6 := by
  have hZ : Q020R5z ^ 3 = Q020z * Q020Q5z + Q020R6z + 3 * Q020E5z := by
    simp only [Q020R5z, Q020z, Q020Q5z, Q020R6z, Q020E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q5, ?_⟩
  change (Polynomial.map I3 Q020R5z) ^ 3 - Polynomial.map I3 Q020R6z =
    Q020 * Polynomial.map I3 Q020Q5z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q6z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q020Q6 : (ZMod 3)[X] := Polynomial.map I3 Q020Q6z
noncomputable def Q020E6z : ℤ[X] := (-1) - 2 * X - X ^ 2 + 2 * X ^ 3 + 6 * X ^ 4 + 13 * X ^ 5 + 25 * X ^ 6 + 30 * X ^ 7 + 36 * X ^ 8 + 43 * X ^ 9 + 45 * X ^ 10 + 50 * X ^ 11 + 40 * X ^ 12 + 33 * X ^ 13 + 29 * X ^ 14 + 19 * X ^ 15 + 15 * X ^ 16 + 7 * X ^ 17 + 2 * X ^ 18 + 2 * X ^ 19 + X ^ 20

theorem Q020_step_6 :
    Q020 ∣ Q020R6 ^ 3 - Q020R7 := by
  have hZ : Q020R6z ^ 3 = Q020z * Q020Q6z + Q020R7z + 3 * Q020E6z := by
    simp only [Q020R6z, Q020z, Q020Q6z, Q020R7z, Q020E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q6, ?_⟩
  change (Polynomial.map I3 Q020R6z) ^ 3 - Polynomial.map I3 Q020R7z =
    Q020 * Polynomial.map I3 Q020Q6z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q7z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q020Q7 : (ZMod 3)[X] := Polynomial.map I3 Q020Q7z
noncomputable def Q020E7z : ℤ[X] := (-1) + 2 * X + 3 * X ^ 2 + 5 * X ^ 3 + 3 * X ^ 4 - X ^ 5 - 4 * X ^ 6 - 3 * X ^ 7 - X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 - X ^ 11 - 5 * X ^ 12 - 7 * X ^ 13 - 4 * X ^ 14 + 2 * X ^ 16 - 2 * X ^ 18 - 2 * X ^ 19 - 2 * X ^ 20 - 2 * X ^ 21 - X ^ 22

theorem Q020_step_7 :
    Q020 ∣ Q020R7 ^ 3 - Q020R8 := by
  have hZ : Q020R7z ^ 3 = Q020z * Q020Q7z + Q020R8z + 3 * Q020E7z := by
    simp only [Q020R7z, Q020z, Q020Q7z, Q020R8z, Q020E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q7, ?_⟩
  change (Polynomial.map I3 Q020R7z) ^ 3 - Polynomial.map I3 Q020R8z =
    Q020 * Polynomial.map I3 Q020Q7z
  rw [hm]
  unfold Q020
  ring

noncomputable def Q020Q8z : ℤ[X] := 1 + X + 2 * X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q020Q8 : (ZMod 3)[X] := Polynomial.map I3 Q020Q8z
noncomputable def Q020E8z : ℤ[X] := 2 - X + 8 * X ^ 2 + 2 * X ^ 3 + 6 * X ^ 4 + 7 * X ^ 5 + 10 * X ^ 6 + X ^ 7 + 18 * X ^ 8 + 5 * X ^ 9 + 12 * X ^ 10 + 7 * X ^ 11 + 9 * X ^ 12 - X ^ 13 + 12 * X ^ 14 - 2 * X ^ 15 + 4 * X ^ 16 - 2 * X ^ 17 - X ^ 18 - 4 * X ^ 19 - 3 * X ^ 21 - X ^ 23

theorem Q020_step_8 :
    Q020 ∣ Q020R8 ^ 3 - Q020R9 := by
  have hZ : Q020R8z ^ 3 = Q020z * Q020Q8z + Q020R9z + 3 * Q020E8z := by
    simp only [Q020R8z, Q020z, Q020Q8z, Q020R9z, Q020E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q020Q8, ?_⟩
  change (Polynomial.map I3 Q020R8z) ^ 3 - Polynomial.map I3 Q020R9z =
    Q020 * Polynomial.map I3 Q020Q8z
  rw [hm]
  unfold Q020
  ring

theorem Q020_chain_0 : Q020 ∣ X ^ (3 ^ 0) - Q020R0 := by
  have hR0 : Q020R0 = X := by
    unfold Q020R0
    simp [Q020R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q020

theorem Q020_chain_1 : Q020 ∣ X ^ (3 ^ 1) - Q020R1 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 0)
    (R := Q020R0) (R' := Q020R1) Q020_chain_0 Q020_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_2 : Q020 ∣ X ^ (3 ^ 2) - Q020R2 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 1)
    (R := Q020R1) (R' := Q020R2) Q020_chain_1 Q020_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_3 : Q020 ∣ X ^ (3 ^ 3) - Q020R3 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 2)
    (R := Q020R2) (R' := Q020R3) Q020_chain_2 Q020_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_4 : Q020 ∣ X ^ (3 ^ 4) - Q020R4 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 3)
    (R := Q020R3) (R' := Q020R4) Q020_chain_3 Q020_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_5 : Q020 ∣ X ^ (3 ^ 5) - Q020R5 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 4)
    (R := Q020R4) (R' := Q020R5) Q020_chain_4 Q020_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_6 : Q020 ∣ X ^ (3 ^ 6) - Q020R6 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 5)
    (R := Q020R5) (R' := Q020R6) Q020_chain_5 Q020_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_7 : Q020 ∣ X ^ (3 ^ 7) - Q020R7 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 6)
    (R := Q020R6) (R' := Q020R7) Q020_chain_6 Q020_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_8 : Q020 ∣ X ^ (3 ^ 8) - Q020R8 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 7)
    (R := Q020R7) (R' := Q020R8) Q020_chain_7 Q020_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_chain_9 : Q020 ∣ X ^ (3 ^ 9) - Q020R9 := by
  have h := dvd_pow_three_step (f := Q020) (n := 3 ^ 8)
    (R := Q020R8) (R' := Q020R9) Q020_chain_8 Q020_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q020_dvd_X_pow_sub_X : Q020 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q020_chain_9
  have hR : Q020R9 = X := by
    unfold Q020R9
    simp [Q020R9z]
  rw [hR] at h
  exact h

noncomputable def Q020U1z : ℤ[X] := 2 + 2 * X ^ 2
noncomputable def Q020V1z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q020C1z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q020_coprime_R1 : IsCoprime Q020 (Q020R1 - X) := by
  have hZ : Q020U1z * Q020z + Q020V1z * (Q020R1z - X) =
      1 + 3 * Q020C1z := by
    simp only [Q020U1z, Q020V1z, Q020z, Q020R1z, Q020C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q020U1z, Polynomial.map I3 Q020V1z, hm⟩

theorem Q020_coprime_1 : IsCoprime Q020 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q020_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q020R1 - X) + Q020 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q020_coprime_R1

noncomputable def Q020U3z : ℤ[X] := 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q020V3z : ℤ[X] := 2 * X + X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q020C3z : ℤ[X] := 1 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + 6 * X ^ 7 + 5 * X ^ 8 + 7 * X ^ 9 + 7 * X ^ 10 + 6 * X ^ 11 + 7 * X ^ 12 + 7 * X ^ 13 + 5 * X ^ 14 + 4 * X ^ 15 + 2 * X ^ 16

theorem Q020_coprime_R3 : IsCoprime Q020 (Q020R3 - X) := by
  have hZ : Q020U3z * Q020z + Q020V3z * (Q020R3z - X) =
      1 + 3 * Q020C3z := by
    simp only [Q020U3z, Q020V3z, Q020z, Q020R3z, Q020C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q020U3z, Polynomial.map I3 Q020V3z, hm⟩

theorem Q020_coprime_3 : IsCoprime Q020 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q020_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q020R3 - X) + Q020 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q020_coprime_R3

theorem Q020_irreducible : Irreducible Q020 := by
  refine irreducible_of_rabin3 (f := Q020) Q020_deg (by norm_num : 0 < 9)
    Q020_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q020_coprime_1
  · norm_num at hm
  · simpa using Q020_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q020sz : ℤ[X] := 2 * X ^ 3 + X ^ 9
noncomputable def Q020Iz : ℤ[X] := 1 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8

theorem S2_0_add_Q020 :
    S2_0 + Q020 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q020z = Q020sz - S2_0z + 3 * Q020Iz := by
    unfold Q020z Q020sz S2_0z Q020Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (2 : ZMod 3) (0 : ZMod 3)]
  unfold Q020 S2_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q020sz, Polynomial.C_ofNat] <;> ring

theorem cover_020 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S2_0, Q020, S2_0_monic, S2_0_deg, S2_0_irreducible,
    Q020_monic, Q020_deg, Q020_irreducible, S2_0_add_Q020⟩

-- ---------- target (0,2,1): template T4 shift 0 ----------
noncomputable def Q021z : ℤ[X] := 2 + 2 * X ^ 3 + X ^ 6 + 2 * X ^ 8 + X ^ 9
noncomputable def Q021 : (ZMod 3)[X] := Polynomial.map I3 Q021z

theorem Q021z_monic : Q021z.Monic := by
  unfold Q021z
  rw [show (2 + 2 * X ^ 3 + X ^ 6 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + 2 * X ^ 3 + X ^ 6 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q021z_deg : Q021z.natDegree = 9 := by
  unfold Q021z
  compute_degree!

theorem Q021_monic : Q021.Monic := by
  unfold Q021
  exact Q021z_monic.map I3

theorem Q021_deg : Q021.natDegree = 9 := by
  unfold Q021
  rw [natDegree_map_I3 Q021z_monic, Q021z_deg]

noncomputable def Q021R0z : ℤ[X] := X
noncomputable def Q021R0 : (ZMod 3)[X] := Polynomial.map I3 Q021R0z
noncomputable def Q021R1z : ℤ[X] := X ^ 3
noncomputable def Q021R1 : (ZMod 3)[X] := Polynomial.map I3 Q021R1z
noncomputable def Q021R2z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 6 + X ^ 8
noncomputable def Q021R2 : (ZMod 3)[X] := Polynomial.map I3 Q021R2z
noncomputable def Q021R3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 5 + X ^ 7 + X ^ 8
noncomputable def Q021R3 : (ZMod 3)[X] := Polynomial.map I3 Q021R3z
noncomputable def Q021R4z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 7 + X ^ 8
noncomputable def Q021R4 : (ZMod 3)[X] := Polynomial.map I3 Q021R4z
noncomputable def Q021R5z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 8
noncomputable def Q021R5 : (ZMod 3)[X] := Polynomial.map I3 Q021R5z
noncomputable def Q021R6z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q021R6 : (ZMod 3)[X] := Polynomial.map I3 Q021R6z
noncomputable def Q021R7z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q021R7 : (ZMod 3)[X] := Polynomial.map I3 Q021R7z
noncomputable def Q021R8z : ℤ[X] := X + 2 * X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7
noncomputable def Q021R8 : (ZMod 3)[X] := Polynomial.map I3 Q021R8z
noncomputable def Q021R9z : ℤ[X] := X
noncomputable def Q021R9 : (ZMod 3)[X] := Polynomial.map I3 Q021R9z

noncomputable def Q021Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q021Q0 : (ZMod 3)[X] := Polynomial.map I3 Q021Q0z
noncomputable def Q021E0z : ℤ[X] := (0 : ℤ[X])

theorem Q021_step_0 :
    Q021 ∣ Q021R0 ^ 3 - Q021R1 := by
  have hZ : Q021R0z ^ 3 = Q021z * Q021Q0z + Q021R1z + 3 * Q021E0z := by
    simp only [Q021R0z, Q021z, Q021Q0z, Q021R1z, Q021E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q0, ?_⟩
  change (Polynomial.map I3 Q021R0z) ^ 3 - Polynomial.map I3 Q021R1z =
    Q021 * Polynomial.map I3 Q021Q0z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q1z : ℤ[X] := 1
noncomputable def Q021Q1 : (ZMod 3)[X] := Polynomial.map I3 Q021Q1z
noncomputable def Q021E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 6 - X ^ 8

theorem Q021_step_1 :
    Q021 ∣ Q021R1 ^ 3 - Q021R2 := by
  have hZ : Q021R1z ^ 3 = Q021z * Q021Q1z + Q021R2z + 3 * Q021E1z := by
    simp only [Q021R1z, Q021z, Q021Q1z, Q021R2z, Q021E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q1, ?_⟩
  change (Polynomial.map I3 Q021R1z) ^ 3 - Polynomial.map I3 Q021R2z =
    Q021 * Polynomial.map I3 Q021Q1z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q2z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q021Q2 : (ZMod 3)[X] := Polynomial.map I3 Q021Q2z
noncomputable def Q021E2z : ℤ[X] := -X - 2 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 + 3 * X ^ 6 - 2 * X ^ 7 + 3 * X ^ 9 - 3 * X ^ 10 + 4 * X ^ 12 - 2 * X ^ 13 + 3 * X ^ 14 + 3 * X ^ 15 + 2 * X ^ 17 + X ^ 18 - X ^ 19 + 3 * X ^ 20 - X ^ 21 + X ^ 22 - X ^ 23

theorem Q021_step_2 :
    Q021 ∣ Q021R2 ^ 3 - Q021R3 := by
  have hZ : Q021R2z ^ 3 = Q021z * Q021Q2z + Q021R3z + 3 * Q021E2z := by
    simp only [Q021R2z, Q021z, Q021Q2z, Q021R3z, Q021E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q2, ?_⟩
  change (Polynomial.map I3 Q021R2z) ^ 3 - Polynomial.map I3 Q021R3z =
    Q021 * Polynomial.map I3 Q021Q2z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q3z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q021Q3 : (ZMod 3)[X] := Polynomial.map I3 Q021Q3z
noncomputable def Q021E3z : ℤ[X] := (-1) + 3 * X ^ 2 + X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 + 9 * X ^ 7 + 8 * X ^ 8 + 11 * X ^ 9 + 10 * X ^ 10 + 10 * X ^ 11 + 13 * X ^ 12 + 4 * X ^ 13 + 11 * X ^ 14 + 10 * X ^ 15 + 3 * X ^ 16 + 7 * X ^ 17 + 3 * X ^ 18 + X ^ 19 + 3 * X ^ 20 + X ^ 21

theorem Q021_step_3 :
    Q021 ∣ Q021R3 ^ 3 - Q021R4 := by
  have hZ : Q021R3z ^ 3 = Q021z * Q021Q3z + Q021R4z + 3 * Q021E3z := by
    simp only [Q021R3z, Q021z, Q021Q3z, Q021R4z, Q021E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q3, ?_⟩
  change (Polynomial.map I3 Q021R3z) ^ 3 - Polynomial.map I3 Q021R4z =
    Q021 * Polynomial.map I3 Q021Q3z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q4z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q021Q4 : (ZMod 3)[X] := Polynomial.map I3 Q021Q4z
noncomputable def Q021E4z : ℤ[X] := (-1) - 2 * X - X ^ 2 - X ^ 3 - 2 * X ^ 4 + 4 * X ^ 7 + X ^ 8 + 9 * X ^ 9 + 5 * X ^ 10 + 17 * X ^ 11 + 12 * X ^ 12 + 16 * X ^ 13 + 14 * X ^ 14 + 13 * X ^ 15 + 13 * X ^ 16 + 9 * X ^ 17 + 6 * X ^ 18 + 5 * X ^ 19 + 4 * X ^ 20 + X ^ 21

theorem Q021_step_4 :
    Q021 ∣ Q021R4 ^ 3 - Q021R5 := by
  have hZ : Q021R4z ^ 3 = Q021z * Q021Q4z + Q021R5z + 3 * Q021E4z := by
    simp only [Q021R4z, Q021z, Q021Q4z, Q021R5z, Q021E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q4, ?_⟩
  change (Polynomial.map I3 Q021R4z) ^ 3 - Polynomial.map I3 Q021R5z =
    Q021 * Polynomial.map I3 Q021Q4z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q5z : ℤ[X] := 2 * X ^ 2 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q021Q5 : (ZMod 3)[X] := Polynomial.map I3 Q021Q5z
noncomputable def Q021E5z : ℤ[X] := 2 * X + 3 * X ^ 2 + 8 * X ^ 3 + 15 * X ^ 4 + 20 * X ^ 5 + 24 * X ^ 6 + 24 * X ^ 7 + 25 * X ^ 8 + 26 * X ^ 9 + 20 * X ^ 10 + 21 * X ^ 11 + 28 * X ^ 12 + 20 * X ^ 13 + 13 * X ^ 14 + 13 * X ^ 15 + 8 * X ^ 16 + 5 * X ^ 17 + X ^ 18 + 6 * X ^ 19 + 7 * X ^ 20 - 2 * X ^ 21 - 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q021_step_5 :
    Q021 ∣ Q021R5 ^ 3 - Q021R6 := by
  have hZ : Q021R5z ^ 3 = Q021z * Q021Q5z + Q021R6z + 3 * Q021E5z := by
    simp only [Q021R5z, Q021z, Q021Q5z, Q021R6z, Q021E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q5, ?_⟩
  change (Polynomial.map I3 Q021R5z) ^ 3 - Polynomial.map I3 Q021R6z =
    Q021 * Polynomial.map I3 Q021Q5z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q6z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7 + X ^ 11 + 2 * X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q021Q6 : (ZMod 3)[X] := Polynomial.map I3 Q021Q6z
noncomputable def Q021E6z : ℤ[X] := (-1) + 4 * X ^ 4 + 6 * X ^ 5 + 5 * X ^ 6 + 9 * X ^ 7 + 11 * X ^ 8 + 13 * X ^ 9 + 14 * X ^ 10 + 18 * X ^ 11 + 23 * X ^ 12 + 19 * X ^ 13 + 10 * X ^ 14 + 11 * X ^ 15 + 20 * X ^ 16 + 19 * X ^ 17 + 9 * X ^ 18 + 3 * X ^ 19 + 3 * X ^ 20 + 5 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q021_step_6 :
    Q021 ∣ Q021R6 ^ 3 - Q021R7 := by
  have hZ : Q021R6z ^ 3 = Q021z * Q021Q6z + Q021R7z + 3 * Q021E6z := by
    simp only [Q021R6z, Q021z, Q021Q6z, Q021R7z, Q021E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q6, ?_⟩
  change (Polynomial.map I3 Q021R6z) ^ 3 - Polynomial.map I3 Q021R7z =
    Q021 * Polynomial.map I3 Q021Q6z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q7z : ℤ[X] := X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q021Q7 : (ZMod 3)[X] := Polynomial.map I3 Q021Q7z
noncomputable def Q021E7z : ℤ[X] := -X - 2 * X ^ 2 - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 + X ^ 6 - 2 * X ^ 7 - 2 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + X ^ 11 + 4 * X ^ 12 + 14 * X ^ 13 + 14 * X ^ 14 + 9 * X ^ 15 + 9 * X ^ 16 + 10 * X ^ 17 + 9 * X ^ 18 + 5 * X ^ 19 + X ^ 20

theorem Q021_step_7 :
    Q021 ∣ Q021R7 ^ 3 - Q021R8 := by
  have hZ : Q021R7z ^ 3 = Q021z * Q021Q7z + Q021R8z + 3 * Q021E7z := by
    simp only [Q021R7z, Q021z, Q021Q7z, Q021R8z, Q021E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q7, ?_⟩
  change (Polynomial.map I3 Q021R7z) ^ 3 - Polynomial.map I3 Q021R8z =
    Q021 * Polynomial.map I3 Q021Q7z
  rw [hm]
  unfold Q021
  ring

noncomputable def Q021Q8z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q021Q8 : (ZMod 3)[X] := Polynomial.map I3 Q021Q8z
noncomputable def Q021E8z : ℤ[X] := -X - X ^ 3 + 5 * X ^ 5 + 4 * X ^ 6 + 2 * X ^ 7 + 3 * X ^ 8 + 2 * X ^ 9 + 7 * X ^ 10 + 8 * X ^ 11 + X ^ 12 + 2 * X ^ 14 + 3 * X ^ 15 + 3 * X ^ 16 - X ^ 18

theorem Q021_step_8 :
    Q021 ∣ Q021R8 ^ 3 - Q021R9 := by
  have hZ : Q021R8z ^ 3 = Q021z * Q021Q8z + Q021R9z + 3 * Q021E8z := by
    simp only [Q021R8z, Q021z, Q021Q8z, Q021R9z, Q021E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q021Q8, ?_⟩
  change (Polynomial.map I3 Q021R8z) ^ 3 - Polynomial.map I3 Q021R9z =
    Q021 * Polynomial.map I3 Q021Q8z
  rw [hm]
  unfold Q021
  ring

theorem Q021_chain_0 : Q021 ∣ X ^ (3 ^ 0) - Q021R0 := by
  have hR0 : Q021R0 = X := by
    unfold Q021R0
    simp [Q021R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q021

theorem Q021_chain_1 : Q021 ∣ X ^ (3 ^ 1) - Q021R1 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 0)
    (R := Q021R0) (R' := Q021R1) Q021_chain_0 Q021_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_2 : Q021 ∣ X ^ (3 ^ 2) - Q021R2 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 1)
    (R := Q021R1) (R' := Q021R2) Q021_chain_1 Q021_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_3 : Q021 ∣ X ^ (3 ^ 3) - Q021R3 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 2)
    (R := Q021R2) (R' := Q021R3) Q021_chain_2 Q021_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_4 : Q021 ∣ X ^ (3 ^ 4) - Q021R4 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 3)
    (R := Q021R3) (R' := Q021R4) Q021_chain_3 Q021_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_5 : Q021 ∣ X ^ (3 ^ 5) - Q021R5 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 4)
    (R := Q021R4) (R' := Q021R5) Q021_chain_4 Q021_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_6 : Q021 ∣ X ^ (3 ^ 6) - Q021R6 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 5)
    (R := Q021R5) (R' := Q021R6) Q021_chain_5 Q021_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_7 : Q021 ∣ X ^ (3 ^ 7) - Q021R7 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 6)
    (R := Q021R6) (R' := Q021R7) Q021_chain_6 Q021_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_8 : Q021 ∣ X ^ (3 ^ 8) - Q021R8 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 7)
    (R := Q021R7) (R' := Q021R8) Q021_chain_7 Q021_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_chain_9 : Q021 ∣ X ^ (3 ^ 9) - Q021R9 := by
  have h := dvd_pow_three_step (f := Q021) (n := 3 ^ 8)
    (R := Q021R8) (R' := Q021R9) Q021_chain_8 Q021_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q021_dvd_X_pow_sub_X : Q021 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q021_chain_9
  have hR : Q021R9 = X := by
    unfold Q021R9
    simp [Q021R9z]
  rw [hR] at h
  exact h

noncomputable def Q021U1z : ℤ[X] := 2
noncomputable def Q021V1z : ℤ[X] := X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def Q021C1z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 8 + X ^ 9

theorem Q021_coprime_R1 : IsCoprime Q021 (Q021R1 - X) := by
  have hZ : Q021U1z * Q021z + Q021V1z * (Q021R1z - X) =
      1 + 3 * Q021C1z := by
    simp only [Q021U1z, Q021V1z, Q021z, Q021R1z, Q021C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q021U1z, Polynomial.map I3 Q021V1z, hm⟩

theorem Q021_coprime_1 : IsCoprime Q021 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q021_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q021R1 - X) + Q021 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q021_coprime_R1

noncomputable def Q021U3z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q021V3z : ℤ[X] := 1 + 2 * X + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q021C3z : ℤ[X] := 2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 5 * X ^ 8 + 4 * X ^ 9 + 6 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + 4 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q021_coprime_R3 : IsCoprime Q021 (Q021R3 - X) := by
  have hZ : Q021U3z * Q021z + Q021V3z * (Q021R3z - X) =
      1 + 3 * Q021C3z := by
    simp only [Q021U3z, Q021V3z, Q021z, Q021R3z, Q021C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q021U3z, Polynomial.map I3 Q021V3z, hm⟩

theorem Q021_coprime_3 : IsCoprime Q021 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q021_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q021R3 - X) + Q021 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q021_coprime_R3

theorem Q021_irreducible : Irreducible Q021 := by
  refine irreducible_of_rabin3 (f := Q021) Q021_deg (by norm_num : 0 < 9)
    Q021_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q021_coprime_1
  · norm_num at hm
  · simpa using Q021_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q021sz : ℤ[X] := 1 + 2 * X ^ 3 + X ^ 9
noncomputable def Q021Iz : ℤ[X] := 1 + X ^ 6 + X ^ 8

theorem S4_0_add_Q021 :
    S4_0 + Q021 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q021z = Q021sz - S4_0z + 3 * Q021Iz := by
    unfold Q021z Q021sz S4_0z Q021Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (2 : ZMod 3) (1 : ZMod 3)]
  unfold Q021 S4_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q021sz, Polynomial.C_ofNat] <;> ring

theorem cover_021 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S4_0, Q021, S4_0_monic, S4_0_deg, S4_0_irreducible,
    Q021_monic, Q021_deg, Q021_irreducible, S4_0_add_Q021⟩

-- ---------- target (0,2,2): template T3 shift 0 ----------
noncomputable def Q022z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8 + X ^ 9
noncomputable def Q022 : (ZMod 3)[X] := Polynomial.map I3 Q022z

theorem Q022z_monic : Q022z.Monic := by
  unfold Q022z
  rw [show (1 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q022z_deg : Q022z.natDegree = 9 := by
  unfold Q022z
  compute_degree!

theorem Q022_monic : Q022.Monic := by
  unfold Q022
  exact Q022z_monic.map I3

theorem Q022_deg : Q022.natDegree = 9 := by
  unfold Q022
  rw [natDegree_map_I3 Q022z_monic, Q022z_deg]

noncomputable def Q022R0z : ℤ[X] := X
noncomputable def Q022R0 : (ZMod 3)[X] := Polynomial.map I3 Q022R0z
noncomputable def Q022R1z : ℤ[X] := X ^ 3
noncomputable def Q022R1 : (ZMod 3)[X] := Polynomial.map I3 Q022R1z
noncomputable def Q022R2z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8
noncomputable def Q022R2 : (ZMod 3)[X] := Polynomial.map I3 Q022R2z
noncomputable def Q022R3z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7
noncomputable def Q022R3 : (ZMod 3)[X] := Polynomial.map I3 Q022R3z
noncomputable def Q022R4z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q022R4 : (ZMod 3)[X] := Polynomial.map I3 Q022R4z
noncomputable def Q022R5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q022R5 : (ZMod 3)[X] := Polynomial.map I3 Q022R5z
noncomputable def Q022R6z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q022R6 : (ZMod 3)[X] := Polynomial.map I3 Q022R6z
noncomputable def Q022R7z : ℤ[X] := X + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q022R7 : (ZMod 3)[X] := Polynomial.map I3 Q022R7z
noncomputable def Q022R8z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q022R8 : (ZMod 3)[X] := Polynomial.map I3 Q022R8z
noncomputable def Q022R9z : ℤ[X] := X
noncomputable def Q022R9 : (ZMod 3)[X] := Polynomial.map I3 Q022R9z

noncomputable def Q022Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q022Q0 : (ZMod 3)[X] := Polynomial.map I3 Q022Q0z
noncomputable def Q022E0z : ℤ[X] := (0 : ℤ[X])

theorem Q022_step_0 :
    Q022 ∣ Q022R0 ^ 3 - Q022R1 := by
  have hZ : Q022R0z ^ 3 = Q022z * Q022Q0z + Q022R1z + 3 * Q022E0z := by
    simp only [Q022R0z, Q022z, Q022Q0z, Q022R1z, Q022E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q0, ?_⟩
  change (Polynomial.map I3 Q022R0z) ^ 3 - Polynomial.map I3 Q022R1z =
    Q022 * Polynomial.map I3 Q022Q0z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q1z : ℤ[X] := 1
noncomputable def Q022Q1 : (ZMod 3)[X] := Polynomial.map I3 Q022Q1z
noncomputable def Q022E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 8

theorem Q022_step_1 :
    Q022 ∣ Q022R1 ^ 3 - Q022R2 := by
  have hZ : Q022R1z ^ 3 = Q022z * Q022Q1z + Q022R2z + 3 * Q022E1z := by
    simp only [Q022R1z, Q022z, Q022Q1z, Q022R2z, Q022E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q1, ?_⟩
  change (Polynomial.map I3 Q022R1z) ^ 3 - Polynomial.map I3 Q022R2z =
    Q022 * Polynomial.map I3 Q022Q1z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q2z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q022Q2 : (ZMod 3)[X] := Polynomial.map I3 Q022Q2z
noncomputable def Q022E2z : ℤ[X] := 2 - X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 6 * X ^ 5 + 7 * X ^ 6 + 14 * X ^ 7 + 26 * X ^ 8 + 17 * X ^ 9 + 13 * X ^ 10 + 22 * X ^ 11 + 25 * X ^ 12 + 22 * X ^ 13 + 10 * X ^ 14 + 8 * X ^ 15 + 12 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 - X ^ 22 - X ^ 23

theorem Q022_step_2 :
    Q022 ∣ Q022R2 ^ 3 - Q022R3 := by
  have hZ : Q022R2z ^ 3 = Q022z * Q022Q2z + Q022R3z + 3 * Q022E2z := by
    simp only [Q022R2z, Q022z, Q022Q2z, Q022R3z, Q022E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q2, ?_⟩
  change (Polynomial.map I3 Q022R2z) ^ 3 - Polynomial.map I3 Q022R3z =
    Q022 * Polynomial.map I3 Q022Q2z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q022Q3 : (ZMod 3)[X] := Polynomial.map I3 Q022Q3z
noncomputable def Q022E3z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - X ^ 6 - X ^ 7 + X ^ 9 + X ^ 10 + 4 * X ^ 11 + 4 * X ^ 12 + 6 * X ^ 13 + 7 * X ^ 14 + 3 * X ^ 15 + 6 * X ^ 16 + 4 * X ^ 17 + 2 * X ^ 18 + 2 * X ^ 19 - 2 * X ^ 20 + 2 * X ^ 21

theorem Q022_step_3 :
    Q022 ∣ Q022R3 ^ 3 - Q022R4 := by
  have hZ : Q022R3z ^ 3 = Q022z * Q022Q3z + Q022R4z + 3 * Q022E3z := by
    simp only [Q022R3z, Q022z, Q022Q3z, Q022R4z, Q022E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q3, ?_⟩
  change (Polynomial.map I3 Q022R3z) ^ 3 - Polynomial.map I3 Q022R4z =
    Q022 * Polynomial.map I3 Q022Q3z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q4z : ℤ[X] := X + 2 * X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q022Q4 : (ZMod 3)[X] := Polynomial.map I3 Q022Q4z
noncomputable def Q022E4z : ℤ[X] := 2 + 7 * X + 12 * X ^ 2 + 18 * X ^ 3 + 29 * X ^ 4 + 41 * X ^ 5 + 51 * X ^ 6 + 56 * X ^ 7 + 69 * X ^ 8 + 79 * X ^ 9 + 75 * X ^ 10 + 75 * X ^ 11 + 72 * X ^ 12 + 68 * X ^ 13 + 59 * X ^ 14 + 41 * X ^ 15 + 40 * X ^ 16 + 32 * X ^ 17 + 17 * X ^ 18 + 14 * X ^ 19 + 8 * X ^ 20 + 6 * X ^ 21 + 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q022_step_4 :
    Q022 ∣ Q022R4 ^ 3 - Q022R5 := by
  have hZ : Q022R4z ^ 3 = Q022z * Q022Q4z + Q022R5z + 3 * Q022E4z := by
    simp only [Q022R4z, Q022z, Q022Q4z, Q022R5z, Q022E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q4, ?_⟩
  change (Polynomial.map I3 Q022R4z) ^ 3 - Polynomial.map I3 Q022R5z =
    Q022 * Polynomial.map I3 Q022Q4z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q5z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 6 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q022Q5 : (ZMod 3)[X] := Polynomial.map I3 Q022Q5z
noncomputable def Q022E5z : ℤ[X] := 2 + 7 * X + 8 * X ^ 2 + 9 * X ^ 3 + 15 * X ^ 4 + 15 * X ^ 5 + 30 * X ^ 6 + 39 * X ^ 7 + 42 * X ^ 8 + 48 * X ^ 9 + 43 * X ^ 10 + 54 * X ^ 11 + 55 * X ^ 12 + 63 * X ^ 13 + 57 * X ^ 14 + 49 * X ^ 15 + 41 * X ^ 16 + 32 * X ^ 17 + 29 * X ^ 18 + 24 * X ^ 19 + 19 * X ^ 20 + 12 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q022_step_5 :
    Q022 ∣ Q022R5 ^ 3 - Q022R6 := by
  have hZ : Q022R5z ^ 3 = Q022z * Q022Q5z + Q022R6z + 3 * Q022E5z := by
    simp only [Q022R5z, Q022z, Q022Q5z, Q022R6z, Q022E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q5, ?_⟩
  change (Polynomial.map I3 Q022R5z) ^ 3 - Polynomial.map I3 Q022R6z =
    Q022 * Polynomial.map I3 Q022Q5z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q6z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q022Q6 : (ZMod 3)[X] := Polynomial.map I3 Q022Q6z
noncomputable def Q022E6z : ℤ[X] := -X + 2 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6 + 7 * X ^ 7 + 6 * X ^ 8 + 8 * X ^ 9 + 19 * X ^ 10 + 14 * X ^ 11 + 14 * X ^ 12 + 14 * X ^ 13 + 18 * X ^ 14 + 23 * X ^ 15 + 23 * X ^ 16 + 16 * X ^ 17 + 9 * X ^ 18 + 8 * X ^ 19 + 11 * X ^ 20 + 10 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q022_step_6 :
    Q022 ∣ Q022R6 ^ 3 - Q022R7 := by
  have hZ : Q022R6z ^ 3 = Q022z * Q022Q6z + Q022R7z + 3 * Q022E6z := by
    simp only [Q022R6z, Q022z, Q022Q6z, Q022R7z, Q022E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q6, ?_⟩
  change (Polynomial.map I3 Q022R6z) ^ 3 - Polynomial.map I3 Q022R7z =
    Q022 * Polynomial.map I3 Q022Q6z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 4 + X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q022Q7 : (ZMod 3)[X] := Polynomial.map I3 Q022Q7z
noncomputable def Q022E7z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 - 2 * X ^ 6 - X ^ 7 - X ^ 8 - 3 * X ^ 9 - X ^ 10 - X ^ 11 - 2 * X ^ 12 + X ^ 13 - 2 * X ^ 14 + 6 * X ^ 15 - 2 * X ^ 16 + X ^ 17 - X ^ 18 - 2 * X ^ 19 + 6 * X ^ 20 - 2 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q022_step_7 :
    Q022 ∣ Q022R7 ^ 3 - Q022R8 := by
  have hZ : Q022R7z ^ 3 = Q022z * Q022Q7z + Q022R8z + 3 * Q022E7z := by
    simp only [Q022R7z, Q022z, Q022Q7z, Q022R8z, Q022E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q7, ?_⟩
  change (Polynomial.map I3 Q022R7z) ^ 3 - Polynomial.map I3 Q022R8z =
    Q022 * Polynomial.map I3 Q022Q7z
  rw [hm]
  unfold Q022
  ring

noncomputable def Q022Q8z : ℤ[X] := 1 + 2 * X + 2 * X ^ 6 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q022Q8 : (ZMod 3)[X] := Polynomial.map I3 Q022Q8z
noncomputable def Q022E8z : ℤ[X] := 2 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 10 * X ^ 5 + 16 * X ^ 6 + 22 * X ^ 7 + 29 * X ^ 8 + 35 * X ^ 9 + 39 * X ^ 10 + 49 * X ^ 11 + 49 * X ^ 12 + 48 * X ^ 13 + 51 * X ^ 14 + 40 * X ^ 15 + 40 * X ^ 16 + 33 * X ^ 17 + 19 * X ^ 18 + 22 * X ^ 19 + 10 * X ^ 20 + 6 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q022_step_8 :
    Q022 ∣ Q022R8 ^ 3 - Q022R9 := by
  have hZ : Q022R8z ^ 3 = Q022z * Q022Q8z + Q022R9z + 3 * Q022E8z := by
    simp only [Q022R8z, Q022z, Q022Q8z, Q022R9z, Q022E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q022Q8, ?_⟩
  change (Polynomial.map I3 Q022R8z) ^ 3 - Polynomial.map I3 Q022R9z =
    Q022 * Polynomial.map I3 Q022Q8z
  rw [hm]
  unfold Q022
  ring

theorem Q022_chain_0 : Q022 ∣ X ^ (3 ^ 0) - Q022R0 := by
  have hR0 : Q022R0 = X := by
    unfold Q022R0
    simp [Q022R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q022

theorem Q022_chain_1 : Q022 ∣ X ^ (3 ^ 1) - Q022R1 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 0)
    (R := Q022R0) (R' := Q022R1) Q022_chain_0 Q022_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_2 : Q022 ∣ X ^ (3 ^ 2) - Q022R2 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 1)
    (R := Q022R1) (R' := Q022R2) Q022_chain_1 Q022_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_3 : Q022 ∣ X ^ (3 ^ 3) - Q022R3 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 2)
    (R := Q022R2) (R' := Q022R3) Q022_chain_2 Q022_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_4 : Q022 ∣ X ^ (3 ^ 4) - Q022R4 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 3)
    (R := Q022R3) (R' := Q022R4) Q022_chain_3 Q022_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_5 : Q022 ∣ X ^ (3 ^ 5) - Q022R5 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 4)
    (R := Q022R4) (R' := Q022R5) Q022_chain_4 Q022_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_6 : Q022 ∣ X ^ (3 ^ 6) - Q022R6 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 5)
    (R := Q022R5) (R' := Q022R6) Q022_chain_5 Q022_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_7 : Q022 ∣ X ^ (3 ^ 7) - Q022R7 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 6)
    (R := Q022R6) (R' := Q022R7) Q022_chain_6 Q022_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_8 : Q022 ∣ X ^ (3 ^ 8) - Q022R8 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 7)
    (R := Q022R7) (R' := Q022R8) Q022_chain_7 Q022_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_chain_9 : Q022 ∣ X ^ (3 ^ 9) - Q022R9 := by
  have h := dvd_pow_three_step (f := Q022) (n := 3 ^ 8)
    (R := Q022R8) (R' := Q022R9) Q022_chain_8 Q022_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q022_dvd_X_pow_sub_X : Q022 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q022_chain_9
  have hR : Q022R9 = X := by
    unfold Q022R9
    simp [Q022R9z]
  rw [hR] at h
  exact h

noncomputable def Q022U1z : ℤ[X] := 1
noncomputable def Q022V1z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6
noncomputable def Q022C1z : ℤ[X] := X ^ 8 + X ^ 9

theorem Q022_coprime_R1 : IsCoprime Q022 (Q022R1 - X) := by
  have hZ : Q022U1z * Q022z + Q022V1z * (Q022R1z - X) =
      1 + 3 * Q022C1z := by
    simp only [Q022U1z, Q022V1z, Q022z, Q022R1z, Q022C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q022U1z, Polynomial.map I3 Q022V1z, hm⟩

theorem Q022_coprime_1 : IsCoprime Q022 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q022_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q022R1 - X) + Q022 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q022_coprime_R1

noncomputable def Q022U3z : ℤ[X] := 1 + X + 2 * X ^ 4 + X ^ 6
noncomputable def Q022V3z : ℤ[X] := 1 + X + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q022C3z : ℤ[X] := X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 3 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 3 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + X ^ 15

theorem Q022_coprime_R3 : IsCoprime Q022 (Q022R3 - X) := by
  have hZ : Q022U3z * Q022z + Q022V3z * (Q022R3z - X) =
      1 + 3 * Q022C3z := by
    simp only [Q022U3z, Q022V3z, Q022z, Q022R3z, Q022C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q022U3z, Polynomial.map I3 Q022V3z, hm⟩

theorem Q022_coprime_3 : IsCoprime Q022 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q022_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q022R3 - X) + Q022 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q022_coprime_R3

theorem Q022_irreducible : Irreducible Q022 := by
  refine irreducible_of_rabin3 (f := Q022) Q022_deg (by norm_num : 0 < 9)
    Q022_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q022_coprime_1
  · norm_num at hm
  · simpa using Q022_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q022sz : ℤ[X] := 2 + 2 * X ^ 3 + X ^ 9
noncomputable def Q022Iz : ℤ[X] := X ^ 4 + X ^ 5 + X ^ 8

theorem S3_0_add_Q022 :
    S3_0 + Q022 = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q022z = Q022sz - S3_0z + 3 * Q022Iz := by
    unfold Q022z Q022sz S3_0z Q022Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (0 : ZMod 3) (2 : ZMod 3) (2 : ZMod 3)]
  unfold Q022 S3_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q022sz, Polynomial.C_ofNat] <;> ring

theorem cover_022 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (0 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S3_0, Q022, S3_0_monic, S3_0_deg, S3_0_irreducible,
    Q022_monic, Q022_deg, Q022_irreducible, S3_0_add_Q022⟩

end FormalDerivativeParity
