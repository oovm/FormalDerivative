import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import FormalDerivativeParity.Problems.F3H3CoverTemplates

/-!
# $(8,9)$ 窗口覆盖：$a=1$ 的 9 个目标
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- ---------- target (1,0,0): template T1 shift 1 ----------
noncomputable def Q100z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q100 : (ZMod 3)[X] := Polynomial.map I3 Q100z

theorem Q100z_monic : Q100z.Monic := by
  unfold Q100z
  rw [show (2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q100z_deg : Q100z.natDegree = 9 := by
  unfold Q100z
  compute_degree!

theorem Q100_monic : Q100.Monic := by
  unfold Q100
  exact Q100z_monic.map I3

theorem Q100_deg : Q100.natDegree = 9 := by
  unfold Q100
  rw [natDegree_map_I3 Q100z_monic, Q100z_deg]

noncomputable def Q100R0z : ℤ[X] := X
noncomputable def Q100R0 : (ZMod 3)[X] := Polynomial.map I3 Q100R0z
noncomputable def Q100R1z : ℤ[X] := X ^ 3
noncomputable def Q100R1 : (ZMod 3)[X] := Polynomial.map I3 Q100R1z
noncomputable def Q100R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q100R2 : (ZMod 3)[X] := Polynomial.map I3 Q100R2z
noncomputable def Q100R3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q100R3 : (ZMod 3)[X] := Polynomial.map I3 Q100R3z
noncomputable def Q100R4z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q100R4 : (ZMod 3)[X] := Polynomial.map I3 Q100R4z
noncomputable def Q100R5z : ℤ[X] := X + X ^ 4 + 2 * X ^ 6 + X ^ 7
noncomputable def Q100R5 : (ZMod 3)[X] := Polynomial.map I3 Q100R5z
noncomputable def Q100R6z : ℤ[X] := 1 + X + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q100R6 : (ZMod 3)[X] := Polynomial.map I3 Q100R6z
noncomputable def Q100R7z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q100R7 : (ZMod 3)[X] := Polynomial.map I3 Q100R7z
noncomputable def Q100R8z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6
noncomputable def Q100R8 : (ZMod 3)[X] := Polynomial.map I3 Q100R8z
noncomputable def Q100R9z : ℤ[X] := X
noncomputable def Q100R9 : (ZMod 3)[X] := Polynomial.map I3 Q100R9z

noncomputable def Q100Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q100Q0 : (ZMod 3)[X] := Polynomial.map I3 Q100Q0z
noncomputable def Q100E0z : ℤ[X] := (0 : ℤ[X])

theorem Q100_step_0 :
    Q100 ∣ Q100R0 ^ 3 - Q100R1 := by
  have hZ : Q100R0z ^ 3 = Q100z * Q100Q0z + Q100R1z + 3 * Q100E0z := by
    simp only [Q100R0z, Q100z, Q100Q0z, Q100R1z, Q100E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q0, ?_⟩
  change (Polynomial.map I3 Q100R0z) ^ 3 - Polynomial.map I3 Q100R1z =
    Q100 * Polynomial.map I3 Q100Q0z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q1z : ℤ[X] := 1
noncomputable def Q100Q1 : (ZMod 3)[X] := Polynomial.map I3 Q100Q1z
noncomputable def Q100E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q100_step_1 :
    Q100 ∣ Q100R1 ^ 3 - Q100R2 := by
  have hZ : Q100R1z ^ 3 = Q100z * Q100Q1z + Q100R2z + 3 * Q100E1z := by
    simp only [Q100R1z, Q100z, Q100Q1z, Q100R2z, Q100E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q1, ?_⟩
  change (Polynomial.map I3 Q100R1z) ^ 3 - Polynomial.map I3 Q100R2z =
    Q100 * Polynomial.map I3 Q100Q1z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q2z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 14 + X ^ 15
noncomputable def Q100Q2 : (ZMod 3)[X] := Polynomial.map I3 Q100Q2z
noncomputable def Q100E2z : ℤ[X] := (-1) + X + 2 * X ^ 2 + 2 * X ^ 3 + 7 * X ^ 4 + 11 * X ^ 5 + 10 * X ^ 6 + 22 * X ^ 7 + 26 * X ^ 8 + 31 * X ^ 9 + 36 * X ^ 10 + 40 * X ^ 11 + 44 * X ^ 12 + 46 * X ^ 13 + 47 * X ^ 14 + 43 * X ^ 15 + 38 * X ^ 16 + 32 * X ^ 17 + 25 * X ^ 18 + 20 * X ^ 19 + 16 * X ^ 20 + 11 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q100_step_2 :
    Q100 ∣ Q100R2 ^ 3 - Q100R3 := by
  have hZ : Q100R2z ^ 3 = Q100z * Q100Q2z + Q100R3z + 3 * Q100E2z := by
    simp only [Q100R2z, Q100z, Q100Q2z, Q100R3z, Q100E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q2, ?_⟩
  change (Polynomial.map I3 Q100R2z) ^ 3 - Polynomial.map I3 Q100R3z =
    Q100 * Polynomial.map I3 Q100Q2z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 14 + X ^ 15
noncomputable def Q100Q3 : (ZMod 3)[X] := Polynomial.map I3 Q100Q3z
noncomputable def Q100E3z : ℤ[X] := 2 + 7 * X + 14 * X ^ 2 + 20 * X ^ 3 + 30 * X ^ 4 + 34 * X ^ 5 + 41 * X ^ 6 + 50 * X ^ 7 + 66 * X ^ 8 + 69 * X ^ 9 + 74 * X ^ 10 + 69 * X ^ 11 + 67 * X ^ 12 + 60 * X ^ 13 + 62 * X ^ 14 + 53 * X ^ 15 + 44 * X ^ 16 + 32 * X ^ 17 + 22 * X ^ 18 + 15 * X ^ 19 + 13 * X ^ 20 + 10 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q100_step_3 :
    Q100 ∣ Q100R3 ^ 3 - Q100R4 := by
  have hZ : Q100R3z ^ 3 = Q100z * Q100Q3z + Q100R4z + 3 * Q100E3z := by
    simp only [Q100R3z, Q100z, Q100Q3z, Q100R4z, Q100E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q3, ?_⟩
  change (Polynomial.map I3 Q100R3z) ^ 3 - Polynomial.map I3 Q100R4z =
    Q100 * Polynomial.map I3 Q100Q3z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q4z : ℤ[X] := X + X ^ 2 + X ^ 3 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 14 + X ^ 15
noncomputable def Q100Q4 : (ZMod 3)[X] := Polynomial.map I3 Q100Q4z
noncomputable def Q100E4z : ℤ[X] := -X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - 2 * X ^ 6 - X ^ 7 + X ^ 10 + 5 * X ^ 11 + 10 * X ^ 12 + 10 * X ^ 13 + 10 * X ^ 14 + 13 * X ^ 15 + 19 * X ^ 16 + 18 * X ^ 17 + 13 * X ^ 18 + 11 * X ^ 19 + 12 * X ^ 20 + 10 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q100_step_4 :
    Q100 ∣ Q100R4 ^ 3 - Q100R5 := by
  have hZ : Q100R4z ^ 3 = Q100z * Q100Q4z + Q100R5z + 3 * Q100E4z := by
    simp only [Q100R4z, Q100z, Q100Q4z, Q100R5z, Q100E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q4, ?_⟩
  change (Polynomial.map I3 Q100R4z) ^ 3 - Polynomial.map I3 Q100R5z =
    Q100 * Polynomial.map I3 Q100Q4z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 11 + X ^ 12
noncomputable def Q100Q5 : (ZMod 3)[X] := Polynomial.map I3 Q100Q5z
noncomputable def Q100E5z : ℤ[X] := (-1) - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 4 * X ^ 5 - 5 * X ^ 6 - 6 * X ^ 7 - 3 * X ^ 8 - 3 * X ^ 9 - 6 * X ^ 10 - 2 * X ^ 11 - 2 * X ^ 12 + X ^ 13 + 3 * X ^ 14 - X ^ 15 + 2 * X ^ 16 + 3 * X ^ 17 + 3 * X ^ 18 + 3 * X ^ 19 + X ^ 20

theorem Q100_step_5 :
    Q100 ∣ Q100R5 ^ 3 - Q100R6 := by
  have hZ : Q100R5z ^ 3 = Q100z * Q100Q5z + Q100R6z + 3 * Q100E5z := by
    simp only [Q100R5z, Q100z, Q100Q5z, Q100R6z, Q100E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q5, ?_⟩
  change (Polynomial.map I3 Q100R5z) ^ 3 - Polynomial.map I3 Q100R6z =
    Q100 * Polynomial.map I3 Q100Q5z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q6z : ℤ[X] := 2 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q100Q6 : (ZMod 3)[X] := Polynomial.map I3 Q100Q6z
noncomputable def Q100E6z : ℤ[X] := (-1) - X - X ^ 2 - 3 * X ^ 3 - 4 * X ^ 4 - 5 * X ^ 5 - 5 * X ^ 6 - 3 * X ^ 7 - 4 * X ^ 8 - 5 * X ^ 9 - 7 * X ^ 10 - 8 * X ^ 11 - 7 * X ^ 12 - 4 * X ^ 13 - 2 * X ^ 14 - 2 * X ^ 15 - 3 * X ^ 16 - 4 * X ^ 17 - 4 * X ^ 18 - 3 * X ^ 19 - X ^ 20 + X ^ 21 + X ^ 22

theorem Q100_step_6 :
    Q100 ∣ Q100R6 ^ 3 - Q100R7 := by
  have hZ : Q100R6z ^ 3 = Q100z * Q100Q6z + Q100R7z + 3 * Q100E6z := by
    simp only [Q100R6z, Q100z, Q100Q6z, Q100R7z, Q100E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q6, ?_⟩
  change (Polynomial.map I3 Q100R6z) ^ 3 - Polynomial.map I3 Q100R7z =
    Q100 * Polynomial.map I3 Q100Q6z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q7z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 10 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q100Q7 : (ZMod 3)[X] := Polynomial.map I3 Q100Q7z
noncomputable def Q100E7z : ℤ[X] := -2 * X ^ 2 + 2 * X ^ 4 + 7 * X ^ 5 + 8 * X ^ 6 + 14 * X ^ 7 + 21 * X ^ 8 + 25 * X ^ 9 + 37 * X ^ 10 + 38 * X ^ 11 + 48 * X ^ 12 + 46 * X ^ 13 + 45 * X ^ 14 + 48 * X ^ 15 + 42 * X ^ 16 + 42 * X ^ 17 + 27 * X ^ 18 + 22 * X ^ 19 + 16 * X ^ 20 + 11 * X ^ 21 + 8 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q100_step_7 :
    Q100 ∣ Q100R7 ^ 3 - Q100R8 := by
  have hZ : Q100R7z ^ 3 = Q100z * Q100Q7z + Q100R8z + 3 * Q100E7z := by
    simp only [Q100R7z, Q100z, Q100Q7z, Q100R8z, Q100E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q7, ?_⟩
  change (Polynomial.map I3 Q100R7z) ^ 3 - Polynomial.map I3 Q100R8z =
    Q100 * Polynomial.map I3 Q100Q7z
  rw [hm]
  unfold Q100
  ring

noncomputable def Q100Q8z : ℤ[X] := X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8 + X ^ 9
noncomputable def Q100Q8 : (ZMod 3)[X] := Polynomial.map I3 Q100Q8z
noncomputable def Q100E8z : ℤ[X] := -X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + 5 * X ^ 7 + 4 * X ^ 8 + X ^ 9 + 7 * X ^ 10 + 8 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 3 * X ^ 14 + X ^ 15

theorem Q100_step_8 :
    Q100 ∣ Q100R8 ^ 3 - Q100R9 := by
  have hZ : Q100R8z ^ 3 = Q100z * Q100Q8z + Q100R9z + 3 * Q100E8z := by
    simp only [Q100R8z, Q100z, Q100Q8z, Q100R9z, Q100E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q100Q8, ?_⟩
  change (Polynomial.map I3 Q100R8z) ^ 3 - Polynomial.map I3 Q100R9z =
    Q100 * Polynomial.map I3 Q100Q8z
  rw [hm]
  unfold Q100
  ring

theorem Q100_chain_0 : Q100 ∣ X ^ (3 ^ 0) - Q100R0 := by
  have hR0 : Q100R0 = X := by
    unfold Q100R0
    simp [Q100R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q100

theorem Q100_chain_1 : Q100 ∣ X ^ (3 ^ 1) - Q100R1 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 0)
    (R := Q100R0) (R' := Q100R1) Q100_chain_0 Q100_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_2 : Q100 ∣ X ^ (3 ^ 2) - Q100R2 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 1)
    (R := Q100R1) (R' := Q100R2) Q100_chain_1 Q100_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_3 : Q100 ∣ X ^ (3 ^ 3) - Q100R3 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 2)
    (R := Q100R2) (R' := Q100R3) Q100_chain_2 Q100_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_4 : Q100 ∣ X ^ (3 ^ 4) - Q100R4 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 3)
    (R := Q100R3) (R' := Q100R4) Q100_chain_3 Q100_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_5 : Q100 ∣ X ^ (3 ^ 5) - Q100R5 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 4)
    (R := Q100R4) (R' := Q100R5) Q100_chain_4 Q100_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_6 : Q100 ∣ X ^ (3 ^ 6) - Q100R6 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 5)
    (R := Q100R5) (R' := Q100R6) Q100_chain_5 Q100_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_7 : Q100 ∣ X ^ (3 ^ 7) - Q100R7 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 6)
    (R := Q100R6) (R' := Q100R7) Q100_chain_6 Q100_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_8 : Q100 ∣ X ^ (3 ^ 8) - Q100R8 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 7)
    (R := Q100R7) (R' := Q100R8) Q100_chain_7 Q100_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_chain_9 : Q100 ∣ X ^ (3 ^ 9) - Q100R9 := by
  have h := dvd_pow_three_step (f := Q100) (n := 3 ^ 8)
    (R := Q100R8) (R' := Q100R9) Q100_chain_8 Q100_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q100_dvd_X_pow_sub_X : Q100 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q100_chain_9
  have hR : Q100R9 = X := by
    unfold Q100R9
    simp [Q100R9z]
  rw [hR] at h
  exact h

noncomputable def Q100U1z : ℤ[X] := 2 + 2 * X ^ 2
noncomputable def Q100V1z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q100C1z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q100_coprime_R1 : IsCoprime Q100 (Q100R1 - X) := by
  have hZ : Q100U1z * Q100z + Q100V1z * (Q100R1z - X) =
      1 + 3 * Q100C1z := by
    simp only [Q100U1z, Q100V1z, Q100z, Q100R1z, Q100C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q100U1z, Polynomial.map I3 Q100V1z, hm⟩

theorem Q100_coprime_1 : IsCoprime Q100 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q100_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q100R1 - X) + Q100 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q100_coprime_R1

noncomputable def Q100U3z : ℤ[X] := 2 * X + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q100V3z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q100C3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5 + 8 * X ^ 6 + 7 * X ^ 7 + 5 * X ^ 8 + 7 * X ^ 9 + 7 * X ^ 10 + 6 * X ^ 11 + 4 * X ^ 12 + 4 * X ^ 13 + 3 * X ^ 14 + X ^ 15

theorem Q100_coprime_R3 : IsCoprime Q100 (Q100R3 - X) := by
  have hZ : Q100U3z * Q100z + Q100V3z * (Q100R3z - X) =
      1 + 3 * Q100C3z := by
    simp only [Q100U3z, Q100V3z, Q100z, Q100R3z, Q100C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q100U3z, Polynomial.map I3 Q100V3z, hm⟩

theorem Q100_coprime_3 : IsCoprime Q100 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q100_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q100R3 - X) + Q100 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q100_coprime_R3

theorem Q100_irreducible : Irreducible Q100 := by
  refine irreducible_of_rabin3 (f := Q100) Q100_deg (by norm_num : 0 < 9)
    Q100_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q100_coprime_1
  · norm_num at hm
  · simpa using Q100_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q100sz : ℤ[X] := X ^ 6 + X ^ 9
noncomputable def Q100Iz : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S1_1_add_Q100 :
    S1_1 + Q100 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q100z = Q100sz - S1_1z + 3 * Q100Iz := by
    unfold Q100z Q100sz S1_1z Q100Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (0 : ZMod 3) (0 : ZMod 3)]
  unfold Q100 S1_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q100sz, Polynomial.C_ofNat] <;> ring

theorem cover_100 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_1, Q100, S1_1_monic, S1_1_deg, S1_1_irreducible,
    Q100_monic, Q100_deg, Q100_irreducible, S1_1_add_Q100⟩

-- ---------- target (1,0,1): template T2 shift 1 ----------
noncomputable def Q101z : ℤ[X] := 2 + X + X ^ 2 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q101 : (ZMod 3)[X] := Polynomial.map I3 Q101z

theorem Q101z_monic : Q101z.Monic := by
  unfold Q101z
  rw [show (2 + X + X ^ 2 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + X ^ 2 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q101z_deg : Q101z.natDegree = 9 := by
  unfold Q101z
  compute_degree!

theorem Q101_monic : Q101.Monic := by
  unfold Q101
  exact Q101z_monic.map I3

theorem Q101_deg : Q101.natDegree = 9 := by
  unfold Q101
  rw [natDegree_map_I3 Q101z_monic, Q101z_deg]

noncomputable def Q101R0z : ℤ[X] := X
noncomputable def Q101R0 : (ZMod 3)[X] := Polynomial.map I3 Q101R0z
noncomputable def Q101R1z : ℤ[X] := X ^ 3
noncomputable def Q101R1 : (ZMod 3)[X] := Polynomial.map I3 Q101R1z
noncomputable def Q101R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q101R2 : (ZMod 3)[X] := Polynomial.map I3 Q101R2z
noncomputable def Q101R3z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q101R3 : (ZMod 3)[X] := Polynomial.map I3 Q101R3z
noncomputable def Q101R4z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q101R4 : (ZMod 3)[X] := Polynomial.map I3 Q101R4z
noncomputable def Q101R5z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q101R5 : (ZMod 3)[X] := Polynomial.map I3 Q101R5z
noncomputable def Q101R6z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q101R6 : (ZMod 3)[X] := Polynomial.map I3 Q101R6z
noncomputable def Q101R7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q101R7 : (ZMod 3)[X] := Polynomial.map I3 Q101R7z
noncomputable def Q101R8z : ℤ[X] := X + X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q101R8 : (ZMod 3)[X] := Polynomial.map I3 Q101R8z
noncomputable def Q101R9z : ℤ[X] := X
noncomputable def Q101R9 : (ZMod 3)[X] := Polynomial.map I3 Q101R9z

noncomputable def Q101Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q101Q0 : (ZMod 3)[X] := Polynomial.map I3 Q101Q0z
noncomputable def Q101E0z : ℤ[X] := (0 : ℤ[X])

theorem Q101_step_0 :
    Q101 ∣ Q101R0 ^ 3 - Q101R1 := by
  have hZ : Q101R0z ^ 3 = Q101z * Q101Q0z + Q101R1z + 3 * Q101E0z := by
    simp only [Q101R0z, Q101z, Q101Q0z, Q101R1z, Q101E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q0, ?_⟩
  change (Polynomial.map I3 Q101R0z) ^ 3 - Polynomial.map I3 Q101R1z =
    Q101 * Polynomial.map I3 Q101Q0z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q1z : ℤ[X] := 1
noncomputable def Q101Q1 : (ZMod 3)[X] := Polynomial.map I3 Q101Q1z
noncomputable def Q101E1z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q101_step_1 :
    Q101 ∣ Q101R1 ^ 3 - Q101R2 := by
  have hZ : Q101R1z ^ 3 = Q101z * Q101Q1z + Q101R2z + 3 * Q101E1z := by
    simp only [Q101R1z, Q101z, Q101Q1z, Q101R2z, Q101E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q1, ?_⟩
  change (Polynomial.map I3 Q101R1z) ^ 3 - Polynomial.map I3 Q101R2z =
    Q101 * Polynomial.map I3 Q101Q1z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q101Q2 : (ZMod 3)[X] := Polynomial.map I3 Q101Q2z
noncomputable def Q101E2z : ℤ[X] := (-1) + 3 * X ^ 2 + 9 * X ^ 3 + 11 * X ^ 4 + 14 * X ^ 5 + 15 * X ^ 6 + 18 * X ^ 7 + 23 * X ^ 8 + 31 * X ^ 9 + 35 * X ^ 10 + 29 * X ^ 11 + 31 * X ^ 12 + 26 * X ^ 13 + 24 * X ^ 14 + 28 * X ^ 15 + 24 * X ^ 16 + 16 * X ^ 17 + 12 * X ^ 18 + 9 * X ^ 19 + 5 * X ^ 20 + 5 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q101_step_2 :
    Q101 ∣ Q101R2 ^ 3 - Q101R3 := by
  have hZ : Q101R2z ^ 3 = Q101z * Q101Q2z + Q101R3z + 3 * Q101E2z := by
    simp only [Q101R2z, Q101z, Q101Q2z, Q101R3z, Q101E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q2, ?_⟩
  change (Polynomial.map I3 Q101R2z) ^ 3 - Polynomial.map I3 Q101R3z =
    Q101 * Polynomial.map I3 Q101Q2z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q3z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q101Q3 : (ZMod 3)[X] := Polynomial.map I3 Q101Q3z
noncomputable def Q101E3z : ℤ[X] := -2 * X - X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - X ^ 6 - 2 * X ^ 7 - 2 * X ^ 9 + 3 * X ^ 12 + 4 * X ^ 13 + 5 * X ^ 14 + 2 * X ^ 15 + 5 * X ^ 16 + 4 * X ^ 17 + 4 * X ^ 18 + 2 * X ^ 19 + X ^ 20 + X ^ 21 + X ^ 22

theorem Q101_step_3 :
    Q101 ∣ Q101R3 ^ 3 - Q101R4 := by
  have hZ : Q101R3z ^ 3 = Q101z * Q101Q3z + Q101R4z + 3 * Q101E3z := by
    simp only [Q101R3z, Q101z, Q101Q3z, Q101R4z, Q101E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q3, ?_⟩
  change (Polynomial.map I3 Q101R3z) ^ 3 - Polynomial.map I3 Q101R4z =
    Q101 * Polynomial.map I3 Q101Q3z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q4z : ℤ[X] := 2 * X + X ^ 2 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 11 + X ^ 14 + X ^ 15
noncomputable def Q101Q4 : (ZMod 3)[X] := Polynomial.map I3 Q101Q4z
noncomputable def Q101E4z : ℤ[X] := -2 * X - 2 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + X ^ 5 + 7 * X ^ 6 + 9 * X ^ 7 + 6 * X ^ 8 + 9 * X ^ 9 + 14 * X ^ 10 + 16 * X ^ 11 + 11 * X ^ 12 + 14 * X ^ 13 + 12 * X ^ 14 + 6 * X ^ 15 + 6 * X ^ 16 + 4 * X ^ 17 + 5 * X ^ 18 + X ^ 19 + 2 * X ^ 20 - X ^ 23

theorem Q101_step_4 :
    Q101 ∣ Q101R4 ^ 3 - Q101R5 := by
  have hZ : Q101R4z ^ 3 = Q101z * Q101Q4z + Q101R5z + 3 * Q101E4z := by
    simp only [Q101R4z, Q101z, Q101Q4z, Q101R5z, Q101E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q4, ?_⟩
  change (Polynomial.map I3 Q101R4z) ^ 3 - Polynomial.map I3 Q101R5z =
    Q101 * Polynomial.map I3 Q101Q4z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q5z : ℤ[X] := 1 + 2 * X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q101Q5 : (ZMod 3)[X] := Polynomial.map I3 Q101Q5z
noncomputable def Q101E5z : ℤ[X] := (-1) - X - X ^ 2 + 2 * X ^ 3 + 6 * X ^ 4 + 15 * X ^ 5 + 25 * X ^ 6 + 34 * X ^ 7 + 40 * X ^ 8 + 53 * X ^ 9 + 66 * X ^ 10 + 76 * X ^ 11 + 81 * X ^ 12 + 81 * X ^ 13 + 72 * X ^ 14 + 66 * X ^ 15 + 63 * X ^ 16 + 57 * X ^ 17 + 44 * X ^ 18 + 32 * X ^ 19 + 19 * X ^ 20 + 12 * X ^ 21 + 10 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q101_step_5 :
    Q101 ∣ Q101R5 ^ 3 - Q101R6 := by
  have hZ : Q101R5z ^ 3 = Q101z * Q101Q5z + Q101R6z + 3 * Q101E5z := by
    simp only [Q101R5z, Q101z, Q101Q5z, Q101R6z, Q101E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q5, ?_⟩
  change (Polynomial.map I3 Q101R5z) ^ 3 - Polynomial.map I3 Q101R6z =
    Q101 * Polynomial.map I3 Q101Q5z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q6z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q101Q6 : (ZMod 3)[X] := Polynomial.map I3 Q101Q6z
noncomputable def Q101E6z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 11 * X ^ 3 + 19 * X ^ 4 + 26 * X ^ 5 + 32 * X ^ 6 + 37 * X ^ 7 + 43 * X ^ 8 + 51 * X ^ 9 + 58 * X ^ 10 + 60 * X ^ 11 + 57 * X ^ 12 + 51 * X ^ 13 + 44 * X ^ 14 + 39 * X ^ 15 + 37 * X ^ 16 + 33 * X ^ 17 + 24 * X ^ 18 + 17 * X ^ 19 + 9 * X ^ 20 + 6 * X ^ 21 + 4 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q101_step_6 :
    Q101 ∣ Q101R6 ^ 3 - Q101R7 := by
  have hZ : Q101R6z ^ 3 = Q101z * Q101Q6z + Q101R7z + 3 * Q101E6z := by
    simp only [Q101R6z, Q101z, Q101Q6z, Q101R7z, Q101E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q6, ?_⟩
  change (Polynomial.map I3 Q101R6z) ^ 3 - Polynomial.map I3 Q101R7z =
    Q101 * Polynomial.map I3 Q101Q6z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q7z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q101Q7 : (ZMod 3)[X] := Polynomial.map I3 Q101Q7z
noncomputable def Q101E7z : ℤ[X] := 2 + 6 * X + 6 * X ^ 2 + X ^ 3 - 2 * X ^ 4 + 5 * X ^ 5 + 18 * X ^ 6 + 16 * X ^ 7 + 13 * X ^ 8 + 7 * X ^ 9 + 9 * X ^ 10 + 11 * X ^ 11 + 15 * X ^ 12 + 18 * X ^ 13 + 16 * X ^ 14 + 9 * X ^ 15 + 8 * X ^ 16 + 5 * X ^ 17 + 6 * X ^ 18 + 5 * X ^ 19 + 4 * X ^ 20 + 3 * X ^ 21 + X ^ 22

theorem Q101_step_7 :
    Q101 ∣ Q101R7 ^ 3 - Q101R8 := by
  have hZ : Q101R7z ^ 3 = Q101z * Q101Q7z + Q101R8z + 3 * Q101E7z := by
    simp only [Q101R7z, Q101z, Q101Q7z, Q101R8z, Q101E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q7, ?_⟩
  change (Polynomial.map I3 Q101R7z) ^ 3 - Polynomial.map I3 Q101R8z =
    Q101 * Polynomial.map I3 Q101Q7z
  rw [hm]
  unfold Q101
  ring

noncomputable def Q101Q8z : ℤ[X] := X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 7 + X ^ 9 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q101Q8 : (ZMod 3)[X] := Polynomial.map I3 Q101Q8z
noncomputable def Q101E8z : ℤ[X] := -X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ 9 + 5 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + 8 * X ^ 13 + 7 * X ^ 14 + 6 * X ^ 15 + 11 * X ^ 16 + 8 * X ^ 17 + 4 * X ^ 18 + 7 * X ^ 19 + 3 * X ^ 20 + 2 * X ^ 21 + 3 * X ^ 22 + X ^ 23

theorem Q101_step_8 :
    Q101 ∣ Q101R8 ^ 3 - Q101R9 := by
  have hZ : Q101R8z ^ 3 = Q101z * Q101Q8z + Q101R9z + 3 * Q101E8z := by
    simp only [Q101R8z, Q101z, Q101Q8z, Q101R9z, Q101E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q101Q8, ?_⟩
  change (Polynomial.map I3 Q101R8z) ^ 3 - Polynomial.map I3 Q101R9z =
    Q101 * Polynomial.map I3 Q101Q8z
  rw [hm]
  unfold Q101
  ring

theorem Q101_chain_0 : Q101 ∣ X ^ (3 ^ 0) - Q101R0 := by
  have hR0 : Q101R0 = X := by
    unfold Q101R0
    simp [Q101R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q101

theorem Q101_chain_1 : Q101 ∣ X ^ (3 ^ 1) - Q101R1 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 0)
    (R := Q101R0) (R' := Q101R1) Q101_chain_0 Q101_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_2 : Q101 ∣ X ^ (3 ^ 2) - Q101R2 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 1)
    (R := Q101R1) (R' := Q101R2) Q101_chain_1 Q101_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_3 : Q101 ∣ X ^ (3 ^ 3) - Q101R3 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 2)
    (R := Q101R2) (R' := Q101R3) Q101_chain_2 Q101_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_4 : Q101 ∣ X ^ (3 ^ 4) - Q101R4 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 3)
    (R := Q101R3) (R' := Q101R4) Q101_chain_3 Q101_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_5 : Q101 ∣ X ^ (3 ^ 5) - Q101R5 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 4)
    (R := Q101R4) (R' := Q101R5) Q101_chain_4 Q101_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_6 : Q101 ∣ X ^ (3 ^ 6) - Q101R6 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 5)
    (R := Q101R5) (R' := Q101R6) Q101_chain_5 Q101_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_7 : Q101 ∣ X ^ (3 ^ 7) - Q101R7 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 6)
    (R := Q101R6) (R' := Q101R7) Q101_chain_6 Q101_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_8 : Q101 ∣ X ^ (3 ^ 8) - Q101R8 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 7)
    (R := Q101R7) (R' := Q101R8) Q101_chain_7 Q101_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_chain_9 : Q101 ∣ X ^ (3 ^ 9) - Q101R9 := by
  have h := dvd_pow_three_step (f := Q101) (n := 3 ^ 8)
    (R := Q101R8) (R' := Q101R9) Q101_chain_8 Q101_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q101_dvd_X_pow_sub_X : Q101 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q101_chain_9
  have hR : Q101R9 = X := by
    unfold Q101R9
    simp [Q101R9z]
  rw [hR] at h
  exact h

noncomputable def Q101U1z : ℤ[X] := 2
noncomputable def Q101V1z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def Q101C1z : ℤ[X] := 1 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9

theorem Q101_coprime_R1 : IsCoprime Q101 (Q101R1 - X) := by
  have hZ : Q101U1z * Q101z + Q101V1z * (Q101R1z - X) =
      1 + 3 * Q101C1z := by
    simp only [Q101U1z, Q101V1z, Q101z, Q101R1z, Q101C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q101U1z, Polynomial.map I3 Q101V1z, hm⟩

theorem Q101_coprime_1 : IsCoprime Q101 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q101_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q101R1 - X) + Q101 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q101_coprime_R1

noncomputable def Q101U3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def Q101V3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q101C3z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 3 * X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 + 5 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q101_coprime_R3 : IsCoprime Q101 (Q101R3 - X) := by
  have hZ : Q101U3z * Q101z + Q101V3z * (Q101R3z - X) =
      1 + 3 * Q101C3z := by
    simp only [Q101U3z, Q101V3z, Q101z, Q101R3z, Q101C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q101U3z, Polynomial.map I3 Q101V3z, hm⟩

theorem Q101_coprime_3 : IsCoprime Q101 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q101_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q101R3 - X) + Q101 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q101_coprime_R3

theorem Q101_irreducible : Irreducible Q101 := by
  refine irreducible_of_rabin3 (f := Q101) Q101_deg (by norm_num : 0 < 9)
    Q101_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q101_coprime_1
  · norm_num at hm
  · simpa using Q101_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q101sz : ℤ[X] := 1 + X ^ 6 + X ^ 9
noncomputable def Q101Iz : ℤ[X] := 1 + X + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8

theorem S2_1_add_Q101 :
    S2_1 + Q101 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q101z = Q101sz - S2_1z + 3 * Q101Iz := by
    unfold Q101z Q101sz S2_1z Q101Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (0 : ZMod 3) (1 : ZMod 3)]
  unfold Q101 S2_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q101sz, Polynomial.C_ofNat] <;> ring

theorem cover_101 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S2_1, Q101, S2_1_monic, S2_1_deg, S2_1_irreducible,
    Q101_monic, Q101_deg, Q101_irreducible, S2_1_add_Q101⟩

-- ---------- target (1,0,2): template T1 shift 0 ----------
noncomputable def Q102z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q102 : (ZMod 3)[X] := Polynomial.map I3 Q102z

theorem Q102z_monic : Q102z.Monic := by
  unfold Q102z
  rw [show (1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q102z_deg : Q102z.natDegree = 9 := by
  unfold Q102z
  compute_degree!

theorem Q102_monic : Q102.Monic := by
  unfold Q102
  exact Q102z_monic.map I3

theorem Q102_deg : Q102.natDegree = 9 := by
  unfold Q102
  rw [natDegree_map_I3 Q102z_monic, Q102z_deg]

noncomputable def Q102R0z : ℤ[X] := X
noncomputable def Q102R0 : (ZMod 3)[X] := Polynomial.map I3 Q102R0z
noncomputable def Q102R1z : ℤ[X] := X ^ 3
noncomputable def Q102R1 : (ZMod 3)[X] := Polynomial.map I3 Q102R1z
noncomputable def Q102R2z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q102R2 : (ZMod 3)[X] := Polynomial.map I3 Q102R2z
noncomputable def Q102R3z : ℤ[X] := 2 + 2 * X ^ 6 + X ^ 8
noncomputable def Q102R3 : (ZMod 3)[X] := Polynomial.map I3 Q102R3z
noncomputable def Q102R4z : ℤ[X] := 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q102R4 : (ZMod 3)[X] := Polynomial.map I3 Q102R4z
noncomputable def Q102R5z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q102R5 : (ZMod 3)[X] := Polynomial.map I3 Q102R5z
noncomputable def Q102R6z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q102R6 : (ZMod 3)[X] := Polynomial.map I3 Q102R6z
noncomputable def Q102R7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 8
noncomputable def Q102R7 : (ZMod 3)[X] := Polynomial.map I3 Q102R7z
noncomputable def Q102R8z : ℤ[X] := X + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q102R8 : (ZMod 3)[X] := Polynomial.map I3 Q102R8z
noncomputable def Q102R9z : ℤ[X] := X
noncomputable def Q102R9 : (ZMod 3)[X] := Polynomial.map I3 Q102R9z

noncomputable def Q102Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q102Q0 : (ZMod 3)[X] := Polynomial.map I3 Q102Q0z
noncomputable def Q102E0z : ℤ[X] := (0 : ℤ[X])

theorem Q102_step_0 :
    Q102 ∣ Q102R0 ^ 3 - Q102R1 := by
  have hZ : Q102R0z ^ 3 = Q102z * Q102Q0z + Q102R1z + 3 * Q102E0z := by
    simp only [Q102R0z, Q102z, Q102Q0z, Q102R1z, Q102E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q0, ?_⟩
  change (Polynomial.map I3 Q102R0z) ^ 3 - Polynomial.map I3 Q102R1z =
    Q102 * Polynomial.map I3 Q102Q0z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q1z : ℤ[X] := 1
noncomputable def Q102Q1 : (ZMod 3)[X] := Polynomial.map I3 Q102Q1z
noncomputable def Q102E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q102_step_1 :
    Q102 ∣ Q102R1 ^ 3 - Q102R2 := by
  have hZ : Q102R1z ^ 3 = Q102z * Q102Q1z + Q102R2z + 3 * Q102E1z := by
    simp only [Q102R1z, Q102z, Q102Q1z, Q102R2z, Q102E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q1, ?_⟩
  change (Polynomial.map I3 Q102R1z) ^ 3 - Polynomial.map I3 Q102R2z =
    Q102 * Polynomial.map I3 Q102Q1z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q2z : ℤ[X] := 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q102Q2 : (ZMod 3)[X] := Polynomial.map I3 Q102Q2z
noncomputable def Q102E2z : ℤ[X] := 2 + 8 * X ^ 2 + 4 * X ^ 3 + 16 * X ^ 4 + 8 * X ^ 5 + 28 * X ^ 6 + 16 * X ^ 7 + 37 * X ^ 8 + 24 * X ^ 9 + 45 * X ^ 10 + 26 * X ^ 11 + 43 * X ^ 12 + 27 * X ^ 13 + 37 * X ^ 14 + 21 * X ^ 15 + 24 * X ^ 16 + 13 * X ^ 17 + 14 * X ^ 18 + 7 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21 + X ^ 22

theorem Q102_step_2 :
    Q102 ∣ Q102R2 ^ 3 - Q102R3 := by
  have hZ : Q102R2z ^ 3 = Q102z * Q102Q2z + Q102R3z + 3 * Q102E2z := by
    simp only [Q102R2z, Q102z, Q102Q2z, Q102R3z, Q102E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q2, ?_⟩
  change (Polynomial.map I3 Q102R2z) ^ 3 - Polynomial.map I3 Q102R3z =
    Q102 * Polynomial.map I3 Q102Q2z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q102Q3 : (ZMod 3)[X] := Polynomial.map I3 Q102Q3z
noncomputable def Q102E3z : ℤ[X] := 2 - X ^ 2 - 2 * X ^ 3 - X ^ 4 - 2 * X ^ 5 + 5 * X ^ 6 - 3 * X ^ 7 + X ^ 8 - 3 * X ^ 9 - 4 * X ^ 10 - 4 * X ^ 11 + 4 * X ^ 12 - 3 * X ^ 13 + 5 * X ^ 14 - 5 * X ^ 15 - 4 * X ^ 16 - 5 * X ^ 17 - X ^ 18 - 3 * X ^ 19 + X ^ 20 - 3 * X ^ 21 - X ^ 23

theorem Q102_step_3 :
    Q102 ∣ Q102R3 ^ 3 - Q102R4 := by
  have hZ : Q102R3z ^ 3 = Q102z * Q102Q3z + Q102R4z + 3 * Q102E3z := by
    simp only [Q102R3z, Q102z, Q102Q3z, Q102R4z, Q102E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q3, ?_⟩
  change (Polynomial.map I3 Q102R3z) ^ 3 - Polynomial.map I3 Q102R4z =
    Q102 * Polynomial.map I3 Q102Q3z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q102Q4 : (ZMod 3)[X] := Polynomial.map I3 Q102Q4z
noncomputable def Q102E4z : ℤ[X] := (-1) - X - X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4 - 3 * X ^ 5 - 2 * X ^ 6 - 3 * X ^ 7 - 5 * X ^ 8 - 5 * X ^ 9 - 5 * X ^ 10 - 4 * X ^ 11 - 3 * X ^ 12 - 5 * X ^ 13 - 6 * X ^ 14 - 2 * X ^ 15 + 4 * X ^ 16 + 11 * X ^ 17 + 22 * X ^ 18 + 29 * X ^ 19 + 30 * X ^ 20 + 24 * X ^ 21 + 13 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q102_step_4 :
    Q102 ∣ Q102R4 ^ 3 - Q102R5 := by
  have hZ : Q102R4z ^ 3 = Q102z * Q102Q4z + Q102R5z + 3 * Q102E4z := by
    simp only [Q102R4z, Q102z, Q102Q4z, Q102R5z, Q102E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q4, ?_⟩
  change (Polynomial.map I3 Q102R4z) ^ 3 - Polynomial.map I3 Q102R5z =
    Q102 * Polynomial.map I3 Q102Q4z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q5z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q102Q5 : (ZMod 3)[X] := Polynomial.map I3 Q102Q5z
noncomputable def Q102E5z : ℤ[X] := 2 + 3 * X + X ^ 2 + 7 * X ^ 3 + 14 * X ^ 4 + 11 * X ^ 5 + 20 * X ^ 6 + 32 * X ^ 7 + 26 * X ^ 8 + 31 * X ^ 9 + 42 * X ^ 10 + 38 * X ^ 11 + 35 * X ^ 12 + 36 * X ^ 13 + 28 * X ^ 14 + 22 * X ^ 15 + 19 * X ^ 16 + 12 * X ^ 17 + 6 * X ^ 18 + 3 * X ^ 19 + X ^ 20

theorem Q102_step_5 :
    Q102 ∣ Q102R5 ^ 3 - Q102R6 := by
  have hZ : Q102R5z ^ 3 = Q102z * Q102Q5z + Q102R6z + 3 * Q102E5z := by
    simp only [Q102R5z, Q102z, Q102Q5z, Q102R6z, Q102E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q5, ?_⟩
  change (Polynomial.map I3 Q102R5z) ^ 3 - Polynomial.map I3 Q102R6z =
    Q102 * Polynomial.map I3 Q102Q5z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q6z : ℤ[X] := X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9
noncomputable def Q102Q6 : (ZMod 3)[X] := Polynomial.map I3 Q102Q6z
noncomputable def Q102E6z : ℤ[X] := 2 + 3 * X + 6 * X ^ 2 + 11 * X ^ 3 + 9 * X ^ 4 + 17 * X ^ 5 + 27 * X ^ 6 + 21 * X ^ 7 + 30 * X ^ 8 + 30 * X ^ 9 + 23 * X ^ 10 + 31 * X ^ 11 + 23 * X ^ 12 + 17 * X ^ 13 + 18 * X ^ 14 + 8 * X ^ 15 + 5 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem Q102_step_6 :
    Q102 ∣ Q102R6 ^ 3 - Q102R7 := by
  have hZ : Q102R6z ^ 3 = Q102z * Q102Q6z + Q102R7z + 3 * Q102E6z := by
    simp only [Q102R6z, Q102z, Q102Q6z, Q102R7z, Q102E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q6, ?_⟩
  change (Polynomial.map I3 Q102R6z) ^ 3 - Polynomial.map I3 Q102R7z =
    Q102 * Polynomial.map I3 Q102Q6z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q7z : ℤ[X] := 2 + 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 10 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q102Q7 : (ZMod 3)[X] := Polynomial.map I3 Q102Q7z
noncomputable def Q102E7z : ℤ[X] := 2 + 7 * X + 7 * X ^ 2 + 8 * X ^ 3 + 21 * X ^ 4 + 29 * X ^ 5 + 29 * X ^ 6 + 27 * X ^ 7 + 43 * X ^ 8 + 55 * X ^ 9 + 37 * X ^ 10 + 37 * X ^ 11 + 47 * X ^ 12 + 45 * X ^ 13 + 30 * X ^ 14 + 17 * X ^ 15 + 30 * X ^ 16 + 21 * X ^ 17 + 5 * X ^ 18 + 6 * X ^ 19 + 6 * X ^ 20 + 5 * X ^ 21 - 3 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q102_step_7 :
    Q102 ∣ Q102R7 ^ 3 - Q102R8 := by
  have hZ : Q102R7z ^ 3 = Q102z * Q102Q7z + Q102R8z + 3 * Q102E7z := by
    simp only [Q102R7z, Q102z, Q102Q7z, Q102R8z, Q102E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q7, ?_⟩
  change (Polynomial.map I3 Q102R7z) ^ 3 - Polynomial.map I3 Q102R8z =
    Q102 * Polynomial.map I3 Q102Q7z
  rw [hm]
  unfold Q102
  ring

noncomputable def Q102Q8z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q102Q8 : (ZMod 3)[X] := Polynomial.map I3 Q102Q8z
noncomputable def Q102E8z : ℤ[X] := -X - X ^ 3 - 2 * X ^ 4 - X ^ 5 - 2 * X ^ 6 - X ^ 7 - 2 * X ^ 8 + 3 * X ^ 9 - X ^ 10 + 4 * X ^ 11 + 5 * X ^ 12 + 14 * X ^ 13 + 11 * X ^ 14 + 14 * X ^ 15 + 13 * X ^ 16 + 18 * X ^ 17 + 16 * X ^ 18 + 13 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21

theorem Q102_step_8 :
    Q102 ∣ Q102R8 ^ 3 - Q102R9 := by
  have hZ : Q102R8z ^ 3 = Q102z * Q102Q8z + Q102R9z + 3 * Q102E8z := by
    simp only [Q102R8z, Q102z, Q102Q8z, Q102R9z, Q102E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q102Q8, ?_⟩
  change (Polynomial.map I3 Q102R8z) ^ 3 - Polynomial.map I3 Q102R9z =
    Q102 * Polynomial.map I3 Q102Q8z
  rw [hm]
  unfold Q102
  ring

theorem Q102_chain_0 : Q102 ∣ X ^ (3 ^ 0) - Q102R0 := by
  have hR0 : Q102R0 = X := by
    unfold Q102R0
    simp [Q102R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q102

theorem Q102_chain_1 : Q102 ∣ X ^ (3 ^ 1) - Q102R1 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 0)
    (R := Q102R0) (R' := Q102R1) Q102_chain_0 Q102_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_2 : Q102 ∣ X ^ (3 ^ 2) - Q102R2 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 1)
    (R := Q102R1) (R' := Q102R2) Q102_chain_1 Q102_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_3 : Q102 ∣ X ^ (3 ^ 3) - Q102R3 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 2)
    (R := Q102R2) (R' := Q102R3) Q102_chain_2 Q102_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_4 : Q102 ∣ X ^ (3 ^ 4) - Q102R4 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 3)
    (R := Q102R3) (R' := Q102R4) Q102_chain_3 Q102_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_5 : Q102 ∣ X ^ (3 ^ 5) - Q102R5 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 4)
    (R := Q102R4) (R' := Q102R5) Q102_chain_4 Q102_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_6 : Q102 ∣ X ^ (3 ^ 6) - Q102R6 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 5)
    (R := Q102R5) (R' := Q102R6) Q102_chain_5 Q102_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_7 : Q102 ∣ X ^ (3 ^ 7) - Q102R7 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 6)
    (R := Q102R6) (R' := Q102R7) Q102_chain_6 Q102_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_8 : Q102 ∣ X ^ (3 ^ 8) - Q102R8 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 7)
    (R := Q102R7) (R' := Q102R8) Q102_chain_7 Q102_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_chain_9 : Q102 ∣ X ^ (3 ^ 9) - Q102R9 := by
  have h := dvd_pow_three_step (f := Q102) (n := 3 ^ 8)
    (R := Q102R8) (R' := Q102R9) Q102_chain_8 Q102_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q102_dvd_X_pow_sub_X : Q102 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q102_chain_9
  have hR : Q102R9 = X := by
    unfold Q102R9
    simp [Q102R9z]
  rw [hR] at h
  exact h

noncomputable def Q102U1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2
noncomputable def Q102V1z : ℤ[X] := 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q102C1z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 3 * X ^ 8 + 3 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q102_coprime_R1 : IsCoprime Q102 (Q102R1 - X) := by
  have hZ : Q102U1z * Q102z + Q102V1z * (Q102R1z - X) =
      1 + 3 * Q102C1z := by
    simp only [Q102U1z, Q102V1z, Q102z, Q102R1z, Q102C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q102U1z, Polynomial.map I3 Q102V1z, hm⟩

theorem Q102_coprime_1 : IsCoprime Q102 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q102_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q102R1 - X) + Q102 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q102_coprime_R1

noncomputable def Q102U3z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def Q102V3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def Q102C3z : ℤ[X] := 1 + X + X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 2 * X ^ 8 + 4 * X ^ 9 + 5 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + 3 * X ^ 13 + X ^ 14 + X ^ 15

theorem Q102_coprime_R3 : IsCoprime Q102 (Q102R3 - X) := by
  have hZ : Q102U3z * Q102z + Q102V3z * (Q102R3z - X) =
      1 + 3 * Q102C3z := by
    simp only [Q102U3z, Q102V3z, Q102z, Q102R3z, Q102C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q102U3z, Polynomial.map I3 Q102V3z, hm⟩

theorem Q102_coprime_3 : IsCoprime Q102 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q102_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q102R3 - X) + Q102 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q102_coprime_R3

theorem Q102_irreducible : Irreducible Q102 := by
  refine irreducible_of_rabin3 (f := Q102) Q102_deg (by norm_num : 0 < 9)
    Q102_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q102_coprime_1
  · norm_num at hm
  · simpa using Q102_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q102sz : ℤ[X] := 2 + X ^ 6 + X ^ 9
noncomputable def Q102Iz : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q102 :
    S1_0 + Q102 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q102z = Q102sz - S1_0z + 3 * Q102Iz := by
    unfold Q102z Q102sz S1_0z Q102Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (0 : ZMod 3) (2 : ZMod 3)]
  unfold Q102 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q102sz, Polynomial.C_ofNat] <;> ring

theorem cover_102 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q102, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q102_monic, Q102_deg, Q102_irreducible, S1_0_add_Q102⟩

-- ---------- target (1,1,0): template T1 shift 0 ----------
noncomputable def Q110z : ℤ[X] := 2 + X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q110 : (ZMod 3)[X] := Polynomial.map I3 Q110z

theorem Q110z_monic : Q110z.Monic := by
  unfold Q110z
  rw [show (2 + X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q110z_deg : Q110z.natDegree = 9 := by
  unfold Q110z
  compute_degree!

theorem Q110_monic : Q110.Monic := by
  unfold Q110
  exact Q110z_monic.map I3

theorem Q110_deg : Q110.natDegree = 9 := by
  unfold Q110
  rw [natDegree_map_I3 Q110z_monic, Q110z_deg]

noncomputable def Q110R0z : ℤ[X] := X
noncomputable def Q110R0 : (ZMod 3)[X] := Polynomial.map I3 Q110R0z
noncomputable def Q110R1z : ℤ[X] := X ^ 3
noncomputable def Q110R1 : (ZMod 3)[X] := Polynomial.map I3 Q110R1z
noncomputable def Q110R2z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q110R2 : (ZMod 3)[X] := Polynomial.map I3 Q110R2z
noncomputable def Q110R3z : ℤ[X] := X + X ^ 2 + X ^ 5 + X ^ 7 + 2 * X ^ 8
noncomputable def Q110R3 : (ZMod 3)[X] := Polynomial.map I3 Q110R3z
noncomputable def Q110R4z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 7
noncomputable def Q110R4 : (ZMod 3)[X] := Polynomial.map I3 Q110R4z
noncomputable def Q110R5z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q110R5 : (ZMod 3)[X] := Polynomial.map I3 Q110R5z
noncomputable def Q110R6z : ℤ[X] := 2 + 2 * X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5
noncomputable def Q110R6 : (ZMod 3)[X] := Polynomial.map I3 Q110R6z
noncomputable def Q110R7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q110R7 : (ZMod 3)[X] := Polynomial.map I3 Q110R7z
noncomputable def Q110R8z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q110R8 : (ZMod 3)[X] := Polynomial.map I3 Q110R8z
noncomputable def Q110R9z : ℤ[X] := X
noncomputable def Q110R9 : (ZMod 3)[X] := Polynomial.map I3 Q110R9z

noncomputable def Q110Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q110Q0 : (ZMod 3)[X] := Polynomial.map I3 Q110Q0z
noncomputable def Q110E0z : ℤ[X] := (0 : ℤ[X])

theorem Q110_step_0 :
    Q110 ∣ Q110R0 ^ 3 - Q110R1 := by
  have hZ : Q110R0z ^ 3 = Q110z * Q110Q0z + Q110R1z + 3 * Q110E0z := by
    simp only [Q110R0z, Q110z, Q110Q0z, Q110R1z, Q110E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q0, ?_⟩
  change (Polynomial.map I3 Q110R0z) ^ 3 - Polynomial.map I3 Q110R1z =
    Q110 * Polynomial.map I3 Q110Q0z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q1z : ℤ[X] := 1
noncomputable def Q110Q1 : (ZMod 3)[X] := Polynomial.map I3 Q110Q1z
noncomputable def Q110E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q110_step_1 :
    Q110 ∣ Q110R1 ^ 3 - Q110R2 := by
  have hZ : Q110R1z ^ 3 = Q110z * Q110Q1z + Q110R2z + 3 * Q110E1z := by
    simp only [Q110R1z, Q110z, Q110Q1z, Q110R2z, Q110E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q1, ?_⟩
  change (Polynomial.map I3 Q110R1z) ^ 3 - Polynomial.map I3 Q110R2z =
    Q110 * Polynomial.map I3 Q110Q1z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q2z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 10 + X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q110Q2 : (ZMod 3)[X] := Polynomial.map I3 Q110Q2z
noncomputable def Q110E2z : ℤ[X] := (-1) - X + X ^ 2 - X ^ 3 + 4 * X ^ 4 - X ^ 5 + 10 * X ^ 6 - 2 * X ^ 7 + 17 * X ^ 8 + 2 * X ^ 9 + 25 * X ^ 10 + 5 * X ^ 11 + 28 * X ^ 12 + 8 * X ^ 13 + 26 * X ^ 14 + 11 * X ^ 15 + 22 * X ^ 16 + 10 * X ^ 17 + 13 * X ^ 18 + 6 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21 + X ^ 22

theorem Q110_step_2 :
    Q110 ∣ Q110R2 ^ 3 - Q110R3 := by
  have hZ : Q110R2z ^ 3 = Q110z * Q110Q2z + Q110R3z + 3 * Q110E2z := by
    simp only [Q110R2z, Q110z, Q110Q2z, Q110R3z, Q110E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q2, ?_⟩
  change (Polynomial.map I3 Q110R2z) ^ 3 - Polynomial.map I3 Q110R3z =
    Q110 * Polynomial.map I3 Q110Q2z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q3z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 11 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q110Q3 : (ZMod 3)[X] := Polynomial.map I3 Q110Q3z
noncomputable def Q110E3z : ℤ[X] := -X - 2 * X ^ 2 - 2 * X ^ 3 - X ^ 6 - X ^ 7 - X ^ 8 - X ^ 9 + 3 * X ^ 11 + 2 * X ^ 14 + X ^ 15 + 2 * X ^ 16 + 7 * X ^ 17 + 4 * X ^ 18 - 2 * X ^ 19 + X ^ 20 + X ^ 21 - X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q110_step_3 :
    Q110 ∣ Q110R3 ^ 3 - Q110R4 := by
  have hZ : Q110R3z ^ 3 = Q110z * Q110Q3z + Q110R4z + 3 * Q110E3z := by
    simp only [Q110R3z, Q110z, Q110Q3z, Q110R4z, Q110E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q3, ?_⟩
  change (Polynomial.map I3 Q110R3z) ^ 3 - Polynomial.map I3 Q110R4z =
    Q110 * Polynomial.map I3 Q110Q3z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q4z : ℤ[X] := 2 * X + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q110Q4 : (ZMod 3)[X] := Polynomial.map I3 Q110Q4z
noncomputable def Q110E4z : ℤ[X] := -2 * X - X ^ 3 + X ^ 4 + 4 * X ^ 5 + 10 * X ^ 6 + 13 * X ^ 7 + 13 * X ^ 8 + 9 * X ^ 9 + 7 * X ^ 10 + 7 * X ^ 11 + 7 * X ^ 12 + 4 * X ^ 13 - X ^ 15 - X ^ 16 - X ^ 17 - 2 * X ^ 18 - 2 * X ^ 19 - X ^ 20

theorem Q110_step_4 :
    Q110 ∣ Q110R4 ^ 3 - Q110R5 := by
  have hZ : Q110R4z ^ 3 = Q110z * Q110Q4z + Q110R5z + 3 * Q110E4z := by
    simp only [Q110R4z, Q110z, Q110Q4z, Q110R5z, Q110E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q4, ?_⟩
  change (Polynomial.map I3 Q110R4z) ^ 3 - Polynomial.map I3 Q110R5z =
    Q110 * Polynomial.map I3 Q110Q4z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q110Q5 : (ZMod 3)[X] := Polynomial.map I3 Q110Q5z
noncomputable def Q110E5z : ℤ[X] := (-2) - 2 * X - 2 * X ^ 2 + X ^ 3 - 2 * X ^ 4 + 5 * X ^ 5 + 2 * X ^ 6 + 13 * X ^ 7 + 3 * X ^ 8 + 23 * X ^ 9 + 15 * X ^ 10 + 30 * X ^ 11 + 29 * X ^ 12 + 38 * X ^ 13 + 32 * X ^ 14 + 32 * X ^ 15 + 38 * X ^ 16 + 27 * X ^ 17 + 24 * X ^ 18 + 21 * X ^ 19 + 18 * X ^ 20 + 8 * X ^ 21 + 5 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q110_step_5 :
    Q110 ∣ Q110R5 ^ 3 - Q110R6 := by
  have hZ : Q110R5z ^ 3 = Q110z * Q110Q5z + Q110R6z + 3 * Q110E5z := by
    simp only [Q110R5z, Q110z, Q110Q5z, Q110R6z, Q110E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q5, ?_⟩
  change (Polynomial.map I3 Q110R5z) ^ 3 - Polynomial.map I3 Q110R6z =
    Q110 * Polynomial.map I3 Q110Q5z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q6z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q110Q6 : (ZMod 3)[X] := Polynomial.map I3 Q110Q6z
noncomputable def Q110E6z : ℤ[X] := 2 + 6 * X + 6 * X ^ 2 + 6 * X ^ 3 + 14 * X ^ 4 + 26 * X ^ 5 + 23 * X ^ 6 + 16 * X ^ 7 + 21 * X ^ 8 + 29 * X ^ 9 + 23 * X ^ 10 + 12 * X ^ 11 + 8 * X ^ 12 + 9 * X ^ 13 + 6 * X ^ 14 + 2 * X ^ 15

theorem Q110_step_6 :
    Q110 ∣ Q110R6 ^ 3 - Q110R7 := by
  have hZ : Q110R6z ^ 3 = Q110z * Q110Q6z + Q110R7z + 3 * Q110E6z := by
    simp only [Q110R6z, Q110z, Q110Q6z, Q110R7z, Q110E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q6, ?_⟩
  change (Polynomial.map I3 Q110R6z) ^ 3 - Polynomial.map I3 Q110R7z =
    Q110 * Polynomial.map I3 Q110Q6z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q7z : ℤ[X] := 2 * X ^ 2 + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q110Q7 : (ZMod 3)[X] := Polynomial.map I3 Q110Q7z
noncomputable def Q110E7z : ℤ[X] := 2 + 8 * X + 14 * X ^ 2 + 18 * X ^ 3 + 23 * X ^ 4 + 22 * X ^ 5 + 32 * X ^ 6 + 37 * X ^ 7 + 53 * X ^ 8 + 45 * X ^ 9 + 44 * X ^ 10 + 36 * X ^ 11 + 38 * X ^ 12 + 36 * X ^ 13 + 35 * X ^ 14 + 28 * X ^ 15 + 13 * X ^ 16 + 14 * X ^ 17 + 8 * X ^ 18 + 5 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21

theorem Q110_step_7 :
    Q110 ∣ Q110R7 ^ 3 - Q110R8 := by
  have hZ : Q110R7z ^ 3 = Q110z * Q110Q7z + Q110R8z + 3 * Q110E7z := by
    simp only [Q110R7z, Q110z, Q110Q7z, Q110R8z, Q110E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q7, ?_⟩
  change (Polynomial.map I3 Q110R7z) ^ 3 - Polynomial.map I3 Q110R8z =
    Q110 * Polynomial.map I3 Q110Q7z
  rw [hm]
  unfold Q110
  ring

noncomputable def Q110Q8z : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q110Q8 : (ZMod 3)[X] := Polynomial.map I3 Q110Q8z
noncomputable def Q110E8z : ℤ[X] := 2 - X + 7 * X ^ 2 - X ^ 3 + 10 * X ^ 4 + 2 * X ^ 5 + 16 * X ^ 6 + 14 * X ^ 7 + 23 * X ^ 8 + 20 * X ^ 9 + 25 * X ^ 10 + 23 * X ^ 11 + 30 * X ^ 12 + 31 * X ^ 13 + 36 * X ^ 14 + 31 * X ^ 15 + 27 * X ^ 16 + 21 * X ^ 17 + 19 * X ^ 18 + 17 * X ^ 19 + 14 * X ^ 20 + 9 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q110_step_8 :
    Q110 ∣ Q110R8 ^ 3 - Q110R9 := by
  have hZ : Q110R8z ^ 3 = Q110z * Q110Q8z + Q110R9z + 3 * Q110E8z := by
    simp only [Q110R8z, Q110z, Q110Q8z, Q110R9z, Q110E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q110Q8, ?_⟩
  change (Polynomial.map I3 Q110R8z) ^ 3 - Polynomial.map I3 Q110R9z =
    Q110 * Polynomial.map I3 Q110Q8z
  rw [hm]
  unfold Q110
  ring

theorem Q110_chain_0 : Q110 ∣ X ^ (3 ^ 0) - Q110R0 := by
  have hR0 : Q110R0 = X := by
    unfold Q110R0
    simp [Q110R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q110

theorem Q110_chain_1 : Q110 ∣ X ^ (3 ^ 1) - Q110R1 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 0)
    (R := Q110R0) (R' := Q110R1) Q110_chain_0 Q110_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_2 : Q110 ∣ X ^ (3 ^ 2) - Q110R2 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 1)
    (R := Q110R1) (R' := Q110R2) Q110_chain_1 Q110_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_3 : Q110 ∣ X ^ (3 ^ 3) - Q110R3 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 2)
    (R := Q110R2) (R' := Q110R3) Q110_chain_2 Q110_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_4 : Q110 ∣ X ^ (3 ^ 4) - Q110R4 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 3)
    (R := Q110R3) (R' := Q110R4) Q110_chain_3 Q110_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_5 : Q110 ∣ X ^ (3 ^ 5) - Q110R5 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 4)
    (R := Q110R4) (R' := Q110R5) Q110_chain_4 Q110_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_6 : Q110 ∣ X ^ (3 ^ 6) - Q110R6 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 5)
    (R := Q110R5) (R' := Q110R6) Q110_chain_5 Q110_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_7 : Q110 ∣ X ^ (3 ^ 7) - Q110R7 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 6)
    (R := Q110R6) (R' := Q110R7) Q110_chain_6 Q110_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_8 : Q110 ∣ X ^ (3 ^ 8) - Q110R8 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 7)
    (R := Q110R7) (R' := Q110R8) Q110_chain_7 Q110_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_chain_9 : Q110 ∣ X ^ (3 ^ 9) - Q110R9 := by
  have h := dvd_pow_three_step (f := Q110) (n := 3 ^ 8)
    (R := Q110R8) (R' := Q110R9) Q110_chain_8 Q110_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q110_dvd_X_pow_sub_X : Q110 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q110_chain_9
  have hR : Q110R9 = X := by
    unfold Q110R9
    simp [Q110R9z]
  rw [hR] at h
  exact h

noncomputable def Q110U1z : ℤ[X] := 2 + 2 * X ^ 2
noncomputable def Q110V1z : ℤ[X] := X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q110C1z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q110_coprime_R1 : IsCoprime Q110 (Q110R1 - X) := by
  have hZ : Q110U1z * Q110z + Q110V1z * (Q110R1z - X) =
      1 + 3 * Q110C1z := by
    simp only [Q110U1z, Q110V1z, Q110z, Q110R1z, Q110C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q110U1z, Polynomial.map I3 Q110V1z, hm⟩

theorem Q110_coprime_1 : IsCoprime Q110 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q110_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q110R1 - X) + Q110 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q110_coprime_R1

noncomputable def Q110U3z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q110V3z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q110C3z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 3 * X ^ 6 + 4 * X ^ 7 + 3 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 2 * X ^ 11 + 3 * X ^ 12 + 4 * X ^ 13 + 3 * X ^ 14 + 3 * X ^ 15 + X ^ 16

theorem Q110_coprime_R3 : IsCoprime Q110 (Q110R3 - X) := by
  have hZ : Q110U3z * Q110z + Q110V3z * (Q110R3z - X) =
      1 + 3 * Q110C3z := by
    simp only [Q110U3z, Q110V3z, Q110z, Q110R3z, Q110C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q110U3z, Polynomial.map I3 Q110V3z, hm⟩

theorem Q110_coprime_3 : IsCoprime Q110 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q110_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q110R3 - X) + Q110 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q110_coprime_R3

theorem Q110_irreducible : Irreducible Q110 := by
  refine irreducible_of_rabin3 (f := Q110) Q110_deg (by norm_num : 0 < 9)
    Q110_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q110_coprime_1
  · norm_num at hm
  · simpa using Q110_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q110sz : ℤ[X] := X ^ 3 + X ^ 6 + X ^ 9
noncomputable def Q110Iz : ℤ[X] := 1 + X ^ 2 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q110 :
    S1_0 + Q110 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q110z = Q110sz - S1_0z + 3 * Q110Iz := by
    unfold Q110z Q110sz S1_0z Q110Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (1 : ZMod 3) (0 : ZMod 3)]
  unfold Q110 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q110sz, Polynomial.C_ofNat] <;> ring

theorem cover_110 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q110, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q110_monic, Q110_deg, Q110_irreducible, S1_0_add_Q110⟩

-- ---------- target (1,1,1): template T2 shift 2 ----------
noncomputable def Q111z : ℤ[X] := 2 + X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 8 + X ^ 9
noncomputable def Q111 : (ZMod 3)[X] := Polynomial.map I3 Q111z

theorem Q111z_monic : Q111z.Monic := by
  unfold Q111z
  rw [show (2 + X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q111z_deg : Q111z.natDegree = 9 := by
  unfold Q111z
  compute_degree!

theorem Q111_monic : Q111.Monic := by
  unfold Q111
  exact Q111z_monic.map I3

theorem Q111_deg : Q111.natDegree = 9 := by
  unfold Q111
  rw [natDegree_map_I3 Q111z_monic, Q111z_deg]

noncomputable def Q111R0z : ℤ[X] := X
noncomputable def Q111R0 : (ZMod 3)[X] := Polynomial.map I3 Q111R0z
noncomputable def Q111R1z : ℤ[X] := X ^ 3
noncomputable def Q111R1 : (ZMod 3)[X] := Polynomial.map I3 Q111R1z
noncomputable def Q111R2z : ℤ[X] := 1 + 2 * X + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 8
noncomputable def Q111R2 : (ZMod 3)[X] := Polynomial.map I3 Q111R2z
noncomputable def Q111R3z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q111R3 : (ZMod 3)[X] := Polynomial.map I3 Q111R3z
noncomputable def Q111R4z : ℤ[X] := X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q111R4 : (ZMod 3)[X] := Polynomial.map I3 Q111R4z
noncomputable def Q111R5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q111R5 : (ZMod 3)[X] := Polynomial.map I3 Q111R5z
noncomputable def Q111R6z : ℤ[X] := 2 + 2 * X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q111R6 : (ZMod 3)[X] := Polynomial.map I3 Q111R6z
noncomputable def Q111R7z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q111R7 : (ZMod 3)[X] := Polynomial.map I3 Q111R7z
noncomputable def Q111R8z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def Q111R8 : (ZMod 3)[X] := Polynomial.map I3 Q111R8z
noncomputable def Q111R9z : ℤ[X] := X
noncomputable def Q111R9 : (ZMod 3)[X] := Polynomial.map I3 Q111R9z

noncomputable def Q111Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q111Q0 : (ZMod 3)[X] := Polynomial.map I3 Q111Q0z
noncomputable def Q111E0z : ℤ[X] := (0 : ℤ[X])

theorem Q111_step_0 :
    Q111 ∣ Q111R0 ^ 3 - Q111R1 := by
  have hZ : Q111R0z ^ 3 = Q111z * Q111Q0z + Q111R1z + 3 * Q111E0z := by
    simp only [Q111R0z, Q111z, Q111Q0z, Q111R1z, Q111E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q0, ?_⟩
  change (Polynomial.map I3 Q111R0z) ^ 3 - Polynomial.map I3 Q111R1z =
    Q111 * Polynomial.map I3 Q111Q0z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q1z : ℤ[X] := 1
noncomputable def Q111Q1 : (ZMod 3)[X] := Polynomial.map I3 Q111Q1z
noncomputable def Q111E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 8

theorem Q111_step_1 :
    Q111 ∣ Q111R1 ^ 3 - Q111R2 := by
  have hZ : Q111R1z ^ 3 = Q111z * Q111Q1z + Q111R2z + 3 * Q111E1z := by
    simp only [Q111R1z, Q111z, Q111Q1z, Q111R2z, Q111E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q1, ?_⟩
  change (Polynomial.map I3 Q111R1z) ^ 3 - Polynomial.map I3 Q111R2z =
    Q111 * Polynomial.map I3 Q111Q1z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q2z : ℤ[X] := 2 + X + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q111Q2 : (ZMod 3)[X] := Polynomial.map I3 Q111Q2z
noncomputable def Q111E2z : ℤ[X] := (-1) + 3 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 10 * X ^ 5 + 11 * X ^ 6 + 7 * X ^ 7 + 11 * X ^ 8 + 17 * X ^ 9 + 11 * X ^ 10 + 5 * X ^ 11 + 11 * X ^ 12 + 11 * X ^ 13 + 3 * X ^ 14 - X ^ 15 + 3 * X ^ 16 + 4 * X ^ 17 - 2 * X ^ 18 - 2 * X ^ 19 - X ^ 22 - X ^ 23

theorem Q111_step_2 :
    Q111 ∣ Q111R2 ^ 3 - Q111R3 := by
  have hZ : Q111R2z ^ 3 = Q111z * Q111Q2z + Q111R3z + 3 * Q111E2z := by
    simp only [Q111R2z, Q111z, Q111Q2z, Q111R3z, Q111E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q2, ?_⟩
  change (Polynomial.map I3 Q111R2z) ^ 3 - Polynomial.map I3 Q111R3z =
    Q111 * Polynomial.map I3 Q111Q2z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q3z : ℤ[X] := X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q111Q3 : (ZMod 3)[X] := Polynomial.map I3 Q111Q3z
noncomputable def Q111E3z : ℤ[X] := -X - 2 * X ^ 2 + X ^ 3 + 6 * X ^ 4 + 8 * X ^ 5 + 6 * X ^ 6 + 6 * X ^ 7 + 11 * X ^ 8 + 21 * X ^ 9 + 27 * X ^ 10 + 27 * X ^ 11 + 21 * X ^ 12 + 18 * X ^ 13 + 21 * X ^ 14 + 26 * X ^ 15 + 25 * X ^ 16 + 18 * X ^ 17 + 9 * X ^ 18 + 7 * X ^ 19 + 8 * X ^ 20 + 7 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q111_step_3 :
    Q111 ∣ Q111R3 ^ 3 - Q111R4 := by
  have hZ : Q111R3z ^ 3 = Q111z * Q111Q3z + Q111R4z + 3 * Q111E3z := by
    simp only [Q111R3z, Q111z, Q111Q3z, Q111R4z, Q111E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q3, ?_⟩
  change (Polynomial.map I3 Q111R3z) ^ 3 - Polynomial.map I3 Q111R4z =
    Q111 * Polynomial.map I3 Q111Q3z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q4z : ℤ[X] := 1 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + 2 * X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q111Q4 : (ZMod 3)[X] := Polynomial.map I3 Q111Q4z
noncomputable def Q111E4z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 + 2 * X ^ 6 + 4 * X ^ 7 + 6 * X ^ 8 + 11 * X ^ 9 + 18 * X ^ 10 + 22 * X ^ 11 + 26 * X ^ 12 + 29 * X ^ 13 + 33 * X ^ 14 + 32 * X ^ 15 + 29 * X ^ 16 + 25 * X ^ 17 + 21 * X ^ 18 + 16 * X ^ 19 + 9 * X ^ 20 + 5 * X ^ 21 + 2 * X ^ 22

theorem Q111_step_4 :
    Q111 ∣ Q111R4 ^ 3 - Q111R5 := by
  have hZ : Q111R4z ^ 3 = Q111z * Q111Q4z + Q111R5z + 3 * Q111E4z := by
    simp only [Q111R4z, Q111z, Q111Q4z, Q111R5z, Q111E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q4, ?_⟩
  change (Polynomial.map I3 Q111R4z) ^ 3 - Polynomial.map I3 Q111R5z =
    Q111 * Polynomial.map I3 Q111Q4z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q5z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q111Q5 : (ZMod 3)[X] := Polynomial.map I3 Q111Q5z
noncomputable def Q111E5z : ℤ[X] := (-1) + X + 4 * X ^ 2 + 3 * X ^ 3 + 7 * X ^ 4 + 11 * X ^ 5 + 7 * X ^ 6 + 15 * X ^ 7 + 15 * X ^ 8 + 17 * X ^ 9 + 23 * X ^ 10 + 19 * X ^ 11 + 25 * X ^ 12 + 15 * X ^ 13 + 16 * X ^ 14 + 20 * X ^ 15 + 14 * X ^ 16 + 16 * X ^ 17 + 8 * X ^ 18 + 9 * X ^ 19 + 5 * X ^ 20 + 3 * X ^ 21 + 4 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q111_step_5 :
    Q111 ∣ Q111R5 ^ 3 - Q111R6 := by
  have hZ : Q111R5z ^ 3 = Q111z * Q111Q5z + Q111R6z + 3 * Q111E5z := by
    simp only [Q111R5z, Q111z, Q111Q5z, Q111R6z, Q111E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q5, ?_⟩
  change (Polynomial.map I3 Q111R5z) ^ 3 - Polynomial.map I3 Q111R6z =
    Q111 * Polynomial.map I3 Q111Q5z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q6z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q111Q6 : (ZMod 3)[X] := Polynomial.map I3 Q111Q6z
noncomputable def Q111E6z : ℤ[X] := 2 + 7 * X + 6 * X ^ 2 + 4 * X ^ 3 + 14 * X ^ 4 + 17 * X ^ 5 + 14 * X ^ 6 + 22 * X ^ 7 + 28 * X ^ 8 + 28 * X ^ 9 + 30 * X ^ 10 + 23 * X ^ 11 + 32 * X ^ 12 + 27 * X ^ 13 + 20 * X ^ 14 + 23 * X ^ 15 + 20 * X ^ 16 + 11 * X ^ 17 + 14 * X ^ 18 + X ^ 19 + 13 * X ^ 20 - 2 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q111_step_6 :
    Q111 ∣ Q111R6 ^ 3 - Q111R7 := by
  have hZ : Q111R6z ^ 3 = Q111z * Q111Q6z + Q111R7z + 3 * Q111E6z := by
    simp only [Q111R6z, Q111z, Q111Q6z, Q111R7z, Q111E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q6, ?_⟩
  change (Polynomial.map I3 Q111R6z) ^ 3 - Polynomial.map I3 Q111R7z =
    Q111 * Polynomial.map I3 Q111Q6z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q7z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q111Q7 : (ZMod 3)[X] := Polynomial.map I3 Q111Q7z
noncomputable def Q111E7z : ℤ[X] := -X ^ 2 + X ^ 3 + 7 * X ^ 4 + 6 * X ^ 5 + 4 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 17 * X ^ 9 + 23 * X ^ 10 + 17 * X ^ 11 + 15 * X ^ 12 + 12 * X ^ 13 + 12 * X ^ 14 + 19 * X ^ 15 + 20 * X ^ 16 + 13 * X ^ 17 + 6 * X ^ 18 + 4 * X ^ 19 + 5 * X ^ 20 + 6 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q111_step_7 :
    Q111 ∣ Q111R7 ^ 3 - Q111R8 := by
  have hZ : Q111R7z ^ 3 = Q111z * Q111Q7z + Q111R8z + 3 * Q111E7z := by
    simp only [Q111R7z, Q111z, Q111Q7z, Q111R8z, Q111E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q7, ?_⟩
  change (Polynomial.map I3 Q111R7z) ^ 3 - Polynomial.map I3 Q111R8z =
    Q111 * Polynomial.map I3 Q111Q7z
  rw [hm]
  unfold Q111
  ring

noncomputable def Q111Q8z : ℤ[X] := X + X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q111Q8 : (ZMod 3)[X] := Polynomial.map I3 Q111Q8z
noncomputable def Q111E8z : ℤ[X] := -X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - 2 * X ^ 6 + 5 * X ^ 8 + 10 * X ^ 9 + 18 * X ^ 10 + 28 * X ^ 11 + 36 * X ^ 12 + 41 * X ^ 13 + 39 * X ^ 14 + 34 * X ^ 15 + 29 * X ^ 16 + 21 * X ^ 17 + 12 * X ^ 18 + 7 * X ^ 19 + 4 * X ^ 20 + X ^ 21 + X ^ 22 - X ^ 23

theorem Q111_step_8 :
    Q111 ∣ Q111R8 ^ 3 - Q111R9 := by
  have hZ : Q111R8z ^ 3 = Q111z * Q111Q8z + Q111R9z + 3 * Q111E8z := by
    simp only [Q111R8z, Q111z, Q111Q8z, Q111R9z, Q111E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q111Q8, ?_⟩
  change (Polynomial.map I3 Q111R8z) ^ 3 - Polynomial.map I3 Q111R9z =
    Q111 * Polynomial.map I3 Q111Q8z
  rw [hm]
  unfold Q111
  ring

theorem Q111_chain_0 : Q111 ∣ X ^ (3 ^ 0) - Q111R0 := by
  have hR0 : Q111R0 = X := by
    unfold Q111R0
    simp [Q111R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q111

theorem Q111_chain_1 : Q111 ∣ X ^ (3 ^ 1) - Q111R1 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 0)
    (R := Q111R0) (R' := Q111R1) Q111_chain_0 Q111_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_2 : Q111 ∣ X ^ (3 ^ 2) - Q111R2 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 1)
    (R := Q111R1) (R' := Q111R2) Q111_chain_1 Q111_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_3 : Q111 ∣ X ^ (3 ^ 3) - Q111R3 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 2)
    (R := Q111R2) (R' := Q111R3) Q111_chain_2 Q111_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_4 : Q111 ∣ X ^ (3 ^ 4) - Q111R4 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 3)
    (R := Q111R3) (R' := Q111R4) Q111_chain_3 Q111_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_5 : Q111 ∣ X ^ (3 ^ 5) - Q111R5 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 4)
    (R := Q111R4) (R' := Q111R5) Q111_chain_4 Q111_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_6 : Q111 ∣ X ^ (3 ^ 6) - Q111R6 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 5)
    (R := Q111R5) (R' := Q111R6) Q111_chain_5 Q111_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_7 : Q111 ∣ X ^ (3 ^ 7) - Q111R7 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 6)
    (R := Q111R6) (R' := Q111R7) Q111_chain_6 Q111_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_8 : Q111 ∣ X ^ (3 ^ 8) - Q111R8 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 7)
    (R := Q111R7) (R' := Q111R8) Q111_chain_7 Q111_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_chain_9 : Q111 ∣ X ^ (3 ^ 9) - Q111R9 := by
  have h := dvd_pow_three_step (f := Q111) (n := 3 ^ 8)
    (R := Q111R8) (R' := Q111R9) Q111_chain_8 Q111_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q111_dvd_X_pow_sub_X : Q111 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q111_chain_9
  have hR : Q111R9 = X := by
    unfold Q111R9
    simp [Q111R9z]
  rw [hR] at h
  exact h

noncomputable def Q111U1z : ℤ[X] := 2
noncomputable def Q111V1z : ℤ[X] := 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def Q111C1z : ℤ[X] := 1 + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 8 + X ^ 9

theorem Q111_coprime_R1 : IsCoprime Q111 (Q111R1 - X) := by
  have hZ : Q111U1z * Q111z + Q111V1z * (Q111R1z - X) =
      1 + 3 * Q111C1z := by
    simp only [Q111U1z, Q111V1z, Q111z, Q111R1z, Q111C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q111U1z, Polynomial.map I3 Q111V1z, hm⟩

theorem Q111_coprime_1 : IsCoprime Q111 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q111_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q111R1 - X) + Q111 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q111_coprime_R1

noncomputable def Q111U3z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q111V3z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8
noncomputable def Q111C3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 7 * X ^ 6 + 7 * X ^ 7 + 7 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 6 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + 3 * X ^ 14 + 3 * X ^ 15 + X ^ 16

theorem Q111_coprime_R3 : IsCoprime Q111 (Q111R3 - X) := by
  have hZ : Q111U3z * Q111z + Q111V3z * (Q111R3z - X) =
      1 + 3 * Q111C3z := by
    simp only [Q111U3z, Q111V3z, Q111z, Q111R3z, Q111C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q111U3z, Polynomial.map I3 Q111V3z, hm⟩

theorem Q111_coprime_3 : IsCoprime Q111 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q111_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q111R3 - X) + Q111 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q111_coprime_R3

theorem Q111_irreducible : Irreducible Q111 := by
  refine irreducible_of_rabin3 (f := Q111) Q111_deg (by norm_num : 0 < 9)
    Q111_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q111_coprime_1
  · norm_num at hm
  · simpa using Q111_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q111sz : ℤ[X] := 1 + X ^ 3 + X ^ 6 + X ^ 9
noncomputable def Q111Iz : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 8

theorem S2_2_add_Q111 :
    S2_2 + Q111 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q111z = Q111sz - S2_2z + 3 * Q111Iz := by
    unfold Q111z Q111sz S2_2z Q111Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (1 : ZMod 3) (1 : ZMod 3)]
  unfold Q111 S2_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q111sz, Polynomial.C_ofNat] <;> ring

theorem cover_111 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S2_2, Q111, S2_2_monic, S2_2_deg, S2_2_irreducible,
    Q111_monic, Q111_deg, Q111_irreducible, S2_2_add_Q111⟩

-- ---------- target (1,1,2): template T1 shift 1 ----------
noncomputable def Q112z : ℤ[X] := 1 + X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q112 : (ZMod 3)[X] := Polynomial.map I3 Q112z

theorem Q112z_monic : Q112z.Monic := by
  unfold Q112z
  rw [show (1 + X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q112z_deg : Q112z.natDegree = 9 := by
  unfold Q112z
  compute_degree!

theorem Q112_monic : Q112.Monic := by
  unfold Q112
  exact Q112z_monic.map I3

theorem Q112_deg : Q112.natDegree = 9 := by
  unfold Q112
  rw [natDegree_map_I3 Q112z_monic, Q112z_deg]

noncomputable def Q112R0z : ℤ[X] := X
noncomputable def Q112R0 : (ZMod 3)[X] := Polynomial.map I3 Q112R0z
noncomputable def Q112R1z : ℤ[X] := X ^ 3
noncomputable def Q112R1 : (ZMod 3)[X] := Polynomial.map I3 Q112R1z
noncomputable def Q112R2z : ℤ[X] := 2 + 2 * X + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q112R2 : (ZMod 3)[X] := Polynomial.map I3 Q112R2z
noncomputable def Q112R3z : ℤ[X] := X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8
noncomputable def Q112R3 : (ZMod 3)[X] := Polynomial.map I3 Q112R3z
noncomputable def Q112R4z : ℤ[X] := 1 + 2 * X + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q112R4 : (ZMod 3)[X] := Polynomial.map I3 Q112R4z
noncomputable def Q112R5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q112R5 : (ZMod 3)[X] := Polynomial.map I3 Q112R5z
noncomputable def Q112R6z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q112R6 : (ZMod 3)[X] := Polynomial.map I3 Q112R6z
noncomputable def Q112R7z : ℤ[X] := 1 + X ^ 3 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q112R7 : (ZMod 3)[X] := Polynomial.map I3 Q112R7z
noncomputable def Q112R8z : ℤ[X] := X + X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7
noncomputable def Q112R8 : (ZMod 3)[X] := Polynomial.map I3 Q112R8z
noncomputable def Q112R9z : ℤ[X] := X
noncomputable def Q112R9 : (ZMod 3)[X] := Polynomial.map I3 Q112R9z

noncomputable def Q112Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q112Q0 : (ZMod 3)[X] := Polynomial.map I3 Q112Q0z
noncomputable def Q112E0z : ℤ[X] := (0 : ℤ[X])

theorem Q112_step_0 :
    Q112 ∣ Q112R0 ^ 3 - Q112R1 := by
  have hZ : Q112R0z ^ 3 = Q112z * Q112Q0z + Q112R1z + 3 * Q112E0z := by
    simp only [Q112R0z, Q112z, Q112Q0z, Q112R1z, Q112E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q0, ?_⟩
  change (Polynomial.map I3 Q112R0z) ^ 3 - Polynomial.map I3 Q112R1z =
    Q112 * Polynomial.map I3 Q112Q0z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q1z : ℤ[X] := 1
noncomputable def Q112Q1 : (ZMod 3)[X] := Polynomial.map I3 Q112Q1z
noncomputable def Q112E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q112_step_1 :
    Q112 ∣ Q112R1 ^ 3 - Q112R2 := by
  have hZ : Q112R1z ^ 3 = Q112z * Q112Q1z + Q112R2z + 3 * Q112E1z := by
    simp only [Q112R1z, Q112z, Q112Q1z, Q112R2z, Q112E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q1, ?_⟩
  change (Polynomial.map I3 Q112R1z) ^ 3 - Polynomial.map I3 Q112R2z =
    Q112 * Polynomial.map I3 Q112Q1z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q2z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 10 + X ^ 14 + X ^ 15
noncomputable def Q112Q2 : (ZMod 3)[X] := Polynomial.map I3 Q112Q2z
noncomputable def Q112E2z : ℤ[X] := 2 + 7 * X + 7 * X ^ 2 + 4 * X ^ 3 + 9 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6 + 28 * X ^ 7 + 31 * X ^ 8 + 29 * X ^ 9 + 29 * X ^ 10 + 33 * X ^ 11 + 39 * X ^ 12 + 43 * X ^ 13 + 44 * X ^ 14 + 36 * X ^ 15 + 28 * X ^ 16 + 24 * X ^ 17 + 21 * X ^ 18 + 19 * X ^ 19 + 16 * X ^ 20 + 11 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q112_step_2 :
    Q112 ∣ Q112R2 ^ 3 - Q112R3 := by
  have hZ : Q112R2z ^ 3 = Q112z * Q112Q2z + Q112R3z + 3 * Q112E2z := by
    simp only [Q112R2z, Q112z, Q112Q2z, Q112R3z, Q112E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q2, ?_⟩
  change (Polynomial.map I3 Q112R2z) ^ 3 - Polynomial.map I3 Q112R3z =
    Q112 * Polynomial.map I3 Q112Q2z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q3z : ℤ[X] := 2 + 2 * X + X ^ 2 + X ^ 3 + X ^ 5 + 2 * X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q112Q3 : (ZMod 3)[X] := Polynomial.map I3 Q112Q3z
noncomputable def Q112E3z : ℤ[X] := (-1) - 2 * X - X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 - 3 * X ^ 6 - 2 * X ^ 8 - X ^ 9 + 3 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + 3 * X ^ 13 + 3 * X ^ 14 - X ^ 15 + X ^ 16 + 2 * X ^ 17 - X ^ 18 - X ^ 19

theorem Q112_step_3 :
    Q112 ∣ Q112R3 ^ 3 - Q112R4 := by
  have hZ : Q112R3z ^ 3 = Q112z * Q112Q3z + Q112R4z + 3 * Q112E3z := by
    simp only [Q112R3z, Q112z, Q112Q3z, Q112R4z, Q112E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q3, ?_⟩
  change (Polynomial.map I3 Q112R3z) ^ 3 - Polynomial.map I3 Q112R4z =
    Q112 * Polynomial.map I3 Q112Q3z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q4z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q112Q4 : (ZMod 3)[X] := Polynomial.map I3 Q112Q4z
noncomputable def Q112E4z : ℤ[X] := (-1) + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 6 + 11 * X ^ 7 + 11 * X ^ 8 + 14 * X ^ 9 + 13 * X ^ 10 + 10 * X ^ 11 + 20 * X ^ 12 + 17 * X ^ 13 + 26 * X ^ 14 + 24 * X ^ 15 + 19 * X ^ 16 + 19 * X ^ 17 + 9 * X ^ 18 + 14 * X ^ 19 + 12 * X ^ 20 + 11 * X ^ 21 + 8 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q112_step_4 :
    Q112 ∣ Q112R4 ^ 3 - Q112R5 := by
  have hZ : Q112R4z ^ 3 = Q112z * Q112Q4z + Q112R5z + 3 * Q112E4z := by
    simp only [Q112R4z, Q112z, Q112Q4z, Q112R5z, Q112E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q4, ?_⟩
  change (Polynomial.map I3 Q112R4z) ^ 3 - Polynomial.map I3 Q112R5z =
    Q112 * Polynomial.map I3 Q112Q4z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 11 + X ^ 12
noncomputable def Q112Q5 : (ZMod 3)[X] := Polynomial.map I3 Q112Q5z
noncomputable def Q112E5z : ℤ[X] := 2 + 7 * X + 14 * X ^ 2 + 25 * X ^ 3 + 33 * X ^ 4 + 40 * X ^ 5 + 46 * X ^ 6 + 52 * X ^ 7 + 54 * X ^ 8 + 52 * X ^ 9 + 47 * X ^ 10 + 39 * X ^ 11 + 31 * X ^ 12 + 25 * X ^ 13 + 18 * X ^ 14 + 11 * X ^ 15 + 6 * X ^ 16 + 3 * X ^ 17 + 2 * X ^ 18 + X ^ 19

theorem Q112_step_5 :
    Q112 ∣ Q112R5 ^ 3 - Q112R6 := by
  have hZ : Q112R5z ^ 3 = Q112z * Q112Q5z + Q112R6z + 3 * Q112E5z := by
    simp only [Q112R5z, Q112z, Q112Q5z, Q112R6z, Q112E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q5, ?_⟩
  change (Polynomial.map I3 Q112R5z) ^ 3 - Polynomial.map I3 Q112R6z =
    Q112 * Polynomial.map I3 Q112Q5z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q6z : ℤ[X] := 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9
noncomputable def Q112Q6 : (ZMod 3)[X] := Polynomial.map I3 Q112Q6z
noncomputable def Q112E6z : ℤ[X] := 2 * X ^ 2 - X ^ 3 + 5 * X ^ 4 + X ^ 5 + 10 * X ^ 6 + 5 * X ^ 7 + 16 * X ^ 8 + 12 * X ^ 9 + 25 * X ^ 10 + 20 * X ^ 11 + 26 * X ^ 12 + 20 * X ^ 13 + 21 * X ^ 14 + 17 * X ^ 15 + 14 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem Q112_step_6 :
    Q112 ∣ Q112R6 ^ 3 - Q112R7 := by
  have hZ : Q112R6z ^ 3 = Q112z * Q112Q6z + Q112R7z + 3 * Q112E6z := by
    simp only [Q112R6z, Q112z, Q112Q6z, Q112R7z, Q112E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q6, ?_⟩
  change (Polynomial.map I3 Q112R6z) ^ 3 - Polynomial.map I3 Q112R7z =
    Q112 * Polynomial.map I3 Q112Q6z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q7z : ℤ[X] := 1 + X + X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q112Q7 : (ZMod 3)[X] := Polynomial.map I3 Q112Q7z
noncomputable def Q112E7z : ℤ[X] := -X - X ^ 2 - 2 * X ^ 4 - 2 * X ^ 5 + X ^ 6 - X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + 7 * X ^ 11 + 7 * X ^ 12 + 12 * X ^ 13 + 14 * X ^ 14 + 12 * X ^ 15 + 15 * X ^ 16 + 14 * X ^ 17 + 16 * X ^ 18 + 20 * X ^ 19 + 21 * X ^ 20 + 21 * X ^ 21 + 14 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q112_step_7 :
    Q112 ∣ Q112R7 ^ 3 - Q112R8 := by
  have hZ : Q112R7z ^ 3 = Q112z * Q112Q7z + Q112R8z + 3 * Q112E7z := by
    simp only [Q112R7z, Q112z, Q112Q7z, Q112R8z, Q112E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q7, ?_⟩
  change (Polynomial.map I3 Q112R7z) ^ 3 - Polynomial.map I3 Q112R8z =
    Q112 * Polynomial.map I3 Q112Q7z
  rw [hm]
  unfold Q112
  ring

noncomputable def Q112Q8z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 4 + X ^ 5 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q112Q8 : (ZMod 3)[X] := Polynomial.map I3 Q112Q8z
noncomputable def Q112E8z : ℤ[X] := -X - X ^ 2 - X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 + X ^ 8 + 5 * X ^ 10 + 6 * X ^ 11 + 2 * X ^ 12 + 9 * X ^ 13 + 8 * X ^ 14 + 4 * X ^ 15 + 7 * X ^ 16 + 4 * X ^ 17 + 2 * X ^ 18 + 6 * X ^ 19 - 2 * X ^ 20 + 2 * X ^ 21

theorem Q112_step_8 :
    Q112 ∣ Q112R8 ^ 3 - Q112R9 := by
  have hZ : Q112R8z ^ 3 = Q112z * Q112Q8z + Q112R9z + 3 * Q112E8z := by
    simp only [Q112R8z, Q112z, Q112Q8z, Q112R9z, Q112E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q112Q8, ?_⟩
  change (Polynomial.map I3 Q112R8z) ^ 3 - Polynomial.map I3 Q112R9z =
    Q112 * Polynomial.map I3 Q112Q8z
  rw [hm]
  unfold Q112
  ring

theorem Q112_chain_0 : Q112 ∣ X ^ (3 ^ 0) - Q112R0 := by
  have hR0 : Q112R0 = X := by
    unfold Q112R0
    simp [Q112R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q112

theorem Q112_chain_1 : Q112 ∣ X ^ (3 ^ 1) - Q112R1 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 0)
    (R := Q112R0) (R' := Q112R1) Q112_chain_0 Q112_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_2 : Q112 ∣ X ^ (3 ^ 2) - Q112R2 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 1)
    (R := Q112R1) (R' := Q112R2) Q112_chain_1 Q112_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_3 : Q112 ∣ X ^ (3 ^ 3) - Q112R3 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 2)
    (R := Q112R2) (R' := Q112R3) Q112_chain_2 Q112_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_4 : Q112 ∣ X ^ (3 ^ 4) - Q112R4 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 3)
    (R := Q112R3) (R' := Q112R4) Q112_chain_3 Q112_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_5 : Q112 ∣ X ^ (3 ^ 5) - Q112R5 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 4)
    (R := Q112R4) (R' := Q112R5) Q112_chain_4 Q112_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_6 : Q112 ∣ X ^ (3 ^ 6) - Q112R6 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 5)
    (R := Q112R5) (R' := Q112R6) Q112_chain_5 Q112_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_7 : Q112 ∣ X ^ (3 ^ 7) - Q112R7 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 6)
    (R := Q112R6) (R' := Q112R7) Q112_chain_6 Q112_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_8 : Q112 ∣ X ^ (3 ^ 8) - Q112R8 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 7)
    (R := Q112R7) (R' := Q112R8) Q112_chain_7 Q112_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_chain_9 : Q112 ∣ X ^ (3 ^ 9) - Q112R9 := by
  have h := dvd_pow_three_step (f := Q112) (n := 3 ^ 8)
    (R := Q112R8) (R' := Q112R9) Q112_chain_8 Q112_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q112_dvd_X_pow_sub_X : Q112 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q112_chain_9
  have hR : Q112R9 = X := by
    unfold Q112R9
    simp [Q112R9z]
  rw [hR] at h
  exact h

noncomputable def Q112U1z : ℤ[X] := 1 + X + 2 * X ^ 2
noncomputable def Q112V1z : ℤ[X] := 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q112C1z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q112_coprime_R1 : IsCoprime Q112 (Q112R1 - X) := by
  have hZ : Q112U1z * Q112z + Q112V1z * (Q112R1z - X) =
      1 + 3 * Q112C1z := by
    simp only [Q112U1z, Q112V1z, Q112z, Q112R1z, Q112C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q112U1z, Polynomial.map I3 Q112V1z, hm⟩

theorem Q112_coprime_1 : IsCoprime Q112 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q112_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q112R1 - X) + Q112 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q112_coprime_R1

noncomputable def Q112U3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def Q112V3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q112C3z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 7 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 6 * X ^ 10 + 5 * X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + X ^ 15

theorem Q112_coprime_R3 : IsCoprime Q112 (Q112R3 - X) := by
  have hZ : Q112U3z * Q112z + Q112V3z * (Q112R3z - X) =
      1 + 3 * Q112C3z := by
    simp only [Q112U3z, Q112V3z, Q112z, Q112R3z, Q112C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q112U3z, Polynomial.map I3 Q112V3z, hm⟩

theorem Q112_coprime_3 : IsCoprime Q112 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q112_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q112R3 - X) + Q112 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q112_coprime_R3

theorem Q112_irreducible : Irreducible Q112 := by
  refine irreducible_of_rabin3 (f := Q112) Q112_deg (by norm_num : 0 < 9)
    Q112_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q112_coprime_1
  · norm_num at hm
  · simpa using Q112_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q112sz : ℤ[X] := 2 + X ^ 3 + X ^ 6 + X ^ 9
noncomputable def Q112Iz : ℤ[X] := X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S1_1_add_Q112 :
    S1_1 + Q112 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q112z = Q112sz - S1_1z + 3 * Q112Iz := by
    unfold Q112z Q112sz S1_1z Q112Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (1 : ZMod 3) (2 : ZMod 3)]
  unfold Q112 S1_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q112sz, Polynomial.C_ofNat] <;> ring

theorem cover_112 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_1, Q112, S1_1_monic, S1_1_deg, S1_1_irreducible,
    Q112_monic, Q112_deg, Q112_irreducible, S1_1_add_Q112⟩

-- ---------- target (1,2,0): template T2 shift 0 ----------
noncomputable def Q120z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q120 : (ZMod 3)[X] := Polynomial.map I3 Q120z

theorem Q120z_monic : Q120z.Monic := by
  unfold Q120z
  rw [show (2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q120z_deg : Q120z.natDegree = 9 := by
  unfold Q120z
  compute_degree!

theorem Q120_monic : Q120.Monic := by
  unfold Q120
  exact Q120z_monic.map I3

theorem Q120_deg : Q120.natDegree = 9 := by
  unfold Q120
  rw [natDegree_map_I3 Q120z_monic, Q120z_deg]

noncomputable def Q120R0z : ℤ[X] := X
noncomputable def Q120R0 : (ZMod 3)[X] := Polynomial.map I3 Q120R0z
noncomputable def Q120R1z : ℤ[X] := X ^ 3
noncomputable def Q120R1 : (ZMod 3)[X] := Polynomial.map I3 Q120R1z
noncomputable def Q120R2z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q120R2 : (ZMod 3)[X] := Polynomial.map I3 Q120R2z
noncomputable def Q120R3z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 8
noncomputable def Q120R3 : (ZMod 3)[X] := Polynomial.map I3 Q120R3z
noncomputable def Q120R4z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q120R4 : (ZMod 3)[X] := Polynomial.map I3 Q120R4z
noncomputable def Q120R5z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q120R5 : (ZMod 3)[X] := Polynomial.map I3 Q120R5z
noncomputable def Q120R6z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q120R6 : (ZMod 3)[X] := Polynomial.map I3 Q120R6z
noncomputable def Q120R7z : ℤ[X] := 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 8
noncomputable def Q120R7 : (ZMod 3)[X] := Polynomial.map I3 Q120R7z
noncomputable def Q120R8z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def Q120R8 : (ZMod 3)[X] := Polynomial.map I3 Q120R8z
noncomputable def Q120R9z : ℤ[X] := X
noncomputable def Q120R9 : (ZMod 3)[X] := Polynomial.map I3 Q120R9z

noncomputable def Q120Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q120Q0 : (ZMod 3)[X] := Polynomial.map I3 Q120Q0z
noncomputable def Q120E0z : ℤ[X] := (0 : ℤ[X])

theorem Q120_step_0 :
    Q120 ∣ Q120R0 ^ 3 - Q120R1 := by
  have hZ : Q120R0z ^ 3 = Q120z * Q120Q0z + Q120R1z + 3 * Q120E0z := by
    simp only [Q120R0z, Q120z, Q120Q0z, Q120R1z, Q120E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q0, ?_⟩
  change (Polynomial.map I3 Q120R0z) ^ 3 - Polynomial.map I3 Q120R1z =
    Q120 * Polynomial.map I3 Q120Q0z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q1z : ℤ[X] := 1
noncomputable def Q120Q1 : (ZMod 3)[X] := Polynomial.map I3 Q120Q1z
noncomputable def Q120E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q120_step_1 :
    Q120 ∣ Q120R1 ^ 3 - Q120R2 := by
  have hZ : Q120R1z ^ 3 = Q120z * Q120Q1z + Q120R2z + 3 * Q120E1z := by
    simp only [Q120R1z, Q120z, Q120Q1z, Q120R2z, Q120E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q1, ?_⟩
  change (Polynomial.map I3 Q120R1z) ^ 3 - Polynomial.map I3 Q120R2z =
    Q120 * Polynomial.map I3 Q120Q1z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 8 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q120Q2 : (ZMod 3)[X] := Polynomial.map I3 Q120Q2z
noncomputable def Q120E2z : ℤ[X] := (-1) - 2 * X ^ 2 - X ^ 3 - X ^ 5 - 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 4 * X ^ 10 + 7 * X ^ 11 + 8 * X ^ 12 + 10 * X ^ 13 + 10 * X ^ 14 + 12 * X ^ 15 + 12 * X ^ 16 + 10 * X ^ 17 + 8 * X ^ 18 + 5 * X ^ 19 + 3 * X ^ 20 + X ^ 21

theorem Q120_step_2 :
    Q120 ∣ Q120R2 ^ 3 - Q120R3 := by
  have hZ : Q120R2z ^ 3 = Q120z * Q120Q2z + Q120R3z + 3 * Q120E2z := by
    simp only [Q120R2z, Q120z, Q120Q2z, Q120R3z, Q120E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q2, ?_⟩
  change (Polynomial.map I3 Q120R2z) ^ 3 - Polynomial.map I3 Q120R3z =
    Q120 * Polynomial.map I3 Q120Q2z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q3z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 7 + X ^ 9 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q120Q3 : (ZMod 3)[X] := Polynomial.map I3 Q120Q3z
noncomputable def Q120E3z : ℤ[X] := 1 - X + 8 * X ^ 2 + 5 * X ^ 3 + 8 * X ^ 4 + 22 * X ^ 5 + 15 * X ^ 6 + 26 * X ^ 7 + 29 * X ^ 8 + 22 * X ^ 9 + 34 * X ^ 10 + 22 * X ^ 11 + 20 * X ^ 12 + 22 * X ^ 13 + 10 * X ^ 14 + 12 * X ^ 15 + 8 * X ^ 16 + X ^ 17 + 3 * X ^ 18 - X ^ 19 - 2 * X ^ 20 - X ^ 21 - 2 * X ^ 22 - X ^ 23

theorem Q120_step_3 :
    Q120 ∣ Q120R3 ^ 3 - Q120R4 := by
  have hZ : Q120R3z ^ 3 = Q120z * Q120Q3z + Q120R4z + 3 * Q120E3z := by
    simp only [Q120R3z, Q120z, Q120Q3z, Q120R4z, Q120E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q3, ?_⟩
  change (Polynomial.map I3 Q120R3z) ^ 3 - Polynomial.map I3 Q120R4z =
    Q120 * Polynomial.map I3 Q120Q3z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q4z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q120Q4 : (ZMod 3)[X] := Polynomial.map I3 Q120Q4z
noncomputable def Q120E4z : ℤ[X] := -X ^ 2 + 3 * X ^ 4 + X ^ 5 + 7 * X ^ 7 + 9 * X ^ 8 + 5 * X ^ 9 + 12 * X ^ 10 + 18 * X ^ 11 + 16 * X ^ 12 + 18 * X ^ 13 + 25 * X ^ 14 + 21 * X ^ 15 + 19 * X ^ 16 + 19 * X ^ 17 + 18 * X ^ 18 + 13 * X ^ 19 + 11 * X ^ 20 + 8 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q120_step_4 :
    Q120 ∣ Q120R4 ^ 3 - Q120R5 := by
  have hZ : Q120R4z ^ 3 = Q120z * Q120Q4z + Q120R5z + 3 * Q120E4z := by
    simp only [Q120R4z, Q120z, Q120Q4z, Q120R5z, Q120E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q4, ?_⟩
  change (Polynomial.map I3 Q120R4z) ^ 3 - Polynomial.map I3 Q120R5z =
    Q120 * Polynomial.map I3 Q120Q4z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q120Q5 : (ZMod 3)[X] := Polynomial.map I3 Q120Q5z
noncomputable def Q120E5z : ℤ[X] := (-1) - X + X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 10 * X ^ 6 + 14 * X ^ 7 + 19 * X ^ 8 + 21 * X ^ 9 + 30 * X ^ 10 + 30 * X ^ 11 + 37 * X ^ 12 + 32 * X ^ 13 + 35 * X ^ 14 + 30 * X ^ 15 + 30 * X ^ 16 + 16 * X ^ 17 + 22 * X ^ 18 + 12 * X ^ 19 + 8 * X ^ 20 + 4 * X ^ 21 + 5 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q120_step_5 :
    Q120 ∣ Q120R5 ^ 3 - Q120R6 := by
  have hZ : Q120R5z ^ 3 = Q120z * Q120Q5z + Q120R6z + 3 * Q120E5z := by
    simp only [Q120R5z, Q120z, Q120Q5z, Q120R6z, Q120E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q5, ?_⟩
  change (Polynomial.map I3 Q120R5z) ^ 3 - Polynomial.map I3 Q120R6z =
    Q120 * Polynomial.map I3 Q120Q5z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q6z : ℤ[X] := 2 + X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q120Q6 : (ZMod 3)[X] := Polynomial.map I3 Q120Q6z
noncomputable def Q120E6z : ℤ[X] := (-2) + 5 * X ^ 4 + 7 * X ^ 5 + 4 * X ^ 6 + 12 * X ^ 7 + 20 * X ^ 8 + 22 * X ^ 9 + 34 * X ^ 10 + 39 * X ^ 11 + 31 * X ^ 12 + 39 * X ^ 13 + 49 * X ^ 14 + 42 * X ^ 15 + 42 * X ^ 16 + 40 * X ^ 17 + 26 * X ^ 18 + 21 * X ^ 19 + 22 * X ^ 20 + 15 * X ^ 21 + 9 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q120_step_6 :
    Q120 ∣ Q120R6 ^ 3 - Q120R7 := by
  have hZ : Q120R6z ^ 3 = Q120z * Q120Q6z + Q120R7z + 3 * Q120E6z := by
    simp only [Q120R6z, Q120z, Q120Q6z, Q120R7z, Q120E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q6, ?_⟩
  change (Polynomial.map I3 Q120R6z) ^ 3 - Polynomial.map I3 Q120R7z =
    Q120 * Polynomial.map I3 Q120Q6z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q7z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 6 + X ^ 7 + X ^ 9 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q120Q7 : (ZMod 3)[X] := Polynomial.map I3 Q120Q7z
noncomputable def Q120E7z : ℤ[X] := 2 - X + 6 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 12 * X ^ 8 + 3 * X ^ 9 + 3 * X ^ 10 + 12 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + 2 * X ^ 14 + X ^ 15 + 4 * X ^ 16 - X ^ 17 - 2 * X ^ 18 - X ^ 19 - 2 * X ^ 20 - 2 * X ^ 21 - 2 * X ^ 22 - X ^ 23

theorem Q120_step_7 :
    Q120 ∣ Q120R7 ^ 3 - Q120R8 := by
  have hZ : Q120R7z ^ 3 = Q120z * Q120Q7z + Q120R8z + 3 * Q120E7z := by
    simp only [Q120R7z, Q120z, Q120Q7z, Q120R8z, Q120E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q7, ?_⟩
  change (Polynomial.map I3 Q120R7z) ^ 3 - Polynomial.map I3 Q120R8z =
    Q120 * Polynomial.map I3 Q120Q7z
  rw [hm]
  unfold Q120
  ring

noncomputable def Q120Q8z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q120Q8 : (ZMod 3)[X] := Polynomial.map I3 Q120Q8z
noncomputable def Q120E8z : ℤ[X] := -X - X ^ 3 - 2 * X ^ 4 - X ^ 6 + 4 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + 6 * X ^ 11 + 3 * X ^ 12 + 6 * X ^ 14 + 7 * X ^ 15 - 3 * X ^ 17 + X ^ 19 - 2 * X ^ 20 - 3 * X ^ 21 - X ^ 22

theorem Q120_step_8 :
    Q120 ∣ Q120R8 ^ 3 - Q120R9 := by
  have hZ : Q120R8z ^ 3 = Q120z * Q120Q8z + Q120R9z + 3 * Q120E8z := by
    simp only [Q120R8z, Q120z, Q120Q8z, Q120R9z, Q120E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q120Q8, ?_⟩
  change (Polynomial.map I3 Q120R8z) ^ 3 - Polynomial.map I3 Q120R9z =
    Q120 * Polynomial.map I3 Q120Q8z
  rw [hm]
  unfold Q120
  ring

theorem Q120_chain_0 : Q120 ∣ X ^ (3 ^ 0) - Q120R0 := by
  have hR0 : Q120R0 = X := by
    unfold Q120R0
    simp [Q120R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q120

theorem Q120_chain_1 : Q120 ∣ X ^ (3 ^ 1) - Q120R1 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 0)
    (R := Q120R0) (R' := Q120R1) Q120_chain_0 Q120_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_2 : Q120 ∣ X ^ (3 ^ 2) - Q120R2 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 1)
    (R := Q120R1) (R' := Q120R2) Q120_chain_1 Q120_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_3 : Q120 ∣ X ^ (3 ^ 3) - Q120R3 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 2)
    (R := Q120R2) (R' := Q120R3) Q120_chain_2 Q120_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_4 : Q120 ∣ X ^ (3 ^ 4) - Q120R4 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 3)
    (R := Q120R3) (R' := Q120R4) Q120_chain_3 Q120_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_5 : Q120 ∣ X ^ (3 ^ 5) - Q120R5 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 4)
    (R := Q120R4) (R' := Q120R5) Q120_chain_4 Q120_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_6 : Q120 ∣ X ^ (3 ^ 6) - Q120R6 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 5)
    (R := Q120R5) (R' := Q120R6) Q120_chain_5 Q120_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_7 : Q120 ∣ X ^ (3 ^ 7) - Q120R7 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 6)
    (R := Q120R6) (R' := Q120R7) Q120_chain_6 Q120_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_8 : Q120 ∣ X ^ (3 ^ 8) - Q120R8 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 7)
    (R := Q120R7) (R' := Q120R8) Q120_chain_7 Q120_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_chain_9 : Q120 ∣ X ^ (3 ^ 9) - Q120R9 := by
  have h := dvd_pow_three_step (f := Q120) (n := 3 ^ 8)
    (R := Q120R8) (R' := Q120R9) Q120_chain_8 Q120_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q120_dvd_X_pow_sub_X : Q120 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q120_chain_9
  have hR : Q120R9 = X := by
    unfold Q120R9
    simp [Q120R9z]
  rw [hR] at h
  exact h

noncomputable def Q120U1z : ℤ[X] := 2
noncomputable def Q120V1z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6
noncomputable def Q120C1z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9

theorem Q120_coprime_R1 : IsCoprime Q120 (Q120R1 - X) := by
  have hZ : Q120U1z * Q120z + Q120V1z * (Q120R1z - X) =
      1 + 3 * Q120C1z := by
    simp only [Q120U1z, Q120V1z, Q120z, Q120R1z, Q120C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q120U1z, Polynomial.map I3 Q120V1z, hm⟩

theorem Q120_coprime_1 : IsCoprime Q120 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q120_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q120R1 - X) + Q120 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q120_coprime_R1

noncomputable def Q120U3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q120V3z : ℤ[X] := 1 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q120C3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 6 * X ^ 5 + 7 * X ^ 6 + 7 * X ^ 7 + 10 * X ^ 8 + 7 * X ^ 9 + 8 * X ^ 10 + 7 * X ^ 11 + 4 * X ^ 12 + 4 * X ^ 13 + 2 * X ^ 14 + X ^ 15 + X ^ 16

theorem Q120_coprime_R3 : IsCoprime Q120 (Q120R3 - X) := by
  have hZ : Q120U3z * Q120z + Q120V3z * (Q120R3z - X) =
      1 + 3 * Q120C3z := by
    simp only [Q120U3z, Q120V3z, Q120z, Q120R3z, Q120C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q120U3z, Polynomial.map I3 Q120V3z, hm⟩

theorem Q120_coprime_3 : IsCoprime Q120 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q120_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q120R3 - X) + Q120 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q120_coprime_R3

theorem Q120_irreducible : Irreducible Q120 := by
  refine irreducible_of_rabin3 (f := Q120) Q120_deg (by norm_num : 0 < 9)
    Q120_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q120_coprime_1
  · norm_num at hm
  · simpa using Q120_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q120sz : ℤ[X] := 2 * X ^ 3 + X ^ 6 + X ^ 9
noncomputable def Q120Iz : ℤ[X] := 1 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8

theorem S2_0_add_Q120 :
    S2_0 + Q120 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q120z = Q120sz - S2_0z + 3 * Q120Iz := by
    unfold Q120z Q120sz S2_0z Q120Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (2 : ZMod 3) (0 : ZMod 3)]
  unfold Q120 S2_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q120sz, Polynomial.C_ofNat] <;> ring

theorem cover_120 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S2_0, Q120, S2_0_monic, S2_0_deg, S2_0_irreducible,
    Q120_monic, Q120_deg, Q120_irreducible, S2_0_add_Q120⟩

-- ---------- target (1,2,1): template T1 shift 2 ----------
noncomputable def Q121z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 9
noncomputable def Q121 : (ZMod 3)[X] := Polynomial.map I3 Q121z

theorem Q121z_monic : Q121z.Monic := by
  unfold Q121z
  rw [show (2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q121z_deg : Q121z.natDegree = 9 := by
  unfold Q121z
  compute_degree!

theorem Q121_monic : Q121.Monic := by
  unfold Q121
  exact Q121z_monic.map I3

theorem Q121_deg : Q121.natDegree = 9 := by
  unfold Q121
  rw [natDegree_map_I3 Q121z_monic, Q121z_deg]

noncomputable def Q121R0z : ℤ[X] := X
noncomputable def Q121R0 : (ZMod 3)[X] := Polynomial.map I3 Q121R0z
noncomputable def Q121R1z : ℤ[X] := X ^ 3
noncomputable def Q121R1 : (ZMod 3)[X] := Polynomial.map I3 Q121R1z
noncomputable def Q121R2z : ℤ[X] := 1 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q121R2 : (ZMod 3)[X] := Polynomial.map I3 Q121R2z
noncomputable def Q121R3z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q121R3 : (ZMod 3)[X] := Polynomial.map I3 Q121R3z
noncomputable def Q121R4z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 8
noncomputable def Q121R4 : (ZMod 3)[X] := Polynomial.map I3 Q121R4z
noncomputable def Q121R5z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def Q121R5 : (ZMod 3)[X] := Polynomial.map I3 Q121R5z
noncomputable def Q121R6z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q121R6 : (ZMod 3)[X] := Polynomial.map I3 Q121R6z
noncomputable def Q121R7z : ℤ[X] := 2 + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q121R7 : (ZMod 3)[X] := Polynomial.map I3 Q121R7z
noncomputable def Q121R8z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def Q121R8 : (ZMod 3)[X] := Polynomial.map I3 Q121R8z
noncomputable def Q121R9z : ℤ[X] := X
noncomputable def Q121R9 : (ZMod 3)[X] := Polynomial.map I3 Q121R9z

noncomputable def Q121Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q121Q0 : (ZMod 3)[X] := Polynomial.map I3 Q121Q0z
noncomputable def Q121E0z : ℤ[X] := (0 : ℤ[X])

theorem Q121_step_0 :
    Q121 ∣ Q121R0 ^ 3 - Q121R1 := by
  have hZ : Q121R0z ^ 3 = Q121z * Q121Q0z + Q121R1z + 3 * Q121E0z := by
    simp only [Q121R0z, Q121z, Q121Q0z, Q121R1z, Q121E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q0, ?_⟩
  change (Polynomial.map I3 Q121R0z) ^ 3 - Polynomial.map I3 Q121R1z =
    Q121 * Polynomial.map I3 Q121Q0z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q1z : ℤ[X] := 1
noncomputable def Q121Q1 : (ZMod 3)[X] := Polynomial.map I3 Q121Q1z
noncomputable def Q121E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 8

theorem Q121_step_1 :
    Q121 ∣ Q121R1 ^ 3 - Q121R2 := by
  have hZ : Q121R1z ^ 3 = Q121z * Q121Q1z + Q121R2z + 3 * Q121E1z := by
    simp only [Q121R1z, Q121z, Q121Q1z, Q121R2z, Q121E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q1, ?_⟩
  change (Polynomial.map I3 Q121R1z) ^ 3 - Polynomial.map I3 Q121R2z =
    Q121 * Polynomial.map I3 Q121Q1z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q2z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q121Q2 : (ZMod 3)[X] := Polynomial.map I3 Q121Q2z
noncomputable def Q121E2z : ℤ[X] := -2 * X - X ^ 2 + 2 * X ^ 3 + X ^ 4 - X ^ 5 + 4 * X ^ 6 + 5 * X ^ 7 + 10 * X ^ 8 + 12 * X ^ 9 + 13 * X ^ 10 + 20 * X ^ 11 + 25 * X ^ 12 + 24 * X ^ 13 + 22 * X ^ 14 + 17 * X ^ 15 + 15 * X ^ 16 + 10 * X ^ 17 + 5 * X ^ 18 + 3 * X ^ 19 - X ^ 23

theorem Q121_step_2 :
    Q121 ∣ Q121R2 ^ 3 - Q121R3 := by
  have hZ : Q121R2z ^ 3 = Q121z * Q121Q2z + Q121R3z + 3 * Q121E2z := by
    simp only [Q121R2z, Q121z, Q121Q2z, Q121R3z, Q121E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q2, ?_⟩
  change (Polynomial.map I3 Q121R2z) ^ 3 - Polynomial.map I3 Q121R3z =
    Q121 * Polynomial.map I3 Q121Q2z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q3z : ℤ[X] := X + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q121Q3 : (ZMod 3)[X] := Polynomial.map I3 Q121Q3z
noncomputable def Q121E3z : ℤ[X] := X + 4 * X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5 + 13 * X ^ 6 + 15 * X ^ 7 + 15 * X ^ 8 + 21 * X ^ 9 + 23 * X ^ 10 + 18 * X ^ 11 + 19 * X ^ 12 + 25 * X ^ 13 + 22 * X ^ 14 + 17 * X ^ 15 + 19 * X ^ 16 + 15 * X ^ 17 + 7 * X ^ 18 + 10 * X ^ 19 + 7 * X ^ 20 + 3 * X ^ 21 + 3 * X ^ 22 + X ^ 23

theorem Q121_step_3 :
    Q121 ∣ Q121R3 ^ 3 - Q121R4 := by
  have hZ : Q121R3z ^ 3 = Q121z * Q121Q3z + Q121R4z + 3 * Q121E3z := by
    simp only [Q121R3z, Q121z, Q121Q3z, Q121R4z, Q121E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q3, ?_⟩
  change (Polynomial.map I3 Q121R3z) ^ 3 - Polynomial.map I3 Q121R4z =
    Q121 * Polynomial.map I3 Q121Q3z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q4z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q121Q4 : (ZMod 3)[X] := Polynomial.map I3 Q121Q4z
noncomputable def Q121E4z : ℤ[X] := X + X ^ 2 + 3 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 10 * X ^ 6 + 11 * X ^ 7 + 9 * X ^ 8 + 10 * X ^ 9 + 8 * X ^ 10 + 10 * X ^ 11 + 12 * X ^ 12 + 8 * X ^ 13 + 7 * X ^ 14 + 5 * X ^ 15 + 2 * X ^ 16 + X ^ 17 + 4 * X ^ 19 + X ^ 20 - 3 * X ^ 21 - 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q121_step_4 :
    Q121 ∣ Q121R4 ^ 3 - Q121R5 := by
  have hZ : Q121R4z ^ 3 = Q121z * Q121Q4z + Q121R5z + 3 * Q121E4z := by
    simp only [Q121R4z, Q121z, Q121Q4z, Q121R5z, Q121E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q4, ?_⟩
  change (Polynomial.map I3 Q121R4z) ^ 3 - Polynomial.map I3 Q121R5z =
    Q121 * Polynomial.map I3 Q121Q4z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q5z : ℤ[X] := 2 + X + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q121Q5 : (ZMod 3)[X] := Polynomial.map I3 Q121Q5z
noncomputable def Q121E5z : ℤ[X] := (-1) - X + X ^ 2 - X ^ 4 + 2 * X ^ 5 + X ^ 6 + 3 * X ^ 7 + 4 * X ^ 8 + X ^ 9 + 6 * X ^ 10 + X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 - X ^ 14 + X ^ 15 - 2 * X ^ 16 - 2 * X ^ 18 - X ^ 20

theorem Q121_step_5 :
    Q121 ∣ Q121R5 ^ 3 - Q121R6 := by
  have hZ : Q121R5z ^ 3 = Q121z * Q121Q5z + Q121R6z + 3 * Q121E5z := by
    simp only [Q121R5z, Q121z, Q121Q5z, Q121R6z, Q121E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q5, ?_⟩
  change (Polynomial.map I3 Q121R5z) ^ 3 - Polynomial.map I3 Q121R6z =
    Q121 * Polynomial.map I3 Q121Q5z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q6z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9
noncomputable def Q121Q6 : (ZMod 3)[X] := Polynomial.map I3 Q121Q6z
noncomputable def Q121E6z : ℤ[X] := (-2) - X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5 - 2 * X ^ 6 + 3 * X ^ 7 + X ^ 8 + 8 * X ^ 9 + 14 * X ^ 10 + 15 * X ^ 11 + 21 * X ^ 12 + 19 * X ^ 13 + 20 * X ^ 14 + 16 * X ^ 15 + 10 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem Q121_step_6 :
    Q121 ∣ Q121R6 ^ 3 - Q121R7 := by
  have hZ : Q121R6z ^ 3 = Q121z * Q121Q6z + Q121R7z + 3 * Q121E6z := by
    simp only [Q121R6z, Q121z, Q121Q6z, Q121R7z, Q121E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q6, ?_⟩
  change (Polynomial.map I3 Q121R6z) ^ 3 - Polynomial.map I3 Q121R7z =
    Q121 * Polynomial.map I3 Q121Q6z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q7z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 9 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q121Q7 : (ZMod 3)[X] := Polynomial.map I3 Q121Q7z
noncomputable def Q121E7z : ℤ[X] := 1 - X + 2 * X ^ 2 + 2 * X ^ 3 + 7 * X ^ 4 + X ^ 5 + 14 * X ^ 6 + 10 * X ^ 7 + 23 * X ^ 8 + 12 * X ^ 9 + 32 * X ^ 10 + 21 * X ^ 11 + 36 * X ^ 12 + 22 * X ^ 13 + 40 * X ^ 14 + 24 * X ^ 15 + 35 * X ^ 16 + 17 * X ^ 17 + 25 * X ^ 18 + 12 * X ^ 19 + 14 * X ^ 20 + 5 * X ^ 21 + 8 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q121_step_7 :
    Q121 ∣ Q121R7 ^ 3 - Q121R8 := by
  have hZ : Q121R7z ^ 3 = Q121z * Q121Q7z + Q121R8z + 3 * Q121E7z := by
    simp only [Q121R7z, Q121z, Q121Q7z, Q121R8z, Q121E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q7, ?_⟩
  change (Polynomial.map I3 Q121R7z) ^ 3 - Polynomial.map I3 Q121R8z =
    Q121 * Polynomial.map I3 Q121Q7z
  rw [hm]
  unfold Q121
  ring

noncomputable def Q121Q8z : ℤ[X] := 2 + X + X ^ 3 + X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q121Q8 : (ZMod 3)[X] := Polynomial.map I3 Q121Q8z
noncomputable def Q121E8z : ℤ[X] := (-1) + 3 * X ^ 2 + 5 * X ^ 3 + 11 * X ^ 4 + 19 * X ^ 5 + 27 * X ^ 6 + 41 * X ^ 7 + 50 * X ^ 8 + 61 * X ^ 9 + 70 * X ^ 10 + 73 * X ^ 11 + 72 * X ^ 12 + 67 * X ^ 13 + 58 * X ^ 14 + 45 * X ^ 15 + 34 * X ^ 16 + 22 * X ^ 17 + 13 * X ^ 18 + 8 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21

theorem Q121_step_8 :
    Q121 ∣ Q121R8 ^ 3 - Q121R9 := by
  have hZ : Q121R8z ^ 3 = Q121z * Q121Q8z + Q121R9z + 3 * Q121E8z := by
    simp only [Q121R8z, Q121z, Q121Q8z, Q121R9z, Q121E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q121Q8, ?_⟩
  change (Polynomial.map I3 Q121R8z) ^ 3 - Polynomial.map I3 Q121R9z =
    Q121 * Polynomial.map I3 Q121Q8z
  rw [hm]
  unfold Q121
  ring

theorem Q121_chain_0 : Q121 ∣ X ^ (3 ^ 0) - Q121R0 := by
  have hR0 : Q121R0 = X := by
    unfold Q121R0
    simp [Q121R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q121

theorem Q121_chain_1 : Q121 ∣ X ^ (3 ^ 1) - Q121R1 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 0)
    (R := Q121R0) (R' := Q121R1) Q121_chain_0 Q121_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_2 : Q121 ∣ X ^ (3 ^ 2) - Q121R2 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 1)
    (R := Q121R1) (R' := Q121R2) Q121_chain_1 Q121_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_3 : Q121 ∣ X ^ (3 ^ 3) - Q121R3 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 2)
    (R := Q121R2) (R' := Q121R3) Q121_chain_2 Q121_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_4 : Q121 ∣ X ^ (3 ^ 4) - Q121R4 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 3)
    (R := Q121R3) (R' := Q121R4) Q121_chain_3 Q121_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_5 : Q121 ∣ X ^ (3 ^ 5) - Q121R5 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 4)
    (R := Q121R4) (R' := Q121R5) Q121_chain_4 Q121_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_6 : Q121 ∣ X ^ (3 ^ 6) - Q121R6 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 5)
    (R := Q121R5) (R' := Q121R6) Q121_chain_5 Q121_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_7 : Q121 ∣ X ^ (3 ^ 7) - Q121R7 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 6)
    (R := Q121R6) (R' := Q121R7) Q121_chain_6 Q121_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_8 : Q121 ∣ X ^ (3 ^ 8) - Q121R8 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 7)
    (R := Q121R7) (R' := Q121R8) Q121_chain_7 Q121_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_chain_9 : Q121 ∣ X ^ (3 ^ 9) - Q121R9 := by
  have h := dvd_pow_three_step (f := Q121) (n := 3 ^ 8)
    (R := Q121R8) (R' := Q121R9) Q121_chain_8 Q121_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q121_dvd_X_pow_sub_X : Q121 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q121_chain_9
  have hR : Q121R9 = X := by
    unfold Q121R9
    simp [Q121R9z]
  rw [hR] at h
  exact h

noncomputable def Q121U1z : ℤ[X] := 2 + 2 * X ^ 2
noncomputable def Q121V1z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q121C1z : ℤ[X] := 1 + X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q121_coprime_R1 : IsCoprime Q121 (Q121R1 - X) := by
  have hZ : Q121U1z * Q121z + Q121V1z * (Q121R1z - X) =
      1 + 3 * Q121C1z := by
    simp only [Q121U1z, Q121V1z, Q121z, Q121R1z, Q121C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q121U1z, Polynomial.map I3 Q121V1z, hm⟩

theorem Q121_coprime_1 : IsCoprime Q121 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q121_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q121R1 - X) + Q121 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q121_coprime_R1

noncomputable def Q121U3z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def Q121V3z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7
noncomputable def Q121C3z : ℤ[X] := 1 + X + 3 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 4 * X ^ 11 + 5 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + X ^ 15

theorem Q121_coprime_R3 : IsCoprime Q121 (Q121R3 - X) := by
  have hZ : Q121U3z * Q121z + Q121V3z * (Q121R3z - X) =
      1 + 3 * Q121C3z := by
    simp only [Q121U3z, Q121V3z, Q121z, Q121R3z, Q121C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q121U3z, Polynomial.map I3 Q121V3z, hm⟩

theorem Q121_coprime_3 : IsCoprime Q121 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q121_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q121R3 - X) + Q121 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q121_coprime_R3

theorem Q121_irreducible : Irreducible Q121 := by
  refine irreducible_of_rabin3 (f := Q121) Q121_deg (by norm_num : 0 < 9)
    Q121_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q121_coprime_1
  · norm_num at hm
  · simpa using Q121_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q121sz : ℤ[X] := 1 + 2 * X ^ 3 + X ^ 6 + X ^ 9
noncomputable def Q121Iz : ℤ[X] := 1 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8

theorem S1_2_add_Q121 :
    S1_2 + Q121 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q121z = Q121sz - S1_2z + 3 * Q121Iz := by
    unfold Q121z Q121sz S1_2z Q121Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (2 : ZMod 3) (1 : ZMod 3)]
  unfold Q121 S1_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q121sz, Polynomial.C_ofNat] <;> ring

theorem cover_121 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S1_2, Q121, S1_2_monic, S1_2_deg, S1_2_irreducible,
    Q121_monic, Q121_deg, Q121_irreducible, S1_2_add_Q121⟩

-- ---------- target (1,2,2): template T1 shift 0 ----------
noncomputable def Q122z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q122 : (ZMod 3)[X] := Polynomial.map I3 Q122z

theorem Q122z_monic : Q122z.Monic := by
  unfold Q122z
  rw [show (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q122z_deg : Q122z.natDegree = 9 := by
  unfold Q122z
  compute_degree!

theorem Q122_monic : Q122.Monic := by
  unfold Q122
  exact Q122z_monic.map I3

theorem Q122_deg : Q122.natDegree = 9 := by
  unfold Q122
  rw [natDegree_map_I3 Q122z_monic, Q122z_deg]

noncomputable def Q122R0z : ℤ[X] := X
noncomputable def Q122R0 : (ZMod 3)[X] := Polynomial.map I3 Q122R0z
noncomputable def Q122R1z : ℤ[X] := X ^ 3
noncomputable def Q122R1 : (ZMod 3)[X] := Polynomial.map I3 Q122R1z
noncomputable def Q122R2z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q122R2 : (ZMod 3)[X] := Polynomial.map I3 Q122R2z
noncomputable def Q122R3z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q122R3 : (ZMod 3)[X] := Polynomial.map I3 Q122R3z
noncomputable def Q122R4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q122R4 : (ZMod 3)[X] := Polynomial.map I3 Q122R4z
noncomputable def Q122R5z : ℤ[X] := 1 + X ^ 3 + X ^ 7
noncomputable def Q122R5 : (ZMod 3)[X] := Polynomial.map I3 Q122R5z
noncomputable def Q122R6z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 5 + X ^ 8
noncomputable def Q122R6 : (ZMod 3)[X] := Polynomial.map I3 Q122R6z
noncomputable def Q122R7z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q122R7 : (ZMod 3)[X] := Polynomial.map I3 Q122R7z
noncomputable def Q122R8z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def Q122R8 : (ZMod 3)[X] := Polynomial.map I3 Q122R8z
noncomputable def Q122R9z : ℤ[X] := X
noncomputable def Q122R9 : (ZMod 3)[X] := Polynomial.map I3 Q122R9z

noncomputable def Q122Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q122Q0 : (ZMod 3)[X] := Polynomial.map I3 Q122Q0z
noncomputable def Q122E0z : ℤ[X] := (0 : ℤ[X])

theorem Q122_step_0 :
    Q122 ∣ Q122R0 ^ 3 - Q122R1 := by
  have hZ : Q122R0z ^ 3 = Q122z * Q122Q0z + Q122R1z + 3 * Q122E0z := by
    simp only [Q122R0z, Q122z, Q122Q0z, Q122R1z, Q122E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q0, ?_⟩
  change (Polynomial.map I3 Q122R0z) ^ 3 - Polynomial.map I3 Q122R1z =
    Q122 * Polynomial.map I3 Q122Q0z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q1z : ℤ[X] := 1
noncomputable def Q122Q1 : (ZMod 3)[X] := Polynomial.map I3 Q122Q1z
noncomputable def Q122E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q122_step_1 :
    Q122 ∣ Q122R1 ^ 3 - Q122R2 := by
  have hZ : Q122R1z ^ 3 = Q122z * Q122Q1z + Q122R2z + 3 * Q122E1z := by
    simp only [Q122R1z, Q122z, Q122Q1z, Q122R2z, Q122E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q1, ?_⟩
  change (Polynomial.map I3 Q122R1z) ^ 3 - Polynomial.map I3 Q122R2z =
    Q122 * Polynomial.map I3 Q122Q1z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q122Q2 : (ZMod 3)[X] := Polynomial.map I3 Q122Q2z
noncomputable def Q122E2z : ℤ[X] := 2 + 7 * X ^ 2 + 7 * X ^ 3 + 14 * X ^ 4 + 14 * X ^ 5 + 32 * X ^ 6 + 25 * X ^ 7 + 41 * X ^ 8 + 39 * X ^ 9 + 52 * X ^ 10 + 39 * X ^ 11 + 51 * X ^ 12 + 40 * X ^ 13 + 43 * X ^ 14 + 28 * X ^ 15 + 28 * X ^ 16 + 18 * X ^ 17 + 16 * X ^ 18 + 8 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21 + X ^ 22

theorem Q122_step_2 :
    Q122 ∣ Q122R2 ^ 3 - Q122R3 := by
  have hZ : Q122R2z ^ 3 = Q122z * Q122Q2z + Q122R3z + 3 * Q122E2z := by
    simp only [Q122R2z, Q122z, Q122Q2z, Q122R3z, Q122E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q2, ?_⟩
  change (Polynomial.map I3 Q122R2z) ^ 3 - Polynomial.map I3 Q122R3z =
    Q122 * Polynomial.map I3 Q122Q2z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q3z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q122Q3 : (ZMod 3)[X] := Polynomial.map I3 Q122Q3z
noncomputable def Q122E3z : ℤ[X] := -X - X ^ 2 + X ^ 6 + X ^ 7 + 3 * X ^ 8 + 4 * X ^ 9 + 7 * X ^ 10 + 12 * X ^ 11 + 14 * X ^ 12 + 15 * X ^ 13 + 18 * X ^ 14 + 19 * X ^ 15 + 22 * X ^ 16 + 21 * X ^ 17 + 19 * X ^ 18 + 15 * X ^ 19 + 9 * X ^ 20 + 4 * X ^ 21 + X ^ 22

theorem Q122_step_3 :
    Q122 ∣ Q122R3 ^ 3 - Q122R4 := by
  have hZ : Q122R3z ^ 3 = Q122z * Q122Q3z + Q122R4z + 3 * Q122E3z := by
    simp only [Q122R3z, Q122z, Q122Q3z, Q122R4z, Q122E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q3, ?_⟩
  change (Polynomial.map I3 Q122R3z) ^ 3 - Polynomial.map I3 Q122R4z =
    Q122 * Polynomial.map I3 Q122Q3z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q4z : ℤ[X] := 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q122Q4 : (ZMod 3)[X] := Polynomial.map I3 Q122Q4z
noncomputable def Q122E4z : ℤ[X] := X + 3 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 6 * X ^ 5 + 8 * X ^ 6 + 14 * X ^ 7 + 20 * X ^ 8 + 21 * X ^ 9 + 19 * X ^ 10 + 18 * X ^ 11 + 26 * X ^ 12 + 28 * X ^ 13 + 25 * X ^ 14 + 21 * X ^ 15 + 17 * X ^ 16 + 13 * X ^ 17 + 14 * X ^ 18 + 12 * X ^ 19 + 8 * X ^ 20 + 4 * X ^ 21 + X ^ 22

theorem Q122_step_4 :
    Q122 ∣ Q122R4 ^ 3 - Q122R5 := by
  have hZ : Q122R4z ^ 3 = Q122z * Q122Q4z + Q122R5z + 3 * Q122E4z := by
    simp only [Q122R4z, Q122z, Q122Q4z, Q122R5z, Q122E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q4, ?_⟩
  change (Polynomial.map I3 Q122R4z) ^ 3 - Polynomial.map I3 Q122R5z =
    Q122 * Polynomial.map I3 Q122Q4z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q5z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q122Q5 : (ZMod 3)[X] := Polynomial.map I3 Q122Q5z
noncomputable def Q122E5z : ℤ[X] := -X - X ^ 2 - 2 * X ^ 4 - 3 * X ^ 5 - X ^ 6 - 2 * X ^ 7 - 4 * X ^ 8 - 5 * X ^ 9 - 3 * X ^ 10 - 5 * X ^ 11 - 5 * X ^ 12 - 4 * X ^ 13 - 3 * X ^ 14 - 3 * X ^ 15 - 3 * X ^ 16 - 2 * X ^ 17 - 3 * X ^ 18 - 2 * X ^ 19 - X ^ 20

theorem Q122_step_5 :
    Q122 ∣ Q122R5 ^ 3 - Q122R6 := by
  have hZ : Q122R5z ^ 3 = Q122z * Q122Q5z + Q122R6z + 3 * Q122E5z := by
    simp only [Q122R5z, Q122z, Q122Q5z, Q122R6z, Q122E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q5, ?_⟩
  change (Polynomial.map I3 Q122R5z) ^ 3 - Polynomial.map I3 Q122R6z =
    Q122 * Polynomial.map I3 Q122Q5z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q6z : ℤ[X] := 2 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q122Q6 : (ZMod 3)[X] := Polynomial.map I3 Q122Q6z
noncomputable def Q122E6z : ℤ[X] := (-1) + X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 5 * X ^ 10 + 4 * X ^ 11 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 15 - 4 * X ^ 16 - 3 * X ^ 17 + 2 * X ^ 18 - 3 * X ^ 19 - 3 * X ^ 20 - X ^ 21 - 2 * X ^ 22 - X ^ 23

theorem Q122_step_6 :
    Q122 ∣ Q122R6 ^ 3 - Q122R7 := by
  have hZ : Q122R6z ^ 3 = Q122z * Q122Q6z + Q122R7z + 3 * Q122E6z := by
    simp only [Q122R6z, Q122z, Q122Q6z, Q122R7z, Q122E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q6, ?_⟩
  change (Polynomial.map I3 Q122R6z) ^ 3 - Polynomial.map I3 Q122R7z =
    Q122 * Polynomial.map I3 Q122Q6z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q7z : ℤ[X] := X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q122Q7 : (ZMod 3)[X] := Polynomial.map I3 Q122Q7z
noncomputable def Q122E7z : ℤ[X] := 2 + 4 * X ^ 2 + 7 * X ^ 3 + 5 * X ^ 4 + 15 * X ^ 5 + 19 * X ^ 6 + 25 * X ^ 7 + 38 * X ^ 8 + 39 * X ^ 9 + 53 * X ^ 10 + 61 * X ^ 11 + 63 * X ^ 12 + 74 * X ^ 13 + 75 * X ^ 14 + 74 * X ^ 15 + 71 * X ^ 16 + 59 * X ^ 17 + 54 * X ^ 18 + 45 * X ^ 19 + 34 * X ^ 20 + 24 * X ^ 21 + 13 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q122_step_7 :
    Q122 ∣ Q122R7 ^ 3 - Q122R8 := by
  have hZ : Q122R7z ^ 3 = Q122z * Q122Q7z + Q122R8z + 3 * Q122E7z := by
    simp only [Q122R7z, Q122z, Q122Q7z, Q122R8z, Q122E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q7, ?_⟩
  change (Polynomial.map I3 Q122R7z) ^ 3 - Polynomial.map I3 Q122R8z =
    Q122 * Polynomial.map I3 Q122Q7z
  rw [hm]
  unfold Q122
  ring

noncomputable def Q122Q8z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8 + X ^ 9
noncomputable def Q122Q8 : (ZMod 3)[X] := Polynomial.map I3 Q122Q8z
noncomputable def Q122E8z : ℤ[X] := 2 - X - X ^ 2 + 6 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 + 10 * X ^ 6 + 12 * X ^ 7 + 12 * X ^ 8 + 14 * X ^ 9 + 14 * X ^ 10 + 12 * X ^ 11 + 14 * X ^ 12 + 12 * X ^ 13 + 8 * X ^ 14 + 4 * X ^ 15 + X ^ 16

theorem Q122_step_8 :
    Q122 ∣ Q122R8 ^ 3 - Q122R9 := by
  have hZ : Q122R8z ^ 3 = Q122z * Q122Q8z + Q122R9z + 3 * Q122E8z := by
    simp only [Q122R8z, Q122z, Q122Q8z, Q122R9z, Q122E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q122Q8, ?_⟩
  change (Polynomial.map I3 Q122R8z) ^ 3 - Polynomial.map I3 Q122R9z =
    Q122 * Polynomial.map I3 Q122Q8z
  rw [hm]
  unfold Q122
  ring

theorem Q122_chain_0 : Q122 ∣ X ^ (3 ^ 0) - Q122R0 := by
  have hR0 : Q122R0 = X := by
    unfold Q122R0
    simp [Q122R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q122

theorem Q122_chain_1 : Q122 ∣ X ^ (3 ^ 1) - Q122R1 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 0)
    (R := Q122R0) (R' := Q122R1) Q122_chain_0 Q122_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_2 : Q122 ∣ X ^ (3 ^ 2) - Q122R2 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 1)
    (R := Q122R1) (R' := Q122R2) Q122_chain_1 Q122_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_3 : Q122 ∣ X ^ (3 ^ 3) - Q122R3 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 2)
    (R := Q122R2) (R' := Q122R3) Q122_chain_2 Q122_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_4 : Q122 ∣ X ^ (3 ^ 4) - Q122R4 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 3)
    (R := Q122R3) (R' := Q122R4) Q122_chain_3 Q122_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_5 : Q122 ∣ X ^ (3 ^ 5) - Q122R5 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 4)
    (R := Q122R4) (R' := Q122R5) Q122_chain_4 Q122_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_6 : Q122 ∣ X ^ (3 ^ 6) - Q122R6 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 5)
    (R := Q122R5) (R' := Q122R6) Q122_chain_5 Q122_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_7 : Q122 ∣ X ^ (3 ^ 7) - Q122R7 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 6)
    (R := Q122R6) (R' := Q122R7) Q122_chain_6 Q122_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_8 : Q122 ∣ X ^ (3 ^ 8) - Q122R8 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 7)
    (R := Q122R7) (R' := Q122R8) Q122_chain_7 Q122_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_chain_9 : Q122 ∣ X ^ (3 ^ 9) - Q122R9 := by
  have h := dvd_pow_three_step (f := Q122) (n := 3 ^ 8)
    (R := Q122R8) (R' := Q122R9) Q122_chain_8 Q122_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q122_dvd_X_pow_sub_X : Q122 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q122_chain_9
  have hR : Q122R9 = X := by
    unfold Q122R9
    simp [Q122R9z]
  rw [hR] at h
  exact h

noncomputable def Q122U1z : ℤ[X] := 1 + X + 2 * X ^ 2
noncomputable def Q122V1z : ℤ[X] := 1 + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 8
noncomputable def Q122C1z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q122_coprime_R1 : IsCoprime Q122 (Q122R1 - X) := by
  have hZ : Q122U1z * Q122z + Q122V1z * (Q122R1z - X) =
      1 + 3 * Q122C1z := by
    simp only [Q122U1z, Q122V1z, Q122z, Q122R1z, Q122C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q122U1z, Polynomial.map I3 Q122V1z, hm⟩

theorem Q122_coprime_1 : IsCoprime Q122 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q122_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q122R1 - X) + Q122 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q122_coprime_R1

noncomputable def Q122U3z : ℤ[X] := 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q122V3z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q122C3z : ℤ[X] := X ^ 2 + 2 * X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 6 * X ^ 8 + 7 * X ^ 9 + 7 * X ^ 10 + 6 * X ^ 11 + 6 * X ^ 12 + 5 * X ^ 13 + 3 * X ^ 14 + X ^ 15

theorem Q122_coprime_R3 : IsCoprime Q122 (Q122R3 - X) := by
  have hZ : Q122U3z * Q122z + Q122V3z * (Q122R3z - X) =
      1 + 3 * Q122C3z := by
    simp only [Q122U3z, Q122V3z, Q122z, Q122R3z, Q122C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q122U3z, Polynomial.map I3 Q122V3z, hm⟩

theorem Q122_coprime_3 : IsCoprime Q122 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q122_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q122R3 - X) + Q122 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q122_coprime_R3

theorem Q122_irreducible : Irreducible Q122 := by
  refine irreducible_of_rabin3 (f := Q122) Q122_deg (by norm_num : 0 < 9)
    Q122_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q122_coprime_1
  · norm_num at hm
  · simpa using Q122_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q122sz : ℤ[X] := 2 + 2 * X ^ 3 + X ^ 6 + X ^ 9
noncomputable def Q122Iz : ℤ[X] := X ^ 2 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q122 :
    S1_0 + Q122 = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q122z = Q122sz - S1_0z + 3 * Q122Iz := by
    unfold Q122z Q122sz S1_0z Q122Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (1 : ZMod 3) (2 : ZMod 3) (2 : ZMod 3)]
  unfold Q122 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q122sz, Polynomial.C_ofNat] <;> ring

theorem cover_122 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (1 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q122, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q122_monic, Q122_deg, Q122_irreducible, S1_0_add_Q122⟩

end FormalDerivativeParity
