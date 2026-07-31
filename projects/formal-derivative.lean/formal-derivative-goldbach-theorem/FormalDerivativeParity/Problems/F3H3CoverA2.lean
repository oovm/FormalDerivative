import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import FormalDerivativeParity.Problems.F3H3CoverTemplates

/-!
# $(8,9)$ 窗口覆盖：$a=2$ 的 9 个目标
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- ---------- target (2,0,0): template T1 shift 1 ----------
noncomputable def Q200z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q200 : (ZMod 3)[X] := Polynomial.map I3 Q200z

theorem Q200z_monic : Q200z.Monic := by
  unfold Q200z
  rw [show (2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q200z_deg : Q200z.natDegree = 9 := by
  unfold Q200z
  compute_degree!

theorem Q200_monic : Q200.Monic := by
  unfold Q200
  exact Q200z_monic.map I3

theorem Q200_deg : Q200.natDegree = 9 := by
  unfold Q200
  rw [natDegree_map_I3 Q200z_monic, Q200z_deg]

noncomputable def Q200R0z : ℤ[X] := X
noncomputable def Q200R0 : (ZMod 3)[X] := Polynomial.map I3 Q200R0z
noncomputable def Q200R1z : ℤ[X] := X ^ 3
noncomputable def Q200R1 : (ZMod 3)[X] := Polynomial.map I3 Q200R1z
noncomputable def Q200R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q200R2 : (ZMod 3)[X] := Polynomial.map I3 Q200R2z
noncomputable def Q200R3z : ℤ[X] := X + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def Q200R3 : (ZMod 3)[X] := Polynomial.map I3 Q200R3z
noncomputable def Q200R4z : ℤ[X] := X + 2 * X ^ 4 + 2 * X ^ 5
noncomputable def Q200R4 : (ZMod 3)[X] := Polynomial.map I3 Q200R4z
noncomputable def Q200R5z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q200R5 : (ZMod 3)[X] := Polynomial.map I3 Q200R5z
noncomputable def Q200R6z : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q200R6 : (ZMod 3)[X] := Polynomial.map I3 Q200R6z
noncomputable def Q200R7z : ℤ[X] := X ^ 3 + X ^ 6 + X ^ 8
noncomputable def Q200R7 : (ZMod 3)[X] := Polynomial.map I3 Q200R7z
noncomputable def Q200R8z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7
noncomputable def Q200R8 : (ZMod 3)[X] := Polynomial.map I3 Q200R8z
noncomputable def Q200R9z : ℤ[X] := X
noncomputable def Q200R9 : (ZMod 3)[X] := Polynomial.map I3 Q200R9z

noncomputable def Q200Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q200Q0 : (ZMod 3)[X] := Polynomial.map I3 Q200Q0z
noncomputable def Q200E0z : ℤ[X] := (0 : ℤ[X])

theorem Q200_step_0 :
    Q200 ∣ Q200R0 ^ 3 - Q200R1 := by
  have hZ : Q200R0z ^ 3 = Q200z * Q200Q0z + Q200R1z + 3 * Q200E0z := by
    simp only [Q200R0z, Q200z, Q200Q0z, Q200R1z, Q200E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q0, ?_⟩
  change (Polynomial.map I3 Q200R0z) ^ 3 - Polynomial.map I3 Q200R1z =
    Q200 * Polynomial.map I3 Q200Q0z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q1z : ℤ[X] := 1
noncomputable def Q200Q1 : (ZMod 3)[X] := Polynomial.map I3 Q200Q1z
noncomputable def Q200E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q200_step_1 :
    Q200 ∣ Q200R1 ^ 3 - Q200R2 := by
  have hZ : Q200R1z ^ 3 = Q200z * Q200Q1z + Q200R2z + 3 * Q200E1z := by
    simp only [Q200R1z, Q200z, Q200Q1z, Q200R2z, Q200E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q1, ?_⟩
  change (Polynomial.map I3 Q200R1z) ^ 3 - Polynomial.map I3 Q200R2z =
    Q200 * Polynomial.map I3 Q200Q1z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q2z : ℤ[X] := 2 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q200Q2 : (ZMod 3)[X] := Polynomial.map I3 Q200Q2z
noncomputable def Q200E2z : ℤ[X] := (-1) + X + 4 * X ^ 2 + 4 * X ^ 3 + 7 * X ^ 4 + 10 * X ^ 5 + 10 * X ^ 6 + 20 * X ^ 7 + 23 * X ^ 8 + 28 * X ^ 9 + 28 * X ^ 10 + 34 * X ^ 11 + 31 * X ^ 12 + 31 * X ^ 13 + 32 * X ^ 14 + 30 * X ^ 15 + 24 * X ^ 16 + 20 * X ^ 17 + 16 * X ^ 18 + 11 * X ^ 19 + 7 * X ^ 20 + 6 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q200_step_2 :
    Q200 ∣ Q200R2 ^ 3 - Q200R3 := by
  have hZ : Q200R2z ^ 3 = Q200z * Q200Q2z + Q200R3z + 3 * Q200E2z := by
    simp only [Q200R2z, Q200z, Q200Q2z, Q200R3z, Q200E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q2, ?_⟩
  change (Polynomial.map I3 Q200R2z) ^ 3 - Polynomial.map I3 Q200R3z =
    Q200 * Polynomial.map I3 Q200Q2z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q3z : ℤ[X] := X + X ^ 2 + 2 * X ^ 5 + X ^ 7 + X ^ 9 + X ^ 11 + X ^ 12
noncomputable def Q200Q3 : (ZMod 3)[X] := Polynomial.map I3 Q200Q3z
noncomputable def Q200E3z : ℤ[X] := -X - X ^ 2 - X ^ 4 - 3 * X ^ 5 - X ^ 7 - X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 6 * X ^ 12 + 4 * X ^ 13 + 6 * X ^ 14 + 7 * X ^ 15 + 5 * X ^ 16 + 4 * X ^ 17 + 3 * X ^ 18 + X ^ 19

theorem Q200_step_3 :
    Q200 ∣ Q200R3 ^ 3 - Q200R4 := by
  have hZ : Q200R3z ^ 3 = Q200z * Q200Q3z + Q200R4z + 3 * Q200E3z := by
    simp only [Q200R3z, Q200z, Q200Q3z, Q200R4z, Q200E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q3, ?_⟩
  change (Polynomial.map I3 Q200R3z) ^ 3 - Polynomial.map I3 Q200R4z =
    Q200 * Polynomial.map I3 Q200Q3z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q200Q4 : (ZMod 3)[X] := Polynomial.map I3 Q200Q4z
noncomputable def Q200E4z : ℤ[X] := (-1) - 2 * X - X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 4 * X ^ 5 - 3 * X ^ 6 - 2 * X ^ 7 - 4 * X ^ 8 - X ^ 9 + 4 * X ^ 10 + 6 * X ^ 13 + 6 * X ^ 14 + 2 * X ^ 15

theorem Q200_step_4 :
    Q200 ∣ Q200R4 ^ 3 - Q200R5 := by
  have hZ : Q200R4z ^ 3 = Q200z * Q200Q4z + Q200R5z + 3 * Q200E4z := by
    simp only [Q200R4z, Q200z, Q200Q4z, Q200R5z, Q200E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q4, ?_⟩
  change (Polynomial.map I3 Q200R4z) ^ 3 - Polynomial.map I3 Q200R5z =
    Q200 * Polynomial.map I3 Q200Q4z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q5z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q200Q5 : (ZMod 3)[X] := Polynomial.map I3 Q200Q5z
noncomputable def Q200E5z : ℤ[X] := 2 * X ^ 3 + 3 * X ^ 4 + 5 * X ^ 5 + 8 * X ^ 6 + 9 * X ^ 7 + 16 * X ^ 8 + 18 * X ^ 9 + 20 * X ^ 10 + 28 * X ^ 11 + 23 * X ^ 12 + 32 * X ^ 13 + 28 * X ^ 14 + 23 * X ^ 15 + 31 * X ^ 16 + 19 * X ^ 17 + 19 * X ^ 18 + 14 * X ^ 19 + 7 * X ^ 20 + 10 * X ^ 21 + 4 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q200_step_5 :
    Q200 ∣ Q200R5 ^ 3 - Q200R6 := by
  have hZ : Q200R5z ^ 3 = Q200z * Q200Q5z + Q200R6z + 3 * Q200E5z := by
    simp only [Q200R5z, Q200z, Q200Q5z, Q200R6z, Q200E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q5, ?_⟩
  change (Polynomial.map I3 Q200R5z) ^ 3 - Polynomial.map I3 Q200R6z =
    Q200 * Polynomial.map I3 Q200Q5z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q6z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q200Q6 : (ZMod 3)[X] := Polynomial.map I3 Q200Q6z
noncomputable def Q200E6z : ℤ[X] := (-1) - X + X ^ 3 + 3 * X ^ 4 + 5 * X ^ 5 + 10 * X ^ 6 + 15 * X ^ 7 + 21 * X ^ 8 + 29 * X ^ 9 + 36 * X ^ 10 + 41 * X ^ 11 + 48 * X ^ 12 + 49 * X ^ 13 + 50 * X ^ 14 + 42 * X ^ 15 + 41 * X ^ 16 + 34 * X ^ 17 + 27 * X ^ 18 + 16 * X ^ 19 + 13 * X ^ 20 + 6 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q200_step_6 :
    Q200 ∣ Q200R6 ^ 3 - Q200R7 := by
  have hZ : Q200R6z ^ 3 = Q200z * Q200Q6z + Q200R7z + 3 * Q200E6z := by
    simp only [Q200R6z, Q200z, Q200Q6z, Q200R7z, Q200E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q6, ?_⟩
  change (Polynomial.map I3 Q200R6z) ^ 3 - Polynomial.map I3 Q200R7z =
    Q200 * Polynomial.map I3 Q200Q6z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q7z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 10 + 2 * X ^ 11 + X ^ 14 + X ^ 15
noncomputable def Q200Q7 : (ZMod 3)[X] := Polynomial.map I3 Q200Q7z
noncomputable def Q200E7z : ℤ[X] := (-1) - X - X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4 - 2 * X ^ 5 - 3 * X ^ 6 - 5 * X ^ 7 - 4 * X ^ 8 - 3 * X ^ 9 - 5 * X ^ 10 - 6 * X ^ 11 - 4 * X ^ 12 - 3 * X ^ 13 - 3 * X ^ 14 - 4 * X ^ 15 - 3 * X ^ 16 - 2 * X ^ 18 - 2 * X ^ 19 - X ^ 20 - X ^ 21 - X ^ 23

theorem Q200_step_7 :
    Q200 ∣ Q200R7 ^ 3 - Q200R8 := by
  have hZ : Q200R7z ^ 3 = Q200z * Q200Q7z + Q200R8z + 3 * Q200E7z := by
    simp only [Q200R7z, Q200z, Q200Q7z, Q200R8z, Q200E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q7, ?_⟩
  change (Polynomial.map I3 Q200R7z) ^ 3 - Polynomial.map I3 Q200R8z =
    Q200 * Polynomial.map I3 Q200Q7z
  rw [hm]
  unfold Q200
  ring

noncomputable def Q200Q8z : ℤ[X] := 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q200Q8 : (ZMod 3)[X] := Polynomial.map I3 Q200Q8z
noncomputable def Q200E8z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 20 * X ^ 5 + 25 * X ^ 6 + 31 * X ^ 7 + 38 * X ^ 8 + 40 * X ^ 9 + 37 * X ^ 10 + 38 * X ^ 11 + 33 * X ^ 12 + 25 * X ^ 13 + 22 * X ^ 14 + 20 * X ^ 15 + 8 * X ^ 16 + 7 * X ^ 17 + 6 * X ^ 18 + 2 * X ^ 19 - 2 * X ^ 20 + 2 * X ^ 21

theorem Q200_step_8 :
    Q200 ∣ Q200R8 ^ 3 - Q200R9 := by
  have hZ : Q200R8z ^ 3 = Q200z * Q200Q8z + Q200R9z + 3 * Q200E8z := by
    simp only [Q200R8z, Q200z, Q200Q8z, Q200R9z, Q200E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q200Q8, ?_⟩
  change (Polynomial.map I3 Q200R8z) ^ 3 - Polynomial.map I3 Q200R9z =
    Q200 * Polynomial.map I3 Q200Q8z
  rw [hm]
  unfold Q200
  ring

theorem Q200_chain_0 : Q200 ∣ X ^ (3 ^ 0) - Q200R0 := by
  have hR0 : Q200R0 = X := by
    unfold Q200R0
    simp [Q200R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q200

theorem Q200_chain_1 : Q200 ∣ X ^ (3 ^ 1) - Q200R1 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 0)
    (R := Q200R0) (R' := Q200R1) Q200_chain_0 Q200_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_2 : Q200 ∣ X ^ (3 ^ 2) - Q200R2 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 1)
    (R := Q200R1) (R' := Q200R2) Q200_chain_1 Q200_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_3 : Q200 ∣ X ^ (3 ^ 3) - Q200R3 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 2)
    (R := Q200R2) (R' := Q200R3) Q200_chain_2 Q200_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_4 : Q200 ∣ X ^ (3 ^ 4) - Q200R4 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 3)
    (R := Q200R3) (R' := Q200R4) Q200_chain_3 Q200_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_5 : Q200 ∣ X ^ (3 ^ 5) - Q200R5 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 4)
    (R := Q200R4) (R' := Q200R5) Q200_chain_4 Q200_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_6 : Q200 ∣ X ^ (3 ^ 6) - Q200R6 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 5)
    (R := Q200R5) (R' := Q200R6) Q200_chain_5 Q200_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_7 : Q200 ∣ X ^ (3 ^ 7) - Q200R7 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 6)
    (R := Q200R6) (R' := Q200R7) Q200_chain_6 Q200_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_8 : Q200 ∣ X ^ (3 ^ 8) - Q200R8 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 7)
    (R := Q200R7) (R' := Q200R8) Q200_chain_7 Q200_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_chain_9 : Q200 ∣ X ^ (3 ^ 9) - Q200R9 := by
  have h := dvd_pow_three_step (f := Q200) (n := 3 ^ 8)
    (R := Q200R8) (R' := Q200R9) Q200_chain_8 Q200_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q200_dvd_X_pow_sub_X : Q200 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q200_chain_9
  have hR : Q200R9 = X := by
    unfold Q200R9
    simp [Q200R9z]
  rw [hR] at h
  exact h

noncomputable def Q200U1z : ℤ[X] := 2
noncomputable def Q200V1z : ℤ[X] := 2 + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def Q200C1z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9

theorem Q200_coprime_R1 : IsCoprime Q200 (Q200R1 - X) := by
  have hZ : Q200U1z * Q200z + Q200V1z * (Q200R1z - X) =
      1 + 3 * Q200C1z := by
    simp only [Q200U1z, Q200V1z, Q200z, Q200R1z, Q200C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q200U1z, Polynomial.map I3 Q200V1z, hm⟩

theorem Q200_coprime_1 : IsCoprime Q200 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q200_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q200R1 - X) + Q200 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q200_coprime_R1

noncomputable def Q200U3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4
noncomputable def Q200V3z : ℤ[X] := 2 * X + X ^ 4 + X ^ 5 + 2 * X ^ 6
noncomputable def Q200C3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 6 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem Q200_coprime_R3 : IsCoprime Q200 (Q200R3 - X) := by
  have hZ : Q200U3z * Q200z + Q200V3z * (Q200R3z - X) =
      1 + 3 * Q200C3z := by
    simp only [Q200U3z, Q200V3z, Q200z, Q200R3z, Q200C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q200U3z, Polynomial.map I3 Q200V3z, hm⟩

theorem Q200_coprime_3 : IsCoprime Q200 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q200_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q200R3 - X) + Q200 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q200_coprime_R3

theorem Q200_irreducible : Irreducible Q200 := by
  refine irreducible_of_rabin3 (f := Q200) Q200_deg (by norm_num : 0 < 9)
    Q200_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q200_coprime_1
  · norm_num at hm
  · simpa using Q200_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q200sz : ℤ[X] := 2 * X ^ 6 + X ^ 9
noncomputable def Q200Iz : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S1_1_add_Q200 :
    S1_1 + Q200 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q200z = Q200sz - S1_1z + 3 * Q200Iz := by
    unfold Q200z Q200sz S1_1z Q200Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (0 : ZMod 3) (0 : ZMod 3)]
  unfold Q200 S1_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q200sz, Polynomial.C_ofNat] <;> ring

theorem cover_200 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_1, Q200, S1_1_monic, S1_1_deg, S1_1_irreducible,
    Q200_monic, Q200_deg, Q200_irreducible, S1_1_add_Q200⟩

-- ---------- target (2,0,1): template T2 shift 2 ----------
noncomputable def Q201z : ℤ[X] := 2 + X + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 9
noncomputable def Q201 : (ZMod 3)[X] := Polynomial.map I3 Q201z

theorem Q201z_monic : Q201z.Monic := by
  unfold Q201z
  rw [show (2 + X + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q201z_deg : Q201z.natDegree = 9 := by
  unfold Q201z
  compute_degree!

theorem Q201_monic : Q201.Monic := by
  unfold Q201
  exact Q201z_monic.map I3

theorem Q201_deg : Q201.natDegree = 9 := by
  unfold Q201
  rw [natDegree_map_I3 Q201z_monic, Q201z_deg]

noncomputable def Q201R0z : ℤ[X] := X
noncomputable def Q201R0 : (ZMod 3)[X] := Polynomial.map I3 Q201R0z
noncomputable def Q201R1z : ℤ[X] := X ^ 3
noncomputable def Q201R1 : (ZMod 3)[X] := Polynomial.map I3 Q201R1z
noncomputable def Q201R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def Q201R2 : (ZMod 3)[X] := Polynomial.map I3 Q201R2z
noncomputable def Q201R3z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q201R3 : (ZMod 3)[X] := Polynomial.map I3 Q201R3z
noncomputable def Q201R4z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q201R4 : (ZMod 3)[X] := Polynomial.map I3 Q201R4z
noncomputable def Q201R5z : ℤ[X] := 1 + X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8
noncomputable def Q201R5 : (ZMod 3)[X] := Polynomial.map I3 Q201R5z
noncomputable def Q201R6z : ℤ[X] := X + 2 * X ^ 2 + X ^ 6 + 2 * X ^ 8
noncomputable def Q201R6 : (ZMod 3)[X] := Polynomial.map I3 Q201R6z
noncomputable def Q201R7z : ℤ[X] := X + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def Q201R7 : (ZMod 3)[X] := Polynomial.map I3 Q201R7z
noncomputable def Q201R8z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q201R8 : (ZMod 3)[X] := Polynomial.map I3 Q201R8z
noncomputable def Q201R9z : ℤ[X] := X
noncomputable def Q201R9 : (ZMod 3)[X] := Polynomial.map I3 Q201R9z

noncomputable def Q201Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q201Q0 : (ZMod 3)[X] := Polynomial.map I3 Q201Q0z
noncomputable def Q201E0z : ℤ[X] := (0 : ℤ[X])

theorem Q201_step_0 :
    Q201 ∣ Q201R0 ^ 3 - Q201R1 := by
  have hZ : Q201R0z ^ 3 = Q201z * Q201Q0z + Q201R1z + 3 * Q201E0z := by
    simp only [Q201R0z, Q201z, Q201Q0z, Q201R1z, Q201E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q0, ?_⟩
  change (Polynomial.map I3 Q201R0z) ^ 3 - Polynomial.map I3 Q201R1z =
    Q201 * Polynomial.map I3 Q201Q0z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q1z : ℤ[X] := 1
noncomputable def Q201Q1 : (ZMod 3)[X] := Polynomial.map I3 Q201Q1z
noncomputable def Q201E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 8

theorem Q201_step_1 :
    Q201 ∣ Q201R1 ^ 3 - Q201R2 := by
  have hZ : Q201R1z ^ 3 = Q201z * Q201Q1z + Q201R2z + 3 * Q201E1z := by
    simp only [Q201R1z, Q201z, Q201Q1z, Q201R2z, Q201E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q1, ?_⟩
  change (Polynomial.map I3 Q201R1z) ^ 3 - Polynomial.map I3 Q201R2z =
    Q201 * Polynomial.map I3 Q201Q1z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q2z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 8 + 2 * X ^ 10 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q201Q2 : (ZMod 3)[X] := Polynomial.map I3 Q201Q2z
noncomputable def Q201E2z : ℤ[X] := 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 9 * X ^ 4 + 16 * X ^ 5 + 17 * X ^ 6 + 27 * X ^ 7 + 31 * X ^ 8 + 34 * X ^ 9 + 43 * X ^ 10 + 36 * X ^ 11 + 42 * X ^ 12 + 38 * X ^ 13 + 28 * X ^ 14 + 30 * X ^ 15 + 17 * X ^ 16 + 17 * X ^ 17 + 9 * X ^ 18 + 4 * X ^ 19 + 5 * X ^ 20 + X ^ 22 - X ^ 23

theorem Q201_step_2 :
    Q201 ∣ Q201R2 ^ 3 - Q201R3 := by
  have hZ : Q201R2z ^ 3 = Q201z * Q201Q2z + Q201R3z + 3 * Q201E2z := by
    simp only [Q201R2z, Q201z, Q201Q2z, Q201R3z, Q201E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q2, ?_⟩
  change (Polynomial.map I3 Q201R2z) ^ 3 - Polynomial.map I3 Q201R3z =
    Q201 * Polynomial.map I3 Q201Q2z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q3z : ℤ[X] := 2 + X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q201Q3 : (ZMod 3)[X] := Polynomial.map I3 Q201Q3z
noncomputable def Q201E3z : ℤ[X] := (-1) - 2 * X - X ^ 2 + 2 * X ^ 5 + 6 * X ^ 6 + 10 * X ^ 7 + 17 * X ^ 8 + 20 * X ^ 9 + 25 * X ^ 10 + 33 * X ^ 11 + 33 * X ^ 12 + 32 * X ^ 13 + 27 * X ^ 14 + 20 * X ^ 15 + 19 * X ^ 16 + 12 * X ^ 17 + 6 * X ^ 18 + 4 * X ^ 19 + 2 * X ^ 20 + X ^ 21 - X ^ 23

theorem Q201_step_3 :
    Q201 ∣ Q201R3 ^ 3 - Q201R4 := by
  have hZ : Q201R3z ^ 3 = Q201z * Q201Q3z + Q201R4z + 3 * Q201E3z := by
    simp only [Q201R3z, Q201z, Q201Q3z, Q201R4z, Q201E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q3, ?_⟩
  change (Polynomial.map I3 Q201R3z) ^ 3 - Polynomial.map I3 Q201R4z =
    Q201 * Polynomial.map I3 Q201Q3z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q201Q4 : (ZMod 3)[X] := Polynomial.map I3 Q201Q4z
noncomputable def Q201E4z : ℤ[X] := (-1) - 2 * X - 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 7 * X ^ 5 + 14 * X ^ 6 + 18 * X ^ 7 + 27 * X ^ 8 + 28 * X ^ 9 + 32 * X ^ 10 + 32 * X ^ 11 + 30 * X ^ 12 + 27 * X ^ 13 + 20 * X ^ 14 + 16 * X ^ 15 + 11 * X ^ 16 + 9 * X ^ 17 + 3 * X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 - X ^ 23

theorem Q201_step_4 :
    Q201 ∣ Q201R4 ^ 3 - Q201R5 := by
  have hZ : Q201R4z ^ 3 = Q201z * Q201Q4z + Q201R5z + 3 * Q201E4z := by
    simp only [Q201R4z, Q201z, Q201Q4z, Q201R5z, Q201E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q4, ?_⟩
  change (Polynomial.map I3 Q201R4z) ^ 3 - Polynomial.map I3 Q201R5z =
    Q201 * Polynomial.map I3 Q201Q4z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q5z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q201Q5 : (ZMod 3)[X] := Polynomial.map I3 Q201Q5z
noncomputable def Q201E5z : ℤ[X] := (-1) - X ^ 2 + X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 6 * X ^ 6 + 8 * X ^ 7 + 12 * X ^ 8 + 16 * X ^ 9 + 12 * X ^ 10 + 24 * X ^ 11 + 22 * X ^ 12 + 24 * X ^ 13 + 19 * X ^ 14 + 19 * X ^ 15 + 26 * X ^ 16 + 14 * X ^ 17 + 12 * X ^ 18 + 10 * X ^ 19 + 9 * X ^ 20 + 6 * X ^ 21 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q201_step_5 :
    Q201 ∣ Q201R5 ^ 3 - Q201R6 := by
  have hZ : Q201R5z ^ 3 = Q201z * Q201Q5z + Q201R6z + 3 * Q201E5z := by
    simp only [Q201R5z, Q201z, Q201Q5z, Q201R6z, Q201E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q5, ?_⟩
  change (Polynomial.map I3 Q201R5z) ^ 3 - Polynomial.map I3 Q201R6z =
    Q201 * Polynomial.map I3 Q201Q5z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q6z : ℤ[X] := X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 8 + X ^ 10 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q201Q6 : (ZMod 3)[X] := Polynomial.map I3 Q201Q6z
noncomputable def Q201E6z : ℤ[X] := -X - X ^ 2 - X ^ 3 + 2 * X ^ 5 - 2 * X ^ 7 - 2 * X ^ 8 + X ^ 9 + 3 * X ^ 10 + 5 * X ^ 11 + 6 * X ^ 12 - 3 * X ^ 13 - 2 * X ^ 14 + X ^ 15 + 5 * X ^ 16 + 2 * X ^ 17 + 5 * X ^ 18 - 3 * X ^ 19 - 2 * X ^ 21 + 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q201_step_6 :
    Q201 ∣ Q201R6 ^ 3 - Q201R7 := by
  have hZ : Q201R6z ^ 3 = Q201z * Q201Q6z + Q201R7z + 3 * Q201E6z := by
    simp only [Q201R6z, Q201z, Q201Q6z, Q201R7z, Q201E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q6, ?_⟩
  change (Polynomial.map I3 Q201R6z) ^ 3 - Polynomial.map I3 Q201R7z =
    Q201 * Polynomial.map I3 Q201Q6z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q7z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9
noncomputable def Q201Q7 : (ZMod 3)[X] := Polynomial.map I3 Q201Q7z
noncomputable def Q201E7z : ℤ[X] := (-1) - 2 * X - 2 * X ^ 2 - X ^ 3 - X ^ 4 - 2 * X ^ 5 - X ^ 6 - X ^ 7 + 2 * X ^ 8 + 3 * X ^ 9 + 5 * X ^ 10 + 8 * X ^ 11 + 8 * X ^ 12 + 8 * X ^ 13 + 6 * X ^ 14 + 4 * X ^ 15 + 2 * X ^ 16

theorem Q201_step_7 :
    Q201 ∣ Q201R7 ^ 3 - Q201R8 := by
  have hZ : Q201R7z ^ 3 = Q201z * Q201Q7z + Q201R8z + 3 * Q201E7z := by
    simp only [Q201R7z, Q201z, Q201Q7z, Q201R8z, Q201E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q7, ?_⟩
  change (Polynomial.map I3 Q201R7z) ^ 3 - Polynomial.map I3 Q201R8z =
    Q201 * Polynomial.map I3 Q201Q7z
  rw [hm]
  unfold Q201
  ring

noncomputable def Q201Q8z : ℤ[X] := 2 + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q201Q8 : (ZMod 3)[X] := Polynomial.map I3 Q201Q8z
noncomputable def Q201E8z : ℤ[X] := (-1) + 3 * X ^ 2 + 5 * X ^ 3 + 9 * X ^ 4 + 14 * X ^ 5 + 16 * X ^ 6 + 23 * X ^ 7 + 27 * X ^ 8 + 29 * X ^ 9 + 44 * X ^ 10 + 40 * X ^ 11 + 44 * X ^ 12 + 44 * X ^ 13 + 30 * X ^ 14 + 42 * X ^ 15 + 32 * X ^ 16 + 31 * X ^ 17 + 28 * X ^ 18 + 12 * X ^ 19 + 12 * X ^ 20 + 8 * X ^ 21 + 6 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q201_step_8 :
    Q201 ∣ Q201R8 ^ 3 - Q201R9 := by
  have hZ : Q201R8z ^ 3 = Q201z * Q201Q8z + Q201R9z + 3 * Q201E8z := by
    simp only [Q201R8z, Q201z, Q201Q8z, Q201R9z, Q201E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q201Q8, ?_⟩
  change (Polynomial.map I3 Q201R8z) ^ 3 - Polynomial.map I3 Q201R9z =
    Q201 * Polynomial.map I3 Q201Q8z
  rw [hm]
  unfold Q201
  ring

theorem Q201_chain_0 : Q201 ∣ X ^ (3 ^ 0) - Q201R0 := by
  have hR0 : Q201R0 = X := by
    unfold Q201R0
    simp [Q201R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q201

theorem Q201_chain_1 : Q201 ∣ X ^ (3 ^ 1) - Q201R1 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 0)
    (R := Q201R0) (R' := Q201R1) Q201_chain_0 Q201_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_2 : Q201 ∣ X ^ (3 ^ 2) - Q201R2 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 1)
    (R := Q201R1) (R' := Q201R2) Q201_chain_1 Q201_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_3 : Q201 ∣ X ^ (3 ^ 3) - Q201R3 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 2)
    (R := Q201R2) (R' := Q201R3) Q201_chain_2 Q201_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_4 : Q201 ∣ X ^ (3 ^ 4) - Q201R4 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 3)
    (R := Q201R3) (R' := Q201R4) Q201_chain_3 Q201_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_5 : Q201 ∣ X ^ (3 ^ 5) - Q201R5 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 4)
    (R := Q201R4) (R' := Q201R5) Q201_chain_4 Q201_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_6 : Q201 ∣ X ^ (3 ^ 6) - Q201R6 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 5)
    (R := Q201R5) (R' := Q201R6) Q201_chain_5 Q201_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_7 : Q201 ∣ X ^ (3 ^ 7) - Q201R7 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 6)
    (R := Q201R6) (R' := Q201R7) Q201_chain_6 Q201_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_8 : Q201 ∣ X ^ (3 ^ 8) - Q201R8 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 7)
    (R := Q201R7) (R' := Q201R8) Q201_chain_7 Q201_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_chain_9 : Q201 ∣ X ^ (3 ^ 9) - Q201R9 := by
  have h := dvd_pow_three_step (f := Q201) (n := 3 ^ 8)
    (R := Q201R8) (R' := Q201R9) Q201_chain_8 Q201_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q201_dvd_X_pow_sub_X : Q201 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q201_chain_9
  have hR : Q201R9 = X := by
    unfold Q201R9
    simp [Q201R9z]
  rw [hR] at h
  exact h

noncomputable def Q201U1z : ℤ[X] := 2 + 2 * X + X ^ 2
noncomputable def Q201V1z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q201C1z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q201_coprime_R1 : IsCoprime Q201 (Q201R1 - X) := by
  have hZ : Q201U1z * Q201z + Q201V1z * (Q201R1z - X) =
      1 + 3 * Q201C1z := by
    simp only [Q201U1z, Q201V1z, Q201z, Q201R1z, Q201C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q201U1z, Polynomial.map I3 Q201V1z, hm⟩

theorem Q201_coprime_1 : IsCoprime Q201 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q201_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q201R1 - X) + Q201 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q201_coprime_R1

noncomputable def Q201U3z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5
noncomputable def Q201V3z : ℤ[X] := 1 + X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q201C3z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 6 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 + X ^ 14

theorem Q201_coprime_R3 : IsCoprime Q201 (Q201R3 - X) := by
  have hZ : Q201U3z * Q201z + Q201V3z * (Q201R3z - X) =
      1 + 3 * Q201C3z := by
    simp only [Q201U3z, Q201V3z, Q201z, Q201R3z, Q201C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q201U3z, Polynomial.map I3 Q201V3z, hm⟩

theorem Q201_coprime_3 : IsCoprime Q201 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q201_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q201R3 - X) + Q201 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q201_coprime_R3

theorem Q201_irreducible : Irreducible Q201 := by
  refine irreducible_of_rabin3 (f := Q201) Q201_deg (by norm_num : 0 < 9)
    Q201_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q201_coprime_1
  · norm_num at hm
  · simpa using Q201_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q201sz : ℤ[X] := 1 + 2 * X ^ 6 + X ^ 9
noncomputable def Q201Iz : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 8

theorem S2_2_add_Q201 :
    S2_2 + Q201 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q201z = Q201sz - S2_2z + 3 * Q201Iz := by
    unfold Q201z Q201sz S2_2z Q201Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (0 : ZMod 3) (1 : ZMod 3)]
  unfold Q201 S2_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q201sz, Polynomial.C_ofNat] <;> ring

theorem cover_201 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S2_2, Q201, S2_2_monic, S2_2_deg, S2_2_irreducible,
    Q201_monic, Q201_deg, Q201_irreducible, S2_2_add_Q201⟩

-- ---------- target (2,0,2): template T1 shift 1 ----------
noncomputable def Q202z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q202 : (ZMod 3)[X] := Polynomial.map I3 Q202z

theorem Q202z_monic : Q202z.Monic := by
  unfold Q202z
  rw [show (1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q202z_deg : Q202z.natDegree = 9 := by
  unfold Q202z
  compute_degree!

theorem Q202_monic : Q202.Monic := by
  unfold Q202
  exact Q202z_monic.map I3

theorem Q202_deg : Q202.natDegree = 9 := by
  unfold Q202
  rw [natDegree_map_I3 Q202z_monic, Q202z_deg]

noncomputable def Q202R0z : ℤ[X] := X
noncomputable def Q202R0 : (ZMod 3)[X] := Polynomial.map I3 Q202R0z
noncomputable def Q202R1z : ℤ[X] := X ^ 3
noncomputable def Q202R1 : (ZMod 3)[X] := Polynomial.map I3 Q202R1z
noncomputable def Q202R2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q202R2 : (ZMod 3)[X] := Polynomial.map I3 Q202R2z
noncomputable def Q202R3z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q202R3 : (ZMod 3)[X] := Polynomial.map I3 Q202R3z
noncomputable def Q202R4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 7 + 2 * X ^ 8
noncomputable def Q202R4 : (ZMod 3)[X] := Polynomial.map I3 Q202R4z
noncomputable def Q202R5z : ℤ[X] := X + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q202R5 : (ZMod 3)[X] := Polynomial.map I3 Q202R5z
noncomputable def Q202R6z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q202R6 : (ZMod 3)[X] := Polynomial.map I3 Q202R6z
noncomputable def Q202R7z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q202R7 : (ZMod 3)[X] := Polynomial.map I3 Q202R7z
noncomputable def Q202R8z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q202R8 : (ZMod 3)[X] := Polynomial.map I3 Q202R8z
noncomputable def Q202R9z : ℤ[X] := X
noncomputable def Q202R9 : (ZMod 3)[X] := Polynomial.map I3 Q202R9z

noncomputable def Q202Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q202Q0 : (ZMod 3)[X] := Polynomial.map I3 Q202Q0z
noncomputable def Q202E0z : ℤ[X] := (0 : ℤ[X])

theorem Q202_step_0 :
    Q202 ∣ Q202R0 ^ 3 - Q202R1 := by
  have hZ : Q202R0z ^ 3 = Q202z * Q202Q0z + Q202R1z + 3 * Q202E0z := by
    simp only [Q202R0z, Q202z, Q202Q0z, Q202R1z, Q202E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q0, ?_⟩
  change (Polynomial.map I3 Q202R0z) ^ 3 - Polynomial.map I3 Q202R1z =
    Q202 * Polynomial.map I3 Q202Q0z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q1z : ℤ[X] := 1
noncomputable def Q202Q1 : (ZMod 3)[X] := Polynomial.map I3 Q202Q1z
noncomputable def Q202E1z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q202_step_1 :
    Q202 ∣ Q202R1 ^ 3 - Q202R2 := by
  have hZ : Q202R1z ^ 3 = Q202z * Q202Q1z + Q202R2z + 3 * Q202E1z := by
    simp only [Q202R1z, Q202z, Q202Q1z, Q202R2z, Q202E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q1, ?_⟩
  change (Polynomial.map I3 Q202R1z) ^ 3 - Polynomial.map I3 Q202R2z =
    Q202 * Polynomial.map I3 Q202Q1z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q2z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q202Q2 : (ZMod 3)[X] := Polynomial.map I3 Q202Q2z
noncomputable def Q202E2z : ℤ[X] := 2 + 7 * X + 6 * X ^ 2 + 9 * X ^ 3 + 18 * X ^ 4 + 17 * X ^ 5 + 19 * X ^ 6 + 30 * X ^ 7 + 37 * X ^ 8 + 35 * X ^ 9 + 36 * X ^ 10 + 42 * X ^ 11 + 37 * X ^ 12 + 37 * X ^ 13 + 38 * X ^ 14 + 34 * X ^ 15 + 25 * X ^ 16 + 20 * X ^ 17 + 16 * X ^ 18 + 11 * X ^ 19 + 7 * X ^ 20 + 6 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q202_step_2 :
    Q202 ∣ Q202R2 ^ 3 - Q202R3 := by
  have hZ : Q202R2z ^ 3 = Q202z * Q202Q2z + Q202R3z + 3 * Q202E2z := by
    simp only [Q202R2z, Q202z, Q202Q2z, Q202R3z, Q202E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q2, ?_⟩
  change (Polynomial.map I3 Q202R2z) ^ 3 - Polynomial.map I3 Q202R3z =
    Q202 * Polynomial.map I3 Q202Q2z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q3z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q202Q3 : (ZMod 3)[X] := Polynomial.map I3 Q202Q3z
noncomputable def Q202E3z : ℤ[X] := 2 + 3 * X + 9 * X ^ 2 + 11 * X ^ 3 + 16 * X ^ 4 + 20 * X ^ 5 + 27 * X ^ 6 + 34 * X ^ 7 + 40 * X ^ 8 + 46 * X ^ 9 + 43 * X ^ 10 + 42 * X ^ 11 + 41 * X ^ 12 + 44 * X ^ 13 + 39 * X ^ 14 + 29 * X ^ 15 + 22 * X ^ 16 + 14 * X ^ 17 + 12 * X ^ 18 + 10 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21

theorem Q202_step_3 :
    Q202 ∣ Q202R3 ^ 3 - Q202R4 := by
  have hZ : Q202R3z ^ 3 = Q202z * Q202Q3z + Q202R4z + 3 * Q202E3z := by
    simp only [Q202R3z, Q202z, Q202Q3z, Q202R4z, Q202E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q3, ?_⟩
  change (Polynomial.map I3 Q202R3z) ^ 3 - Polynomial.map I3 Q202R4z =
    Q202 * Polynomial.map I3 Q202Q3z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q202Q4 : (ZMod 3)[X] := Polynomial.map I3 Q202Q4z
noncomputable def Q202E4z : ℤ[X] := X + 5 * X ^ 2 + 9 * X ^ 3 + 13 * X ^ 4 + 13 * X ^ 5 + 14 * X ^ 6 + 13 * X ^ 7 + 14 * X ^ 8 + 20 * X ^ 9 + 26 * X ^ 10 + 18 * X ^ 11 + 22 * X ^ 12 + 19 * X ^ 13 + 11 * X ^ 14 + 3 * X ^ 15 + 17 * X ^ 16 + 12 * X ^ 17 + 5 * X ^ 18 + 3 * X ^ 19 + 4 * X ^ 20 - 2 * X ^ 21 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q202_step_4 :
    Q202 ∣ Q202R4 ^ 3 - Q202R5 := by
  have hZ : Q202R4z ^ 3 = Q202z * Q202Q4z + Q202R5z + 3 * Q202E4z := by
    simp only [Q202R4z, Q202z, Q202Q4z, Q202R5z, Q202E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q4, ?_⟩
  change (Polynomial.map I3 Q202R4z) ^ 3 - Polynomial.map I3 Q202R5z =
    Q202 * Polynomial.map I3 Q202Q4z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q5z : ℤ[X] := 1 + 2 * X + X ^ 5 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q202Q5 : (ZMod 3)[X] := Polynomial.map I3 Q202Q5z
noncomputable def Q202E5z : ℤ[X] := (-1) - X - X ^ 2 - 2 * X ^ 4 - X ^ 5 - 3 * X ^ 6 + 3 * X ^ 7 + 5 * X ^ 9 + 7 * X ^ 10 + 8 * X ^ 11 + 15 * X ^ 12 + 10 * X ^ 13 + 16 * X ^ 14 + 15 * X ^ 15 + 14 * X ^ 16 + 14 * X ^ 17 + 9 * X ^ 18 + 9 * X ^ 19 + 6 * X ^ 20 + 4 * X ^ 21 + 2 * X ^ 22

theorem Q202_step_5 :
    Q202 ∣ Q202R5 ^ 3 - Q202R6 := by
  have hZ : Q202R5z ^ 3 = Q202z * Q202Q5z + Q202R6z + 3 * Q202E5z := by
    simp only [Q202R5z, Q202z, Q202Q5z, Q202R6z, Q202E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q5, ?_⟩
  change (Polynomial.map I3 Q202R5z) ^ 3 - Polynomial.map I3 Q202R6z =
    Q202 * Polynomial.map I3 Q202Q5z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q6z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q202Q6 : (ZMod 3)[X] := Polynomial.map I3 Q202Q6z
noncomputable def Q202E6z : ℤ[X] := 2 - X + 3 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 4 + 6 * X ^ 5 + 13 * X ^ 6 + 9 * X ^ 7 + 18 * X ^ 8 + 18 * X ^ 9 + 30 * X ^ 10 + 29 * X ^ 11 + 37 * X ^ 12 + 33 * X ^ 13 + 35 * X ^ 14 + 32 * X ^ 15 + 33 * X ^ 16 + 28 * X ^ 17 + 23 * X ^ 18 + 16 * X ^ 19 + 10 * X ^ 20 + 5 * X ^ 21 + 2 * X ^ 22

theorem Q202_step_6 :
    Q202 ∣ Q202R6 ^ 3 - Q202R7 := by
  have hZ : Q202R6z ^ 3 = Q202z * Q202Q6z + Q202R7z + 3 * Q202E6z := by
    simp only [Q202R6z, Q202z, Q202Q6z, Q202R7z, Q202E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q6, ?_⟩
  change (Polynomial.map I3 Q202R6z) ^ 3 - Polynomial.map I3 Q202R7z =
    Q202 * Polynomial.map I3 Q202Q6z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q7z : ℤ[X] := 2 + X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q202Q7 : (ZMod 3)[X] := Polynomial.map I3 Q202Q7z
noncomputable def Q202E7z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 11 * X ^ 3 + 19 * X ^ 4 + 30 * X ^ 5 + 40 * X ^ 6 + 49 * X ^ 7 + 56 * X ^ 8 + 65 * X ^ 9 + 72 * X ^ 10 + 74 * X ^ 11 + 74 * X ^ 12 + 68 * X ^ 13 + 59 * X ^ 14 + 49 * X ^ 15 + 43 * X ^ 16 + 35 * X ^ 17 + 25 * X ^ 18 + 17 * X ^ 19 + 11 * X ^ 20 + 6 * X ^ 21 + 4 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q202_step_7 :
    Q202 ∣ Q202R7 ^ 3 - Q202R8 := by
  have hZ : Q202R7z ^ 3 = Q202z * Q202Q7z + Q202R8z + 3 * Q202E7z := by
    simp only [Q202R7z, Q202z, Q202Q7z, Q202R8z, Q202E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q7, ?_⟩
  change (Polynomial.map I3 Q202R7z) ^ 3 - Polynomial.map I3 Q202R8z =
    Q202 * Polynomial.map I3 Q202Q7z
  rw [hm]
  unfold Q202
  ring

noncomputable def Q202Q8z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q202Q8 : (ZMod 3)[X] := Polynomial.map I3 Q202Q8z
noncomputable def Q202E8z : ℤ[X] := 2 - X + 8 * X ^ 2 + 3 * X ^ 3 + 10 * X ^ 4 + 6 * X ^ 5 + 14 * X ^ 6 + 9 * X ^ 7 + 20 * X ^ 8 + 12 * X ^ 9 + 26 * X ^ 10 + 15 * X ^ 11 + 21 * X ^ 12 + 13 * X ^ 13 + 18 * X ^ 14 + 10 * X ^ 15 + 17 * X ^ 16 + 10 * X ^ 17 + 12 * X ^ 18 + 4 * X ^ 19 + 3 * X ^ 20 + 2 * X ^ 21 + 4 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q202_step_8 :
    Q202 ∣ Q202R8 ^ 3 - Q202R9 := by
  have hZ : Q202R8z ^ 3 = Q202z * Q202Q8z + Q202R9z + 3 * Q202E8z := by
    simp only [Q202R8z, Q202z, Q202Q8z, Q202R9z, Q202E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q202Q8, ?_⟩
  change (Polynomial.map I3 Q202R8z) ^ 3 - Polynomial.map I3 Q202R9z =
    Q202 * Polynomial.map I3 Q202Q8z
  rw [hm]
  unfold Q202
  ring

theorem Q202_chain_0 : Q202 ∣ X ^ (3 ^ 0) - Q202R0 := by
  have hR0 : Q202R0 = X := by
    unfold Q202R0
    simp [Q202R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q202

theorem Q202_chain_1 : Q202 ∣ X ^ (3 ^ 1) - Q202R1 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 0)
    (R := Q202R0) (R' := Q202R1) Q202_chain_0 Q202_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_2 : Q202 ∣ X ^ (3 ^ 2) - Q202R2 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 1)
    (R := Q202R1) (R' := Q202R2) Q202_chain_1 Q202_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_3 : Q202 ∣ X ^ (3 ^ 3) - Q202R3 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 2)
    (R := Q202R2) (R' := Q202R3) Q202_chain_2 Q202_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_4 : Q202 ∣ X ^ (3 ^ 4) - Q202R4 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 3)
    (R := Q202R3) (R' := Q202R4) Q202_chain_3 Q202_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_5 : Q202 ∣ X ^ (3 ^ 5) - Q202R5 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 4)
    (R := Q202R4) (R' := Q202R5) Q202_chain_4 Q202_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_6 : Q202 ∣ X ^ (3 ^ 6) - Q202R6 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 5)
    (R := Q202R5) (R' := Q202R6) Q202_chain_5 Q202_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_7 : Q202 ∣ X ^ (3 ^ 7) - Q202R7 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 6)
    (R := Q202R6) (R' := Q202R7) Q202_chain_6 Q202_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_8 : Q202 ∣ X ^ (3 ^ 8) - Q202R8 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 7)
    (R := Q202R7) (R' := Q202R8) Q202_chain_7 Q202_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_chain_9 : Q202 ∣ X ^ (3 ^ 9) - Q202R9 := by
  have h := dvd_pow_three_step (f := Q202) (n := 3 ^ 8)
    (R := Q202R8) (R' := Q202R9) Q202_chain_8 Q202_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q202_dvd_X_pow_sub_X : Q202 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q202_chain_9
  have hR : Q202R9 = X := by
    unfold Q202R9
    simp [Q202R9z]
  rw [hR] at h
  exact h

noncomputable def Q202U1z : ℤ[X] := 1
noncomputable def Q202V1z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6
noncomputable def Q202C1z : ℤ[X] := X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9

theorem Q202_coprime_R1 : IsCoprime Q202 (Q202R1 - X) := by
  have hZ : Q202U1z * Q202z + Q202V1z * (Q202R1z - X) =
      1 + 3 * Q202C1z := by
    simp only [Q202U1z, Q202V1z, Q202z, Q202R1z, Q202C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q202U1z, Polynomial.map I3 Q202V1z, hm⟩

theorem Q202_coprime_1 : IsCoprime Q202 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q202_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q202R1 - X) + Q202 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q202_coprime_R1

noncomputable def Q202U3z : ℤ[X] := 2 + X ^ 3 + 2 * X ^ 4 + X ^ 6
noncomputable def Q202V3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def Q202C3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 5 * X ^ 5 + 6 * X ^ 6 + 7 * X ^ 7 + 8 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + X ^ 15

theorem Q202_coprime_R3 : IsCoprime Q202 (Q202R3 - X) := by
  have hZ : Q202U3z * Q202z + Q202V3z * (Q202R3z - X) =
      1 + 3 * Q202C3z := by
    simp only [Q202U3z, Q202V3z, Q202z, Q202R3z, Q202C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q202U3z, Polynomial.map I3 Q202V3z, hm⟩

theorem Q202_coprime_3 : IsCoprime Q202 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q202_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q202R3 - X) + Q202 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q202_coprime_R3

theorem Q202_irreducible : Irreducible Q202 := by
  refine irreducible_of_rabin3 (f := Q202) Q202_deg (by norm_num : 0 < 9)
    Q202_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q202_coprime_1
  · norm_num at hm
  · simpa using Q202_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q202sz : ℤ[X] := 2 + 2 * X ^ 6 + X ^ 9
noncomputable def Q202Iz : ℤ[X] := X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S1_1_add_Q202 :
    S1_1 + Q202 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q202z = Q202sz - S1_1z + 3 * Q202Iz := by
    unfold Q202z Q202sz S1_1z Q202Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (0 : ZMod 3) (2 : ZMod 3)]
  unfold Q202 S1_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q202sz, Polynomial.C_ofNat] <;> ring

theorem cover_202 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (0 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_1, Q202, S1_1_monic, S1_1_deg, S1_1_irreducible,
    Q202_monic, Q202_deg, Q202_irreducible, S1_1_add_Q202⟩

-- ---------- target (2,1,0): template T1 shift 0 ----------
noncomputable def Q210z : ℤ[X] := 2 + X ^ 2 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q210 : (ZMod 3)[X] := Polynomial.map I3 Q210z

theorem Q210z_monic : Q210z.Monic := by
  unfold Q210z
  rw [show (2 + X ^ 2 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 2 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q210z_deg : Q210z.natDegree = 9 := by
  unfold Q210z
  compute_degree!

theorem Q210_monic : Q210.Monic := by
  unfold Q210
  exact Q210z_monic.map I3

theorem Q210_deg : Q210.natDegree = 9 := by
  unfold Q210
  rw [natDegree_map_I3 Q210z_monic, Q210z_deg]

noncomputable def Q210R0z : ℤ[X] := X
noncomputable def Q210R0 : (ZMod 3)[X] := Polynomial.map I3 Q210R0z
noncomputable def Q210R1z : ℤ[X] := X ^ 3
noncomputable def Q210R1 : (ZMod 3)[X] := Polynomial.map I3 Q210R1z
noncomputable def Q210R2z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q210R2 : (ZMod 3)[X] := Polynomial.map I3 Q210R2z
noncomputable def Q210R3z : ℤ[X] := 2 + X ^ 2 + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def Q210R3 : (ZMod 3)[X] := Polynomial.map I3 Q210R3z
noncomputable def Q210R4z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 5
noncomputable def Q210R4 : (ZMod 3)[X] := Polynomial.map I3 Q210R4z
noncomputable def Q210R5z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q210R5 : (ZMod 3)[X] := Polynomial.map I3 Q210R5z
noncomputable def Q210R6z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q210R6 : (ZMod 3)[X] := Polynomial.map I3 Q210R6z
noncomputable def Q210R7z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q210R7 : (ZMod 3)[X] := Polynomial.map I3 Q210R7z
noncomputable def Q210R8z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def Q210R8 : (ZMod 3)[X] := Polynomial.map I3 Q210R8z
noncomputable def Q210R9z : ℤ[X] := X
noncomputable def Q210R9 : (ZMod 3)[X] := Polynomial.map I3 Q210R9z

noncomputable def Q210Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q210Q0 : (ZMod 3)[X] := Polynomial.map I3 Q210Q0z
noncomputable def Q210E0z : ℤ[X] := (0 : ℤ[X])

theorem Q210_step_0 :
    Q210 ∣ Q210R0 ^ 3 - Q210R1 := by
  have hZ : Q210R0z ^ 3 = Q210z * Q210Q0z + Q210R1z + 3 * Q210E0z := by
    simp only [Q210R0z, Q210z, Q210Q0z, Q210R1z, Q210E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q0, ?_⟩
  change (Polynomial.map I3 Q210R0z) ^ 3 - Polynomial.map I3 Q210R1z =
    Q210 * Polynomial.map I3 Q210Q0z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q1z : ℤ[X] := 1
noncomputable def Q210Q1 : (ZMod 3)[X] := Polynomial.map I3 Q210Q1z
noncomputable def Q210E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q210_step_1 :
    Q210 ∣ Q210R1 ^ 3 - Q210R2 := by
  have hZ : Q210R1z ^ 3 = Q210z * Q210Q1z + Q210R2z + 3 * Q210E1z := by
    simp only [Q210R1z, Q210z, Q210Q1z, Q210R2z, Q210E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q1, ?_⟩
  change (Polynomial.map I3 Q210R1z) ^ 3 - Polynomial.map I3 Q210R2z =
    Q210 * Polynomial.map I3 Q210Q1z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6 + X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q210Q2 : (ZMod 3)[X] := Polynomial.map I3 Q210Q2z
noncomputable def Q210E2z : ℤ[X] := (-1) - X ^ 3 + 5 * X ^ 4 - 2 * X ^ 5 + 9 * X ^ 6 - X ^ 7 + 14 * X ^ 8 + X ^ 9 + 16 * X ^ 10 + 4 * X ^ 11 + 15 * X ^ 12 + 6 * X ^ 13 + 13 * X ^ 14 + 7 * X ^ 15 + 10 * X ^ 16 + 4 * X ^ 17 + 4 * X ^ 18 - X ^ 21

theorem Q210_step_2 :
    Q210 ∣ Q210R2 ^ 3 - Q210R3 := by
  have hZ : Q210R2z ^ 3 = Q210z * Q210Q2z + Q210R3z + 3 * Q210E2z := by
    simp only [Q210R2z, Q210z, Q210Q2z, Q210R3z, Q210E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q2, ?_⟩
  change (Polynomial.map I3 Q210R2z) ^ 3 - Polynomial.map I3 Q210R3z =
    Q210 * Polynomial.map I3 Q210Q2z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q3z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q210Q3 : (ZMod 3)[X] := Polynomial.map I3 Q210Q3z
noncomputable def Q210E3z : ℤ[X] := 1 - X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 5 * X ^ 5 + 8 * X ^ 6 + 5 * X ^ 7 + 10 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + 10 * X ^ 11 + 13 * X ^ 12 + 11 * X ^ 13 + 9 * X ^ 14 + 9 * X ^ 15 + 5 * X ^ 16 + 4 * X ^ 17 + 4 * X ^ 18 + 3 * X ^ 19 + X ^ 20

theorem Q210_step_3 :
    Q210 ∣ Q210R3 ^ 3 - Q210R4 := by
  have hZ : Q210R3z ^ 3 = Q210z * Q210Q3z + Q210R4z + 3 * Q210E3z := by
    simp only [Q210R3z, Q210z, Q210Q3z, Q210R4z, Q210E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q3, ?_⟩
  change (Polynomial.map I3 Q210R3z) ^ 3 - Polynomial.map I3 Q210R4z =
    Q210 * Polynomial.map I3 Q210Q3z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q4z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q210Q4 : (ZMod 3)[X] := Polynomial.map I3 Q210Q4z
noncomputable def Q210E4z : ℤ[X] := X + X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 9 * X ^ 5 + 9 * X ^ 6 + 13 * X ^ 7 + 11 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10 + 2 * X ^ 11 + 4 * X ^ 12 + X ^ 13 - 2 * X ^ 14 + 2 * X ^ 15

theorem Q210_step_4 :
    Q210 ∣ Q210R4 ^ 3 - Q210R5 := by
  have hZ : Q210R4z ^ 3 = Q210z * Q210Q4z + Q210R5z + 3 * Q210E4z := by
    simp only [Q210R4z, Q210z, Q210Q4z, Q210R5z, Q210E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q4, ?_⟩
  change (Polynomial.map I3 Q210R4z) ^ 3 - Polynomial.map I3 Q210R5z =
    Q210 * Polynomial.map I3 Q210Q4z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q5z : ℤ[X] := 1 + X + 2 * X ^ 3 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q210Q5 : (ZMod 3)[X] := Polynomial.map I3 Q210Q5z
noncomputable def Q210E5z : ℤ[X] := (-1) - X + X ^ 2 - 2 * X ^ 3 + 5 * X ^ 4 - X ^ 5 + 10 * X ^ 6 - X ^ 7 + 15 * X ^ 8 + 4 * X ^ 9 + 21 * X ^ 10 + 13 * X ^ 11 + 25 * X ^ 12 + 17 * X ^ 13 + 26 * X ^ 14 + 19 * X ^ 15 + 26 * X ^ 16 + 20 * X ^ 17 + 21 * X ^ 18 + 15 * X ^ 19 + 11 * X ^ 20 + 7 * X ^ 21 + 9 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q210_step_5 :
    Q210 ∣ Q210R5 ^ 3 - Q210R6 := by
  have hZ : Q210R5z ^ 3 = Q210z * Q210Q5z + Q210R6z + 3 * Q210E5z := by
    simp only [Q210R5z, Q210z, Q210Q5z, Q210R6z, Q210E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q5, ?_⟩
  change (Polynomial.map I3 Q210R5z) ^ 3 - Polynomial.map I3 Q210R6z =
    Q210 * Polynomial.map I3 Q210Q5z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q6z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 4 + X ^ 5 + X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q210Q6 : (ZMod 3)[X] := Polynomial.map I3 Q210Q6z
noncomputable def Q210E6z : ℤ[X] := 2 + 2 * X + 9 * X ^ 2 + 11 * X ^ 3 + 20 * X ^ 4 + 19 * X ^ 5 + 29 * X ^ 6 + 26 * X ^ 7 + 40 * X ^ 8 + 34 * X ^ 9 + 46 * X ^ 10 + 39 * X ^ 11 + 47 * X ^ 12 + 31 * X ^ 13 + 37 * X ^ 14 + 27 * X ^ 15 + 31 * X ^ 16 + 18 * X ^ 17 + 20 * X ^ 18 + 11 * X ^ 19 + 9 * X ^ 20 + X ^ 21 + 3 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q210_step_6 :
    Q210 ∣ Q210R6 ^ 3 - Q210R7 := by
  have hZ : Q210R6z ^ 3 = Q210z * Q210Q6z + Q210R7z + 3 * Q210E6z := by
    simp only [Q210R6z, Q210z, Q210Q6z, Q210R7z, Q210E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q6, ?_⟩
  change (Polynomial.map I3 Q210R6z) ^ 3 - Polynomial.map I3 Q210R7z =
    Q210 * Polynomial.map I3 Q210Q6z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q7z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q210Q7 : (ZMod 3)[X] := Polynomial.map I3 Q210Q7z
noncomputable def Q210E7z : ℤ[X] := 1 + 7 * X + 10 * X ^ 2 + 17 * X ^ 3 + 23 * X ^ 4 + 32 * X ^ 5 + 44 * X ^ 6 + 57 * X ^ 7 + 71 * X ^ 8 + 77 * X ^ 9 + 82 * X ^ 10 + 87 * X ^ 11 + 89 * X ^ 12 + 88 * X ^ 13 + 84 * X ^ 14 + 72 * X ^ 15 + 60 * X ^ 16 + 47 * X ^ 17 + 38 * X ^ 18 + 28 * X ^ 19 + 19 * X ^ 20 + 10 * X ^ 21 + 4 * X ^ 22 + X ^ 23

theorem Q210_step_7 :
    Q210 ∣ Q210R7 ^ 3 - Q210R8 := by
  have hZ : Q210R7z ^ 3 = Q210z * Q210Q7z + Q210R8z + 3 * Q210E7z := by
    simp only [Q210R7z, Q210z, Q210Q7z, Q210R8z, Q210E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q7, ?_⟩
  change (Polynomial.map I3 Q210R7z) ^ 3 - Polynomial.map I3 Q210R8z =
    Q210 * Polynomial.map I3 Q210Q7z
  rw [hm]
  unfold Q210
  ring

noncomputable def Q210Q8z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q210Q8 : (ZMod 3)[X] := Polynomial.map I3 Q210Q8z
noncomputable def Q210E8z : ℤ[X] := (-1) + X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 8 * X ^ 5 + 13 * X ^ 6 + 16 * X ^ 7 + 25 * X ^ 8 + 26 * X ^ 9 + 33 * X ^ 10 + 33 * X ^ 11 + 36 * X ^ 12 + 40 * X ^ 13 + 34 * X ^ 14 + 33 * X ^ 15 + 23 * X ^ 16 + 19 * X ^ 17 + 15 * X ^ 18 + 9 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21

theorem Q210_step_8 :
    Q210 ∣ Q210R8 ^ 3 - Q210R9 := by
  have hZ : Q210R8z ^ 3 = Q210z * Q210Q8z + Q210R9z + 3 * Q210E8z := by
    simp only [Q210R8z, Q210z, Q210Q8z, Q210R9z, Q210E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q210Q8, ?_⟩
  change (Polynomial.map I3 Q210R8z) ^ 3 - Polynomial.map I3 Q210R9z =
    Q210 * Polynomial.map I3 Q210Q8z
  rw [hm]
  unfold Q210
  ring

theorem Q210_chain_0 : Q210 ∣ X ^ (3 ^ 0) - Q210R0 := by
  have hR0 : Q210R0 = X := by
    unfold Q210R0
    simp [Q210R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q210

theorem Q210_chain_1 : Q210 ∣ X ^ (3 ^ 1) - Q210R1 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 0)
    (R := Q210R0) (R' := Q210R1) Q210_chain_0 Q210_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_2 : Q210 ∣ X ^ (3 ^ 2) - Q210R2 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 1)
    (R := Q210R1) (R' := Q210R2) Q210_chain_1 Q210_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_3 : Q210 ∣ X ^ (3 ^ 3) - Q210R3 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 2)
    (R := Q210R2) (R' := Q210R3) Q210_chain_2 Q210_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_4 : Q210 ∣ X ^ (3 ^ 4) - Q210R4 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 3)
    (R := Q210R3) (R' := Q210R4) Q210_chain_3 Q210_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_5 : Q210 ∣ X ^ (3 ^ 5) - Q210R5 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 4)
    (R := Q210R4) (R' := Q210R5) Q210_chain_4 Q210_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_6 : Q210 ∣ X ^ (3 ^ 6) - Q210R6 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 5)
    (R := Q210R5) (R' := Q210R6) Q210_chain_5 Q210_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_7 : Q210 ∣ X ^ (3 ^ 7) - Q210R7 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 6)
    (R := Q210R6) (R' := Q210R7) Q210_chain_6 Q210_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_8 : Q210 ∣ X ^ (3 ^ 8) - Q210R8 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 7)
    (R := Q210R7) (R' := Q210R8) Q210_chain_7 Q210_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_chain_9 : Q210 ∣ X ^ (3 ^ 9) - Q210R9 := by
  have h := dvd_pow_three_step (f := Q210) (n := 3 ^ 8)
    (R := Q210R8) (R' := Q210R9) Q210_chain_8 Q210_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q210_dvd_X_pow_sub_X : Q210 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q210_chain_9
  have hR : Q210R9 = X := by
    unfold Q210R9
    simp [Q210R9z]
  rw [hR] at h
  exact h

noncomputable def Q210U1z : ℤ[X] := 2
noncomputable def Q210V1z : ℤ[X] := 2 * X + X ^ 3 + 2 * X ^ 5 + X ^ 6
noncomputable def Q210C1z : ℤ[X] := 1 + X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9

theorem Q210_coprime_R1 : IsCoprime Q210 (Q210R1 - X) := by
  have hZ : Q210U1z * Q210z + Q210V1z * (Q210R1z - X) =
      1 + 3 * Q210C1z := by
    simp only [Q210U1z, Q210V1z, Q210z, Q210R1z, Q210C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q210U1z, Polynomial.map I3 Q210V1z, hm⟩

theorem Q210_coprime_1 : IsCoprime Q210 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q210_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q210R1 - X) + Q210 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q210_coprime_R1

noncomputable def Q210U3z : ℤ[X] := 2 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4
noncomputable def Q210V3z : ℤ[X] := 2 * X + X ^ 2 + X ^ 5 + 2 * X ^ 6
noncomputable def Q210C3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 6 * X ^ 8 + 5 * X ^ 9 + 4 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + X ^ 13

theorem Q210_coprime_R3 : IsCoprime Q210 (Q210R3 - X) := by
  have hZ : Q210U3z * Q210z + Q210V3z * (Q210R3z - X) =
      1 + 3 * Q210C3z := by
    simp only [Q210U3z, Q210V3z, Q210z, Q210R3z, Q210C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q210U3z, Polynomial.map I3 Q210V3z, hm⟩

theorem Q210_coprime_3 : IsCoprime Q210 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q210_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q210R3 - X) + Q210 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q210_coprime_R3

theorem Q210_irreducible : Irreducible Q210 := by
  refine irreducible_of_rabin3 (f := Q210) Q210_deg (by norm_num : 0 < 9)
    Q210_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q210_coprime_1
  · norm_num at hm
  · simpa using Q210_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q210sz : ℤ[X] := X ^ 3 + 2 * X ^ 6 + X ^ 9
noncomputable def Q210Iz : ℤ[X] := 1 + X ^ 2 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q210 :
    S1_0 + Q210 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q210z = Q210sz - S1_0z + 3 * Q210Iz := by
    unfold Q210z Q210sz S1_0z Q210Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (1 : ZMod 3) (0 : ZMod 3)]
  unfold Q210 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q210sz, Polynomial.C_ofNat] <;> ring

theorem cover_210 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q210, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q210_monic, Q210_deg, Q210_irreducible, S1_0_add_Q210⟩

-- ---------- target (2,1,1): template T2 shift 1 ----------
noncomputable def Q211z : ℤ[X] := 2 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q211 : (ZMod 3)[X] := Polynomial.map I3 Q211z

theorem Q211z_monic : Q211z.Monic := by
  unfold Q211z
  rw [show (2 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q211z_deg : Q211z.natDegree = 9 := by
  unfold Q211z
  compute_degree!

theorem Q211_monic : Q211.Monic := by
  unfold Q211
  exact Q211z_monic.map I3

theorem Q211_deg : Q211.natDegree = 9 := by
  unfold Q211
  rw [natDegree_map_I3 Q211z_monic, Q211z_deg]

noncomputable def Q211R0z : ℤ[X] := X
noncomputable def Q211R0 : (ZMod 3)[X] := Polynomial.map I3 Q211R0z
noncomputable def Q211R1z : ℤ[X] := X ^ 3
noncomputable def Q211R1 : (ZMod 3)[X] := Polynomial.map I3 Q211R1z
noncomputable def Q211R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 7 + X ^ 8
noncomputable def Q211R2 : (ZMod 3)[X] := Polynomial.map I3 Q211R2z
noncomputable def Q211R3z : ℤ[X] := X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q211R3 : (ZMod 3)[X] := Polynomial.map I3 Q211R3z
noncomputable def Q211R4z : ℤ[X] := X + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q211R4 : (ZMod 3)[X] := Polynomial.map I3 Q211R4z
noncomputable def Q211R5z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q211R5 : (ZMod 3)[X] := Polynomial.map I3 Q211R5z
noncomputable def Q211R6z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 4 + X ^ 5 + X ^ 7 + 2 * X ^ 8
noncomputable def Q211R6 : (ZMod 3)[X] := Polynomial.map I3 Q211R6z
noncomputable def Q211R7z : ℤ[X] := 2 + 2 * X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6
noncomputable def Q211R7 : (ZMod 3)[X] := Polynomial.map I3 Q211R7z
noncomputable def Q211R8z : ℤ[X] := 2 + X ^ 4 + X ^ 6 + 2 * X ^ 8
noncomputable def Q211R8 : (ZMod 3)[X] := Polynomial.map I3 Q211R8z
noncomputable def Q211R9z : ℤ[X] := X
noncomputable def Q211R9 : (ZMod 3)[X] := Polynomial.map I3 Q211R9z

noncomputable def Q211Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q211Q0 : (ZMod 3)[X] := Polynomial.map I3 Q211Q0z
noncomputable def Q211E0z : ℤ[X] := (0 : ℤ[X])

theorem Q211_step_0 :
    Q211 ∣ Q211R0 ^ 3 - Q211R1 := by
  have hZ : Q211R0z ^ 3 = Q211z * Q211Q0z + Q211R1z + 3 * Q211E0z := by
    simp only [Q211R0z, Q211z, Q211Q0z, Q211R1z, Q211E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q0, ?_⟩
  change (Polynomial.map I3 Q211R0z) ^ 3 - Polynomial.map I3 Q211R1z =
    Q211 * Polynomial.map I3 Q211Q0z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q1z : ℤ[X] := 1
noncomputable def Q211Q1 : (ZMod 3)[X] := Polynomial.map I3 Q211Q1z
noncomputable def Q211E1z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 7 - X ^ 8

theorem Q211_step_1 :
    Q211 ∣ Q211R1 ^ 3 - Q211R2 := by
  have hZ : Q211R1z ^ 3 = Q211z * Q211Q1z + Q211R2z + 3 * Q211E1z := by
    simp only [Q211R1z, Q211z, Q211Q1z, Q211R2z, Q211E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q1, ?_⟩
  change (Polynomial.map I3 Q211R1z) ^ 3 - Polynomial.map I3 Q211R2z =
    Q211 * Polynomial.map I3 Q211Q1z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q2z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q211Q2 : (ZMod 3)[X] := Polynomial.map I3 Q211Q2z
noncomputable def Q211E2z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 11 * X ^ 3 + 20 * X ^ 4 + 31 * X ^ 5 + 36 * X ^ 6 + 38 * X ^ 7 + 41 * X ^ 8 + 43 * X ^ 9 + 44 * X ^ 10 + 48 * X ^ 11 + 47 * X ^ 12 + 37 * X ^ 13 + 28 * X ^ 14 + 24 * X ^ 15 + 18 * X ^ 16 + 15 * X ^ 17 + 15 * X ^ 18 + 8 * X ^ 19 + X ^ 20 + 2 * X ^ 21 + 3 * X ^ 22 + X ^ 23

theorem Q211_step_2 :
    Q211 ∣ Q211R2 ^ 3 - Q211R3 := by
  have hZ : Q211R2z ^ 3 = Q211z * Q211Q2z + Q211R3z + 3 * Q211E2z := by
    simp only [Q211R2z, Q211z, Q211Q2z, Q211R3z, Q211E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q2, ?_⟩
  change (Polynomial.map I3 Q211R2z) ^ 3 - Polynomial.map I3 Q211R3z =
    Q211 * Polynomial.map I3 Q211Q2z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q3z : ℤ[X] := X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q211Q3 : (ZMod 3)[X] := Polynomial.map I3 Q211Q3z
noncomputable def Q211E3z : ℤ[X] := -X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - X ^ 5 + X ^ 7 + 5 * X ^ 8 + 9 * X ^ 9 + 13 * X ^ 10 + 17 * X ^ 11 + 20 * X ^ 12 + 24 * X ^ 13 + 28 * X ^ 14 + 31 * X ^ 15 + 31 * X ^ 16 + 27 * X ^ 17 + 22 * X ^ 18 + 19 * X ^ 19 + 16 * X ^ 20 + 11 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q211_step_3 :
    Q211 ∣ Q211R3 ^ 3 - Q211R4 := by
  have hZ : Q211R3z ^ 3 = Q211z * Q211Q3z + Q211R4z + 3 * Q211E3z := by
    simp only [Q211R3z, Q211z, Q211Q3z, Q211R4z, Q211E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q3, ?_⟩
  change (Polynomial.map I3 Q211R3z) ^ 3 - Polynomial.map I3 Q211R4z =
    Q211 * Polynomial.map I3 Q211Q3z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q4z : ℤ[X] := 2 * X + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15
noncomputable def Q211Q4 : (ZMod 3)[X] := Polynomial.map I3 Q211Q4z
noncomputable def Q211E4z : ℤ[X] := -2 * X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 + X ^ 6 - 3 * X ^ 7 - X ^ 8 + 3 * X ^ 9 - 2 * X ^ 10 + 5 * X ^ 11 + 7 * X ^ 12 + 5 * X ^ 13 + 13 * X ^ 14 + 13 * X ^ 15 + 14 * X ^ 16 + 15 * X ^ 17 + 16 * X ^ 18 + 14 * X ^ 19 + 13 * X ^ 20 + 10 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q211_step_4 :
    Q211 ∣ Q211R4 ^ 3 - Q211R5 := by
  have hZ : Q211R4z ^ 3 = Q211z * Q211Q4z + Q211R5z + 3 * Q211E4z := by
    simp only [Q211R4z, Q211z, Q211Q4z, Q211R5z, Q211E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q4, ?_⟩
  change (Polynomial.map I3 Q211R4z) ^ 3 - Polynomial.map I3 Q211R5z =
    Q211 * Polynomial.map I3 Q211Q4z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 6 + X ^ 8 + X ^ 10 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q211Q5 : (ZMod 3)[X] := Polynomial.map I3 Q211Q5z
noncomputable def Q211E5z : ℤ[X] := (-2) - 2 * X - 3 * X ^ 2 + X ^ 4 + 8 * X ^ 5 + 6 * X ^ 6 + 8 * X ^ 7 + 7 * X ^ 9 + 12 * X ^ 10 + 24 * X ^ 11 + 25 * X ^ 12 + 15 * X ^ 13 + 5 * X ^ 14 + 5 * X ^ 15 + 18 * X ^ 16 + 22 * X ^ 17 + 18 * X ^ 18 + 7 * X ^ 19 + 2 * X ^ 21 + 6 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q211_step_5 :
    Q211 ∣ Q211R5 ^ 3 - Q211R6 := by
  have hZ : Q211R5z ^ 3 = Q211z * Q211Q5z + Q211R6z + 3 * Q211E5z := by
    simp only [Q211R5z, Q211z, Q211Q5z, Q211R6z, Q211E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q5, ?_⟩
  change (Polynomial.map I3 Q211R5z) ^ 3 - Polynomial.map I3 Q211R6z =
    Q211 * Polynomial.map I3 Q211Q5z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q6z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q211Q6 : (ZMod 3)[X] := Polynomial.map I3 Q211Q6z
noncomputable def Q211E6z : ℤ[X] := 2 - 2 * X + 3 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 + X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 14 * X ^ 8 + 9 * X ^ 9 + 10 * X ^ 10 + 8 * X ^ 11 + 20 * X ^ 12 + 12 * X ^ 13 + 9 * X ^ 14 + 11 * X ^ 15 + 17 * X ^ 16 + 10 * X ^ 17 + 5 * X ^ 18 + 6 * X ^ 19 + 10 * X ^ 20 + 3 * X ^ 21 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q211_step_6 :
    Q211 ∣ Q211R6 ^ 3 - Q211R7 := by
  have hZ : Q211R6z ^ 3 = Q211z * Q211Q6z + Q211R7z + 3 * Q211E6z := by
    simp only [Q211R6z, Q211z, Q211Q6z, Q211R7z, Q211E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q6, ?_⟩
  change (Polynomial.map I3 Q211R6z) ^ 3 - Polynomial.map I3 Q211R7z =
    Q211 * Polynomial.map I3 Q211Q6z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q7z : ℤ[X] := X ^ 3 + 2 * X ^ 4 + X ^ 8 + X ^ 9
noncomputable def Q211Q7 : (ZMod 3)[X] := Polynomial.map I3 Q211Q7z
noncomputable def Q211E7z : ℤ[X] := 2 + 8 * X + 12 * X ^ 2 + 10 * X ^ 3 + 8 * X ^ 4 + 13 * X ^ 5 + 19 * X ^ 6 + 19 * X ^ 7 + 13 * X ^ 8 + 10 * X ^ 9 + 11 * X ^ 10 + 10 * X ^ 11 + 7 * X ^ 12 + 4 * X ^ 13 + 3 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q211_step_7 :
    Q211 ∣ Q211R7 ^ 3 - Q211R8 := by
  have hZ : Q211R7z ^ 3 = Q211z * Q211Q7z + Q211R8z + 3 * Q211E7z := by
    simp only [Q211R7z, Q211z, Q211Q7z, Q211R8z, Q211E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q7, ?_⟩
  change (Polynomial.map I3 Q211R7z) ^ 3 - Polynomial.map I3 Q211R8z =
    Q211 * Polynomial.map I3 Q211Q7z
  rw [hm]
  unfold Q211
  ring

noncomputable def Q211Q8z : ℤ[X] := 1 + 2 * X + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 10 + X ^ 11 + X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q211Q8 : (ZMod 3)[X] := Polynomial.map I3 Q211Q8z
noncomputable def Q211E8z : ℤ[X] := 2 - 2 * X - X ^ 2 - X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 3 * X ^ 7 + 6 * X ^ 8 - 4 * X ^ 9 + X ^ 10 - 2 * X ^ 11 + 8 * X ^ 12 - 3 * X ^ 13 + 4 * X ^ 14 - 5 * X ^ 15 + 8 * X ^ 16 - 2 * X ^ 17 + 2 * X ^ 18 - 2 * X ^ 19 + 5 * X ^ 20 - X ^ 21 + 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q211_step_8 :
    Q211 ∣ Q211R8 ^ 3 - Q211R9 := by
  have hZ : Q211R8z ^ 3 = Q211z * Q211Q8z + Q211R9z + 3 * Q211E8z := by
    simp only [Q211R8z, Q211z, Q211Q8z, Q211R9z, Q211E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q211Q8, ?_⟩
  change (Polynomial.map I3 Q211R8z) ^ 3 - Polynomial.map I3 Q211R9z =
    Q211 * Polynomial.map I3 Q211Q8z
  rw [hm]
  unfold Q211
  ring

theorem Q211_chain_0 : Q211 ∣ X ^ (3 ^ 0) - Q211R0 := by
  have hR0 : Q211R0 = X := by
    unfold Q211R0
    simp [Q211R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q211

theorem Q211_chain_1 : Q211 ∣ X ^ (3 ^ 1) - Q211R1 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 0)
    (R := Q211R0) (R' := Q211R1) Q211_chain_0 Q211_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_2 : Q211 ∣ X ^ (3 ^ 2) - Q211R2 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 1)
    (R := Q211R1) (R' := Q211R2) Q211_chain_1 Q211_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_3 : Q211 ∣ X ^ (3 ^ 3) - Q211R3 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 2)
    (R := Q211R2) (R' := Q211R3) Q211_chain_2 Q211_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_4 : Q211 ∣ X ^ (3 ^ 4) - Q211R4 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 3)
    (R := Q211R3) (R' := Q211R4) Q211_chain_3 Q211_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_5 : Q211 ∣ X ^ (3 ^ 5) - Q211R5 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 4)
    (R := Q211R4) (R' := Q211R5) Q211_chain_4 Q211_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_6 : Q211 ∣ X ^ (3 ^ 6) - Q211R6 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 5)
    (R := Q211R5) (R' := Q211R6) Q211_chain_5 Q211_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_7 : Q211 ∣ X ^ (3 ^ 7) - Q211R7 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 6)
    (R := Q211R6) (R' := Q211R7) Q211_chain_6 Q211_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_8 : Q211 ∣ X ^ (3 ^ 8) - Q211R8 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 7)
    (R := Q211R7) (R' := Q211R8) Q211_chain_7 Q211_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_chain_9 : Q211 ∣ X ^ (3 ^ 9) - Q211R9 := by
  have h := dvd_pow_three_step (f := Q211) (n := 3 ^ 8)
    (R := Q211R8) (R' := Q211R9) Q211_chain_8 Q211_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q211_dvd_X_pow_sub_X : Q211 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q211_chain_9
  have hR : Q211R9 = X := by
    unfold Q211R9
    simp [Q211R9z]
  rw [hR] at h
  exact h

noncomputable def Q211U1z : ℤ[X] := 2 + X + X ^ 2
noncomputable def Q211V1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 8
noncomputable def Q211C1z : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11

theorem Q211_coprime_R1 : IsCoprime Q211 (Q211R1 - X) := by
  have hZ : Q211U1z * Q211z + Q211V1z * (Q211R1z - X) =
      1 + 3 * Q211C1z := by
    simp only [Q211U1z, Q211V1z, Q211z, Q211R1z, Q211C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q211U1z, Polynomial.map I3 Q211V1z, hm⟩

theorem Q211_coprime_1 : IsCoprime Q211 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q211_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q211R1 - X) + Q211 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q211_coprime_R1

noncomputable def Q211U3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5
noncomputable def Q211V3z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q211C3z : ℤ[X] := 1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 + 5 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 6 * X ^ 10 + 6 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + X ^ 14

theorem Q211_coprime_R3 : IsCoprime Q211 (Q211R3 - X) := by
  have hZ : Q211U3z * Q211z + Q211V3z * (Q211R3z - X) =
      1 + 3 * Q211C3z := by
    simp only [Q211U3z, Q211V3z, Q211z, Q211R3z, Q211C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q211U3z, Polynomial.map I3 Q211V3z, hm⟩

theorem Q211_coprime_3 : IsCoprime Q211 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q211_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q211R3 - X) + Q211 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q211_coprime_R3

theorem Q211_irreducible : Irreducible Q211 := by
  refine irreducible_of_rabin3 (f := Q211) Q211_deg (by norm_num : 0 < 9)
    Q211_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q211_coprime_1
  · norm_num at hm
  · simpa using Q211_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q211sz : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 6 + X ^ 9
noncomputable def Q211Iz : ℤ[X] := 1 + X + X ^ 2 + X ^ 4 + X ^ 7 + X ^ 8

theorem S2_1_add_Q211 :
    S2_1 + Q211 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q211z = Q211sz - S2_1z + 3 * Q211Iz := by
    unfold Q211z Q211sz S2_1z Q211Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (1 : ZMod 3) (1 : ZMod 3)]
  unfold Q211 S2_1
  rw [hm]
  rw [add_sub_cancel]
  simp [Q211sz, Polynomial.C_ofNat] <;> ring

theorem cover_211 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S2_1, Q211, S2_1_monic, S2_1_deg, S2_1_irreducible,
    Q211_monic, Q211_deg, Q211_irreducible, S2_1_add_Q211⟩

-- ---------- target (2,1,2): template T1 shift 0 ----------
noncomputable def Q212z : ℤ[X] := 1 + X ^ 2 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q212 : (ZMod 3)[X] := Polynomial.map I3 Q212z

theorem Q212z_monic : Q212z.Monic := by
  unfold Q212z
  rw [show (1 + X ^ 2 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X ^ 2 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q212z_deg : Q212z.natDegree = 9 := by
  unfold Q212z
  compute_degree!

theorem Q212_monic : Q212.Monic := by
  unfold Q212
  exact Q212z_monic.map I3

theorem Q212_deg : Q212.natDegree = 9 := by
  unfold Q212
  rw [natDegree_map_I3 Q212z_monic, Q212z_deg]

noncomputable def Q212R0z : ℤ[X] := X
noncomputable def Q212R0 : (ZMod 3)[X] := Polynomial.map I3 Q212R0z
noncomputable def Q212R1z : ℤ[X] := X ^ 3
noncomputable def Q212R1 : (ZMod 3)[X] := Polynomial.map I3 Q212R1z
noncomputable def Q212R2z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q212R2 : (ZMod 3)[X] := Polynomial.map I3 Q212R2z
noncomputable def Q212R3z : ℤ[X] := 2 + X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def Q212R3 : (ZMod 3)[X] := Polynomial.map I3 Q212R3z
noncomputable def Q212R4z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q212R4 : (ZMod 3)[X] := Polynomial.map I3 Q212R4z
noncomputable def Q212R5z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 8
noncomputable def Q212R5 : (ZMod 3)[X] := Polynomial.map I3 Q212R5z
noncomputable def Q212R6z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 8
noncomputable def Q212R6 : (ZMod 3)[X] := Polynomial.map I3 Q212R6z
noncomputable def Q212R7z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q212R7 : (ZMod 3)[X] := Polynomial.map I3 Q212R7z
noncomputable def Q212R8z : ℤ[X] := X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q212R8 : (ZMod 3)[X] := Polynomial.map I3 Q212R8z
noncomputable def Q212R9z : ℤ[X] := X
noncomputable def Q212R9 : (ZMod 3)[X] := Polynomial.map I3 Q212R9z

noncomputable def Q212Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q212Q0 : (ZMod 3)[X] := Polynomial.map I3 Q212Q0z
noncomputable def Q212E0z : ℤ[X] := (0 : ℤ[X])

theorem Q212_step_0 :
    Q212 ∣ Q212R0 ^ 3 - Q212R1 := by
  have hZ : Q212R0z ^ 3 = Q212z * Q212Q0z + Q212R1z + 3 * Q212E0z := by
    simp only [Q212R0z, Q212z, Q212Q0z, Q212R1z, Q212E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q0, ?_⟩
  change (Polynomial.map I3 Q212R0z) ^ 3 - Polynomial.map I3 Q212R1z =
    Q212 * Polynomial.map I3 Q212Q0z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q1z : ℤ[X] := 1
noncomputable def Q212Q1 : (ZMod 3)[X] := Polynomial.map I3 Q212Q1z
noncomputable def Q212E1z : ℤ[X] := (-1) - X ^ 2 - X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8

theorem Q212_step_1 :
    Q212 ∣ Q212R1 ^ 3 - Q212R2 := by
  have hZ : Q212R1z ^ 3 = Q212z * Q212Q1z + Q212R2z + 3 * Q212E1z := by
    simp only [Q212R1z, Q212z, Q212Q1z, Q212R2z, Q212E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q1, ?_⟩
  change (Polynomial.map I3 Q212R1z) ^ 3 - Polynomial.map I3 Q212R2z =
    Q212 * Polynomial.map I3 Q212Q1z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q2z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q212Q2 : (ZMod 3)[X] := Polynomial.map I3 Q212Q2z
noncomputable def Q212E2z : ℤ[X] := 2 - X + 8 * X ^ 2 - 2 * X ^ 3 + 15 * X ^ 4 - 2 * X ^ 5 + 21 * X ^ 6 + X ^ 7 + 25 * X ^ 8 + 5 * X ^ 9 + 23 * X ^ 10 + 8 * X ^ 11 + 19 * X ^ 12 + 8 * X ^ 13 + 16 * X ^ 14 + 9 * X ^ 15 + 11 * X ^ 16 + 4 * X ^ 17 + 4 * X ^ 18 - X ^ 21

theorem Q212_step_2 :
    Q212 ∣ Q212R2 ^ 3 - Q212R3 := by
  have hZ : Q212R2z ^ 3 = Q212z * Q212Q2z + Q212R3z + 3 * Q212E2z := by
    simp only [Q212R2z, Q212z, Q212Q2z, Q212R3z, Q212E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q2, ?_⟩
  change (Polynomial.map I3 Q212R2z) ^ 3 - Polynomial.map I3 Q212R3z =
    Q212 * Polynomial.map I3 Q212Q2z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q3z : ℤ[X] := 2 + 2 * X + X ^ 4 + X ^ 6 + 2 * X ^ 7 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q212Q3 : (ZMod 3)[X] := Polynomial.map I3 Q212Q3z
noncomputable def Q212E3z : ℤ[X] := 2 + 3 * X + X ^ 2 + 7 * X ^ 3 + 11 * X ^ 4 + 9 * X ^ 5 + 15 * X ^ 6 + 21 * X ^ 7 + 19 * X ^ 8 + 19 * X ^ 9 + 30 * X ^ 10 + 27 * X ^ 11 + 22 * X ^ 12 + 25 * X ^ 13 + 23 * X ^ 14 + 16 * X ^ 15 + 12 * X ^ 16 + 13 * X ^ 17 + 5 * X ^ 18 + 3 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21

theorem Q212_step_3 :
    Q212 ∣ Q212R3 ^ 3 - Q212R4 := by
  have hZ : Q212R3z ^ 3 = Q212z * Q212Q3z + Q212R4z + 3 * Q212E3z := by
    simp only [Q212R3z, Q212z, Q212Q3z, Q212R4z, Q212E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q3, ?_⟩
  change (Polynomial.map I3 Q212R3z) ^ 3 - Polynomial.map I3 Q212R4z =
    Q212 * Polynomial.map I3 Q212Q3z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q4z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 7 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q212Q4 : (ZMod 3)[X] := Polynomial.map I3 Q212Q4z
noncomputable def Q212E4z : ℤ[X] := (-1) - 2 * X ^ 2 - X ^ 3 - X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 4 * X ^ 7 + 3 * X ^ 8 + 5 * X ^ 9 + 7 * X ^ 10 + 15 * X ^ 11 + 17 * X ^ 12 + 19 * X ^ 13 + 13 * X ^ 14 + 13 * X ^ 15 + 17 * X ^ 16 + 19 * X ^ 17 + 19 * X ^ 18 + 9 * X ^ 19 + 5 * X ^ 20 + 3 * X ^ 21 + 5 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q212_step_4 :
    Q212 ∣ Q212R4 ^ 3 - Q212R5 := by
  have hZ : Q212R4z ^ 3 = Q212z * Q212Q4z + Q212R5z + 3 * Q212E4z := by
    simp only [Q212R4z, Q212z, Q212Q4z, Q212R5z, Q212E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q4, ?_⟩
  change (Polynomial.map I3 Q212R4z) ^ 3 - Polynomial.map I3 Q212R5z =
    Q212 * Polynomial.map I3 Q212Q4z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q5z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 9 + X ^ 11 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q212Q5 : (ZMod 3)[X] := Polynomial.map I3 Q212Q5z
noncomputable def Q212E5z : ℤ[X] := -X + X ^ 2 + X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 14 * X ^ 6 + 14 * X ^ 7 + 22 * X ^ 8 + 18 * X ^ 9 + 24 * X ^ 10 + 15 * X ^ 11 + 20 * X ^ 12 + 12 * X ^ 13 + 18 * X ^ 14 + 7 * X ^ 15 + 9 * X ^ 16 + X ^ 17 + 4 * X ^ 18 - X ^ 19 - 3 * X ^ 21 - X ^ 22 - X ^ 23

theorem Q212_step_5 :
    Q212 ∣ Q212R5 ^ 3 - Q212R6 := by
  have hZ : Q212R5z ^ 3 = Q212z * Q212Q5z + Q212R6z + 3 * Q212E5z := by
    simp only [Q212R5z, Q212z, Q212Q5z, Q212R6z, Q212E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q5, ?_⟩
  change (Polynomial.map I3 Q212R5z) ^ 3 - Polynomial.map I3 Q212R6z =
    Q212 * Polynomial.map I3 Q212Q5z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q6z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 6 + 2 * X ^ 9 + X ^ 11 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q212Q6 : (ZMod 3)[X] := Polynomial.map I3 Q212Q6z
noncomputable def Q212E6z : ℤ[X] := 2 * X + 4 * X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + 9 * X ^ 7 + 9 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 6 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + 5 * X ^ 14 + 3 * X ^ 15 + 2 * X ^ 16 - X ^ 19 - 2 * X ^ 20 - 2 * X ^ 21 - X ^ 22 - X ^ 23

theorem Q212_step_6 :
    Q212 ∣ Q212R6 ^ 3 - Q212R7 := by
  have hZ : Q212R6z ^ 3 = Q212z * Q212Q6z + Q212R7z + 3 * Q212E6z := by
    simp only [Q212R6z, Q212z, Q212Q6z, Q212R7z, Q212E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q6, ?_⟩
  change (Polynomial.map I3 Q212R6z) ^ 3 - Polynomial.map I3 Q212R7z =
    Q212 * Polynomial.map I3 Q212Q6z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q7z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q212Q7 : (ZMod 3)[X] := Polynomial.map I3 Q212Q7z
noncomputable def Q212E7z : ℤ[X] := -X + X ^ 2 + 4 * X ^ 4 + 5 * X ^ 5 + 10 * X ^ 6 + 15 * X ^ 7 + 19 * X ^ 8 + 31 * X ^ 9 + 38 * X ^ 10 + 47 * X ^ 11 + 57 * X ^ 12 + 58 * X ^ 13 + 64 * X ^ 14 + 63 * X ^ 15 + 58 * X ^ 16 + 54 * X ^ 17 + 45 * X ^ 18 + 35 * X ^ 19 + 27 * X ^ 20 + 15 * X ^ 21 + 9 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q212_step_7 :
    Q212 ∣ Q212R7 ^ 3 - Q212R8 := by
  have hZ : Q212R7z ^ 3 = Q212z * Q212Q7z + Q212R8z + 3 * Q212E7z := by
    simp only [Q212R7z, Q212z, Q212Q7z, Q212R8z, Q212E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q7, ?_⟩
  change (Polynomial.map I3 Q212R7z) ^ 3 - Polynomial.map I3 Q212R8z =
    Q212 * Polynomial.map I3 Q212Q7z
  rw [hm]
  unfold Q212
  ring

noncomputable def Q212Q8z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q212Q8 : (ZMod 3)[X] := Polynomial.map I3 Q212Q8z
noncomputable def Q212E8z : ℤ[X] := -X - X ^ 3 + X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 + 8 * X ^ 8 + 11 * X ^ 9 + 18 * X ^ 10 + 22 * X ^ 11 + 29 * X ^ 12 + 34 * X ^ 13 + 35 * X ^ 14 + 37 * X ^ 15 + 39 * X ^ 16 + 35 * X ^ 17 + 31 * X ^ 18 + 27 * X ^ 19 + 19 * X ^ 20 + 11 * X ^ 21 + 9 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q212_step_8 :
    Q212 ∣ Q212R8 ^ 3 - Q212R9 := by
  have hZ : Q212R8z ^ 3 = Q212z * Q212Q8z + Q212R9z + 3 * Q212E8z := by
    simp only [Q212R8z, Q212z, Q212Q8z, Q212R9z, Q212E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q212Q8, ?_⟩
  change (Polynomial.map I3 Q212R8z) ^ 3 - Polynomial.map I3 Q212R9z =
    Q212 * Polynomial.map I3 Q212Q8z
  rw [hm]
  unfold Q212
  ring

theorem Q212_chain_0 : Q212 ∣ X ^ (3 ^ 0) - Q212R0 := by
  have hR0 : Q212R0 = X := by
    unfold Q212R0
    simp [Q212R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q212

theorem Q212_chain_1 : Q212 ∣ X ^ (3 ^ 1) - Q212R1 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 0)
    (R := Q212R0) (R' := Q212R1) Q212_chain_0 Q212_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_2 : Q212 ∣ X ^ (3 ^ 2) - Q212R2 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 1)
    (R := Q212R1) (R' := Q212R2) Q212_chain_1 Q212_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_3 : Q212 ∣ X ^ (3 ^ 3) - Q212R3 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 2)
    (R := Q212R2) (R' := Q212R3) Q212_chain_2 Q212_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_4 : Q212 ∣ X ^ (3 ^ 4) - Q212R4 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 3)
    (R := Q212R3) (R' := Q212R4) Q212_chain_3 Q212_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_5 : Q212 ∣ X ^ (3 ^ 5) - Q212R5 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 4)
    (R := Q212R4) (R' := Q212R5) Q212_chain_4 Q212_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_6 : Q212 ∣ X ^ (3 ^ 6) - Q212R6 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 5)
    (R := Q212R5) (R' := Q212R6) Q212_chain_5 Q212_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_7 : Q212 ∣ X ^ (3 ^ 7) - Q212R7 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 6)
    (R := Q212R6) (R' := Q212R7) Q212_chain_6 Q212_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_8 : Q212 ∣ X ^ (3 ^ 8) - Q212R8 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 7)
    (R := Q212R7) (R' := Q212R8) Q212_chain_7 Q212_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_chain_9 : Q212 ∣ X ^ (3 ^ 9) - Q212R9 := by
  have h := dvd_pow_three_step (f := Q212) (n := 3 ^ 8)
    (R := Q212R8) (R' := Q212R9) Q212_chain_8 Q212_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q212_dvd_X_pow_sub_X : Q212 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q212_chain_9
  have hR : Q212R9 = X := by
    unfold Q212R9
    simp [Q212R9z]
  rw [hR] at h
  exact h

noncomputable def Q212U1z : ℤ[X] := 1
noncomputable def Q212V1z : ℤ[X] := X + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 6
noncomputable def Q212C1z : ℤ[X] := X ^ 6 + X ^ 8 + X ^ 9

theorem Q212_coprime_R1 : IsCoprime Q212 (Q212R1 - X) := by
  have hZ : Q212U1z * Q212z + Q212V1z * (Q212R1z - X) =
      1 + 3 * Q212C1z := by
    simp only [Q212U1z, Q212V1z, Q212z, Q212R1z, Q212C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q212U1z, Polynomial.map I3 Q212V1z, hm⟩

theorem Q212_coprime_1 : IsCoprime Q212 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q212_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q212R1 - X) + Q212 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q212_coprime_R1

noncomputable def Q212U3z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6
noncomputable def Q212V3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def Q212C3z : ℤ[X] := 1 + 2 * X + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 6 * X ^ 7 + 7 * X ^ 8 + 6 * X ^ 9 + 7 * X ^ 10 + 6 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + X ^ 14 + X ^ 15

theorem Q212_coprime_R3 : IsCoprime Q212 (Q212R3 - X) := by
  have hZ : Q212U3z * Q212z + Q212V3z * (Q212R3z - X) =
      1 + 3 * Q212C3z := by
    simp only [Q212U3z, Q212V3z, Q212z, Q212R3z, Q212C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q212U3z, Polynomial.map I3 Q212V3z, hm⟩

theorem Q212_coprime_3 : IsCoprime Q212 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q212_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q212R3 - X) + Q212 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q212_coprime_R3

theorem Q212_irreducible : Irreducible Q212 := by
  refine irreducible_of_rabin3 (f := Q212) Q212_deg (by norm_num : 0 < 9)
    Q212_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q212_coprime_1
  · norm_num at hm
  · simpa using Q212_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q212sz : ℤ[X] := 2 + X ^ 3 + 2 * X ^ 6 + X ^ 9
noncomputable def Q212Iz : ℤ[X] := X ^ 2 + X ^ 4 + X ^ 7 + X ^ 8

theorem S1_0_add_Q212 :
    S1_0 + Q212 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q212z = Q212sz - S1_0z + 3 * Q212Iz := by
    unfold Q212z Q212sz S1_0z Q212Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (1 : ZMod 3) (2 : ZMod 3)]
  unfold Q212 S1_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q212sz, Polynomial.C_ofNat] <;> ring

theorem cover_212 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (1 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S1_0, Q212, S1_0_monic, S1_0_deg, S1_0_irreducible,
    Q212_monic, Q212_deg, Q212_irreducible, S1_0_add_Q212⟩

-- ---------- target (2,2,0): template T1 shift 2 ----------
noncomputable def Q220z : ℤ[X] := 1 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8 + X ^ 9
noncomputable def Q220 : (ZMod 3)[X] := Polynomial.map I3 Q220z

theorem Q220z_monic : Q220z.Monic := by
  unfold Q220z
  rw [show (1 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q220z_deg : Q220z.natDegree = 9 := by
  unfold Q220z
  compute_degree!

theorem Q220_monic : Q220.Monic := by
  unfold Q220
  exact Q220z_monic.map I3

theorem Q220_deg : Q220.natDegree = 9 := by
  unfold Q220
  rw [natDegree_map_I3 Q220z_monic, Q220z_deg]

noncomputable def Q220R0z : ℤ[X] := X
noncomputable def Q220R0 : (ZMod 3)[X] := Polynomial.map I3 Q220R0z
noncomputable def Q220R1z : ℤ[X] := X ^ 3
noncomputable def Q220R1 : (ZMod 3)[X] := Polynomial.map I3 Q220R1z
noncomputable def Q220R2z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8
noncomputable def Q220R2 : (ZMod 3)[X] := Polynomial.map I3 Q220R2z
noncomputable def Q220R3z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7
noncomputable def Q220R3 : (ZMod 3)[X] := Polynomial.map I3 Q220R3z
noncomputable def Q220R4z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q220R4 : (ZMod 3)[X] := Polynomial.map I3 Q220R4z
noncomputable def Q220R5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q220R5 : (ZMod 3)[X] := Polynomial.map I3 Q220R5z
noncomputable def Q220R6z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def Q220R6 : (ZMod 3)[X] := Polynomial.map I3 Q220R6z
noncomputable def Q220R7z : ℤ[X] := X + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q220R7 : (ZMod 3)[X] := Polynomial.map I3 Q220R7z
noncomputable def Q220R8z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q220R8 : (ZMod 3)[X] := Polynomial.map I3 Q220R8z
noncomputable def Q220R9z : ℤ[X] := X
noncomputable def Q220R9 : (ZMod 3)[X] := Polynomial.map I3 Q220R9z

noncomputable def Q220Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q220Q0 : (ZMod 3)[X] := Polynomial.map I3 Q220Q0z
noncomputable def Q220E0z : ℤ[X] := (0 : ℤ[X])

theorem Q220_step_0 :
    Q220 ∣ Q220R0 ^ 3 - Q220R1 := by
  have hZ : Q220R0z ^ 3 = Q220z * Q220Q0z + Q220R1z + 3 * Q220E0z := by
    simp only [Q220R0z, Q220z, Q220Q0z, Q220R1z, Q220E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q0, ?_⟩
  change (Polynomial.map I3 Q220R0z) ^ 3 - Polynomial.map I3 Q220R1z =
    Q220 * Polynomial.map I3 Q220Q0z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q1z : ℤ[X] := 1
noncomputable def Q220Q1 : (ZMod 3)[X] := Polynomial.map I3 Q220Q1z
noncomputable def Q220E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 8

theorem Q220_step_1 :
    Q220 ∣ Q220R1 ^ 3 - Q220R2 := by
  have hZ : Q220R1z ^ 3 = Q220z * Q220Q1z + Q220R2z + 3 * Q220E1z := by
    simp only [Q220R1z, Q220z, Q220Q1z, Q220R2z, Q220E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q1, ?_⟩
  change (Polynomial.map I3 Q220R1z) ^ 3 - Polynomial.map I3 Q220R2z =
    Q220 * Polynomial.map I3 Q220Q1z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q2z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q220Q2 : (ZMod 3)[X] := Polynomial.map I3 Q220Q2z
noncomputable def Q220E2z : ℤ[X] := 2 - X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 6 * X ^ 5 + 7 * X ^ 6 + 14 * X ^ 7 + 26 * X ^ 8 + 17 * X ^ 9 + 13 * X ^ 10 + 22 * X ^ 11 + 25 * X ^ 12 + 22 * X ^ 13 + 10 * X ^ 14 + 8 * X ^ 15 + 12 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 - X ^ 22 - X ^ 23

theorem Q220_step_2 :
    Q220 ∣ Q220R2 ^ 3 - Q220R3 := by
  have hZ : Q220R2z ^ 3 = Q220z * Q220Q2z + Q220R3z + 3 * Q220E2z := by
    simp only [Q220R2z, Q220z, Q220Q2z, Q220R3z, Q220E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q2, ?_⟩
  change (Polynomial.map I3 Q220R2z) ^ 3 - Polynomial.map I3 Q220R3z =
    Q220 * Polynomial.map I3 Q220Q2z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q220Q3 : (ZMod 3)[X] := Polynomial.map I3 Q220Q3z
noncomputable def Q220E3z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - X ^ 6 - X ^ 7 + X ^ 9 + X ^ 10 + 4 * X ^ 11 + 4 * X ^ 12 + 6 * X ^ 13 + 7 * X ^ 14 + 3 * X ^ 15 + 6 * X ^ 16 + 4 * X ^ 17 + 2 * X ^ 18 + 2 * X ^ 19 - 2 * X ^ 20 + 2 * X ^ 21

theorem Q220_step_3 :
    Q220 ∣ Q220R3 ^ 3 - Q220R4 := by
  have hZ : Q220R3z ^ 3 = Q220z * Q220Q3z + Q220R4z + 3 * Q220E3z := by
    simp only [Q220R3z, Q220z, Q220Q3z, Q220R4z, Q220E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q3, ?_⟩
  change (Polynomial.map I3 Q220R3z) ^ 3 - Polynomial.map I3 Q220R4z =
    Q220 * Polynomial.map I3 Q220Q3z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q4z : ℤ[X] := X + 2 * X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q220Q4 : (ZMod 3)[X] := Polynomial.map I3 Q220Q4z
noncomputable def Q220E4z : ℤ[X] := 2 + 7 * X + 12 * X ^ 2 + 18 * X ^ 3 + 29 * X ^ 4 + 41 * X ^ 5 + 51 * X ^ 6 + 56 * X ^ 7 + 69 * X ^ 8 + 79 * X ^ 9 + 75 * X ^ 10 + 75 * X ^ 11 + 72 * X ^ 12 + 68 * X ^ 13 + 59 * X ^ 14 + 41 * X ^ 15 + 40 * X ^ 16 + 32 * X ^ 17 + 17 * X ^ 18 + 14 * X ^ 19 + 8 * X ^ 20 + 6 * X ^ 21 + 2 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q220_step_4 :
    Q220 ∣ Q220R4 ^ 3 - Q220R5 := by
  have hZ : Q220R4z ^ 3 = Q220z * Q220Q4z + Q220R5z + 3 * Q220E4z := by
    simp only [Q220R4z, Q220z, Q220Q4z, Q220R5z, Q220E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q4, ?_⟩
  change (Polynomial.map I3 Q220R4z) ^ 3 - Polynomial.map I3 Q220R5z =
    Q220 * Polynomial.map I3 Q220Q4z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q5z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 6 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q220Q5 : (ZMod 3)[X] := Polynomial.map I3 Q220Q5z
noncomputable def Q220E5z : ℤ[X] := 2 + 7 * X + 8 * X ^ 2 + 9 * X ^ 3 + 15 * X ^ 4 + 15 * X ^ 5 + 30 * X ^ 6 + 39 * X ^ 7 + 42 * X ^ 8 + 48 * X ^ 9 + 43 * X ^ 10 + 54 * X ^ 11 + 55 * X ^ 12 + 63 * X ^ 13 + 57 * X ^ 14 + 49 * X ^ 15 + 41 * X ^ 16 + 32 * X ^ 17 + 29 * X ^ 18 + 24 * X ^ 19 + 19 * X ^ 20 + 12 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q220_step_5 :
    Q220 ∣ Q220R5 ^ 3 - Q220R6 := by
  have hZ : Q220R5z ^ 3 = Q220z * Q220Q5z + Q220R6z + 3 * Q220E5z := by
    simp only [Q220R5z, Q220z, Q220Q5z, Q220R6z, Q220E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q5, ?_⟩
  change (Polynomial.map I3 Q220R5z) ^ 3 - Polynomial.map I3 Q220R6z =
    Q220 * Polynomial.map I3 Q220Q5z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q6z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q220Q6 : (ZMod 3)[X] := Polynomial.map I3 Q220Q6z
noncomputable def Q220E6z : ℤ[X] := -X + 2 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6 + 7 * X ^ 7 + 6 * X ^ 8 + 8 * X ^ 9 + 19 * X ^ 10 + 14 * X ^ 11 + 14 * X ^ 12 + 14 * X ^ 13 + 18 * X ^ 14 + 23 * X ^ 15 + 23 * X ^ 16 + 16 * X ^ 17 + 9 * X ^ 18 + 8 * X ^ 19 + 11 * X ^ 20 + 10 * X ^ 21 + 5 * X ^ 22 + X ^ 23

theorem Q220_step_6 :
    Q220 ∣ Q220R6 ^ 3 - Q220R7 := by
  have hZ : Q220R6z ^ 3 = Q220z * Q220Q6z + Q220R7z + 3 * Q220E6z := by
    simp only [Q220R6z, Q220z, Q220Q6z, Q220R7z, Q220E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q6, ?_⟩
  change (Polynomial.map I3 Q220R6z) ^ 3 - Polynomial.map I3 Q220R7z =
    Q220 * Polynomial.map I3 Q220Q6z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 4 + X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q220Q7 : (ZMod 3)[X] := Polynomial.map I3 Q220Q7z
noncomputable def Q220E7z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 - 2 * X ^ 6 - X ^ 7 - X ^ 8 - 3 * X ^ 9 - X ^ 10 - X ^ 11 - 2 * X ^ 12 + X ^ 13 - 2 * X ^ 14 + 6 * X ^ 15 - 2 * X ^ 16 + X ^ 17 - X ^ 18 - 2 * X ^ 19 + 6 * X ^ 20 - 2 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q220_step_7 :
    Q220 ∣ Q220R7 ^ 3 - Q220R8 := by
  have hZ : Q220R7z ^ 3 = Q220z * Q220Q7z + Q220R8z + 3 * Q220E7z := by
    simp only [Q220R7z, Q220z, Q220Q7z, Q220R8z, Q220E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q7, ?_⟩
  change (Polynomial.map I3 Q220R7z) ^ 3 - Polynomial.map I3 Q220R8z =
    Q220 * Polynomial.map I3 Q220Q7z
  rw [hm]
  unfold Q220
  ring

noncomputable def Q220Q8z : ℤ[X] := 1 + 2 * X + 2 * X ^ 6 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q220Q8 : (ZMod 3)[X] := Polynomial.map I3 Q220Q8z
noncomputable def Q220E8z : ℤ[X] := 2 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 10 * X ^ 5 + 16 * X ^ 6 + 22 * X ^ 7 + 29 * X ^ 8 + 35 * X ^ 9 + 39 * X ^ 10 + 49 * X ^ 11 + 49 * X ^ 12 + 48 * X ^ 13 + 51 * X ^ 14 + 40 * X ^ 15 + 40 * X ^ 16 + 33 * X ^ 17 + 19 * X ^ 18 + 22 * X ^ 19 + 10 * X ^ 20 + 6 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q220_step_8 :
    Q220 ∣ Q220R8 ^ 3 - Q220R9 := by
  have hZ : Q220R8z ^ 3 = Q220z * Q220Q8z + Q220R9z + 3 * Q220E8z := by
    simp only [Q220R8z, Q220z, Q220Q8z, Q220R9z, Q220E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q220Q8, ?_⟩
  change (Polynomial.map I3 Q220R8z) ^ 3 - Polynomial.map I3 Q220R9z =
    Q220 * Polynomial.map I3 Q220Q8z
  rw [hm]
  unfold Q220
  ring

theorem Q220_chain_0 : Q220 ∣ X ^ (3 ^ 0) - Q220R0 := by
  have hR0 : Q220R0 = X := by
    unfold Q220R0
    simp [Q220R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q220

theorem Q220_chain_1 : Q220 ∣ X ^ (3 ^ 1) - Q220R1 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 0)
    (R := Q220R0) (R' := Q220R1) Q220_chain_0 Q220_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_2 : Q220 ∣ X ^ (3 ^ 2) - Q220R2 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 1)
    (R := Q220R1) (R' := Q220R2) Q220_chain_1 Q220_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_3 : Q220 ∣ X ^ (3 ^ 3) - Q220R3 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 2)
    (R := Q220R2) (R' := Q220R3) Q220_chain_2 Q220_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_4 : Q220 ∣ X ^ (3 ^ 4) - Q220R4 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 3)
    (R := Q220R3) (R' := Q220R4) Q220_chain_3 Q220_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_5 : Q220 ∣ X ^ (3 ^ 5) - Q220R5 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 4)
    (R := Q220R4) (R' := Q220R5) Q220_chain_4 Q220_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_6 : Q220 ∣ X ^ (3 ^ 6) - Q220R6 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 5)
    (R := Q220R5) (R' := Q220R6) Q220_chain_5 Q220_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_7 : Q220 ∣ X ^ (3 ^ 7) - Q220R7 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 6)
    (R := Q220R6) (R' := Q220R7) Q220_chain_6 Q220_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_8 : Q220 ∣ X ^ (3 ^ 8) - Q220R8 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 7)
    (R := Q220R7) (R' := Q220R8) Q220_chain_7 Q220_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_chain_9 : Q220 ∣ X ^ (3 ^ 9) - Q220R9 := by
  have h := dvd_pow_three_step (f := Q220) (n := 3 ^ 8)
    (R := Q220R8) (R' := Q220R9) Q220_chain_8 Q220_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q220_dvd_X_pow_sub_X : Q220 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q220_chain_9
  have hR : Q220R9 = X := by
    unfold Q220R9
    simp [Q220R9z]
  rw [hR] at h
  exact h

noncomputable def Q220U1z : ℤ[X] := 1
noncomputable def Q220V1z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6
noncomputable def Q220C1z : ℤ[X] := X ^ 8 + X ^ 9

theorem Q220_coprime_R1 : IsCoprime Q220 (Q220R1 - X) := by
  have hZ : Q220U1z * Q220z + Q220V1z * (Q220R1z - X) =
      1 + 3 * Q220C1z := by
    simp only [Q220U1z, Q220V1z, Q220z, Q220R1z, Q220C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q220U1z, Polynomial.map I3 Q220V1z, hm⟩

theorem Q220_coprime_1 : IsCoprime Q220 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q220_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q220R1 - X) + Q220 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q220_coprime_R1

noncomputable def Q220U3z : ℤ[X] := 1 + X + 2 * X ^ 4 + X ^ 6
noncomputable def Q220V3z : ℤ[X] := 1 + X + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def Q220C3z : ℤ[X] := X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 3 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 3 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + X ^ 15

theorem Q220_coprime_R3 : IsCoprime Q220 (Q220R3 - X) := by
  have hZ : Q220U3z * Q220z + Q220V3z * (Q220R3z - X) =
      1 + 3 * Q220C3z := by
    simp only [Q220U3z, Q220V3z, Q220z, Q220R3z, Q220C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q220U3z, Polynomial.map I3 Q220V3z, hm⟩

theorem Q220_coprime_3 : IsCoprime Q220 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q220_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q220R3 - X) + Q220 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q220_coprime_R3

theorem Q220_irreducible : Irreducible Q220 := by
  refine irreducible_of_rabin3 (f := Q220) Q220_deg (by norm_num : 0 < 9)
    Q220_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q220_coprime_1
  · norm_num at hm
  · simpa using Q220_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q220sz : ℤ[X] := 2 * X ^ 3 + 2 * X ^ 6 + X ^ 9
noncomputable def Q220Iz : ℤ[X] := 1 + X ^ 4 + X ^ 5 + X ^ 8

theorem S1_2_add_Q220 :
    S1_2 + Q220 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  have hZ : Q220z = Q220sz - S1_2z + 3 * Q220Iz := by
    unfold Q220z Q220sz S1_2z Q220Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (2 : ZMod 3) (0 : ZMod 3)]
  unfold Q220 S1_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q220sz, Polynomial.C_ofNat] <;> ring

theorem cover_220 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (0 : ZMod 3)) ^ 3 := by
  exact ⟨S1_2, Q220, S1_2_monic, S1_2_deg, S1_2_irreducible,
    Q220_monic, Q220_deg, Q220_irreducible, S1_2_add_Q220⟩

-- ---------- target (2,2,1): template T1 shift 2 ----------
noncomputable def Q221z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8 + X ^ 9
noncomputable def Q221 : (ZMod 3)[X] := Polynomial.map I3 Q221z

theorem Q221z_monic : Q221z.Monic := by
  unfold Q221z
  rw [show (2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q221z_deg : Q221z.natDegree = 9 := by
  unfold Q221z
  compute_degree!

theorem Q221_monic : Q221.Monic := by
  unfold Q221
  exact Q221z_monic.map I3

theorem Q221_deg : Q221.natDegree = 9 := by
  unfold Q221
  rw [natDegree_map_I3 Q221z_monic, Q221z_deg]

noncomputable def Q221R0z : ℤ[X] := X
noncomputable def Q221R0 : (ZMod 3)[X] := Polynomial.map I3 Q221R0z
noncomputable def Q221R1z : ℤ[X] := X ^ 3
noncomputable def Q221R1 : (ZMod 3)[X] := Polynomial.map I3 Q221R1z
noncomputable def Q221R2z : ℤ[X] := 1 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8
noncomputable def Q221R2 : (ZMod 3)[X] := Polynomial.map I3 Q221R2z
noncomputable def Q221R3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7
noncomputable def Q221R3 : (ZMod 3)[X] := Polynomial.map I3 Q221R3z
noncomputable def Q221R4z : ℤ[X] := X ^ 2 + X ^ 4 + 2 * X ^ 5
noncomputable def Q221R4 : (ZMod 3)[X] := Polynomial.map I3 Q221R4z
noncomputable def Q221R5z : ℤ[X] := X ^ 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8
noncomputable def Q221R5 : (ZMod 3)[X] := Polynomial.map I3 Q221R5z
noncomputable def Q221R6z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q221R6 : (ZMod 3)[X] := Polynomial.map I3 Q221R6z
noncomputable def Q221R7z : ℤ[X] := 2 + X + X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q221R7 : (ZMod 3)[X] := Polynomial.map I3 Q221R7z
noncomputable def Q221R8z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def Q221R8 : (ZMod 3)[X] := Polynomial.map I3 Q221R8z
noncomputable def Q221R9z : ℤ[X] := X
noncomputable def Q221R9 : (ZMod 3)[X] := Polynomial.map I3 Q221R9z

noncomputable def Q221Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q221Q0 : (ZMod 3)[X] := Polynomial.map I3 Q221Q0z
noncomputable def Q221E0z : ℤ[X] := (0 : ℤ[X])

theorem Q221_step_0 :
    Q221 ∣ Q221R0 ^ 3 - Q221R1 := by
  have hZ : Q221R0z ^ 3 = Q221z * Q221Q0z + Q221R1z + 3 * Q221E0z := by
    simp only [Q221R0z, Q221z, Q221Q0z, Q221R1z, Q221E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q0, ?_⟩
  change (Polynomial.map I3 Q221R0z) ^ 3 - Polynomial.map I3 Q221R1z =
    Q221 * Polynomial.map I3 Q221Q0z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q1z : ℤ[X] := 1
noncomputable def Q221Q1 : (ZMod 3)[X] := Polynomial.map I3 Q221Q1z
noncomputable def Q221E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 8

theorem Q221_step_1 :
    Q221 ∣ Q221R1 ^ 3 - Q221R2 := by
  have hZ : Q221R1z ^ 3 = Q221z * Q221Q1z + Q221R2z + 3 * Q221E1z := by
    simp only [Q221R1z, Q221z, Q221Q1z, Q221R2z, Q221E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q1, ?_⟩
  change (Polynomial.map I3 Q221R1z) ^ 3 - Polynomial.map I3 Q221R2z =
    Q221 * Polynomial.map I3 Q221Q1z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q2z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q221Q2 : (ZMod 3)[X] := Polynomial.map I3 Q221Q2z
noncomputable def Q221E2z : ℤ[X] := -2 * X - 2 * X ^ 2 + X ^ 4 - X ^ 5 + 2 * X ^ 6 + 5 * X ^ 7 + 11 * X ^ 8 + 8 * X ^ 9 + 8 * X ^ 10 + 17 * X ^ 11 + 20 * X ^ 12 + 17 * X ^ 13 + 10 * X ^ 14 + 8 * X ^ 15 + 11 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 - X ^ 22 - X ^ 23

theorem Q221_step_2 :
    Q221 ∣ Q221R2 ^ 3 - Q221R3 := by
  have hZ : Q221R2z ^ 3 = Q221z * Q221Q2z + Q221R3z + 3 * Q221E2z := by
    simp only [Q221R2z, Q221z, Q221Q2z, Q221R3z, Q221E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q2, ?_⟩
  change (Polynomial.map I3 Q221R2z) ^ 3 - Polynomial.map I3 Q221R3z =
    Q221 * Polynomial.map I3 Q221Q2z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12
noncomputable def Q221Q3 : (ZMod 3)[X] := Polynomial.map I3 Q221Q3z
noncomputable def Q221E3z : ℤ[X] := (-1) + 2 * X + 5 * X ^ 2 + 12 * X ^ 3 + 20 * X ^ 4 + 26 * X ^ 5 + 33 * X ^ 6 + 36 * X ^ 7 + 35 * X ^ 8 + 32 * X ^ 9 + 28 * X ^ 10 + 24 * X ^ 11 + 19 * X ^ 12 + 13 * X ^ 13 + 7 * X ^ 14 + 5 * X ^ 15 + 3 * X ^ 16 + 2 * X ^ 17 - X ^ 20

theorem Q221_step_3 :
    Q221 ∣ Q221R3 ^ 3 - Q221R4 := by
  have hZ : Q221R3z ^ 3 = Q221z * Q221Q3z + Q221R4z + 3 * Q221E3z := by
    simp only [Q221R3z, Q221z, Q221Q3z, Q221R4z, Q221E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q3, ?_⟩
  change (Polynomial.map I3 Q221R3z) ^ 3 - Polynomial.map I3 Q221R4z =
    Q221 * Polynomial.map I3 Q221Q3z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q4z : ℤ[X] := X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q221Q4 : (ZMod 3)[X] := Polynomial.map I3 Q221Q4z
noncomputable def Q221E4z : ℤ[X] := -X ^ 2 - 2 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - X ^ 7 - X ^ 8 - X ^ 10 + 3 * X ^ 11 + 3 * X ^ 12 + 2 * X ^ 14 + 2 * X ^ 15

theorem Q221_step_4 :
    Q221 ∣ Q221R4 ^ 3 - Q221R5 := by
  have hZ : Q221R4z ^ 3 = Q221z * Q221Q4z + Q221R5z + 3 * Q221E4z := by
    simp only [Q221R4z, Q221z, Q221Q4z, Q221R5z, Q221E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q4, ?_⟩
  change (Polynomial.map I3 Q221R4z) ^ 3 - Polynomial.map I3 Q221R5z =
    Q221 * Polynomial.map I3 Q221Q4z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q5z : ℤ[X] := 2 + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q221Q5 : (ZMod 3)[X] := Polynomial.map I3 Q221Q5z
noncomputable def Q221E5z : ℤ[X] := (-2) - X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - 2 * X ^ 7 - 2 * X ^ 8 - 2 * X ^ 9 + 3 * X ^ 10 + 2 * X ^ 11 + 10 * X ^ 12 + 4 * X ^ 13 + 18 * X ^ 14 + 9 * X ^ 15 + 24 * X ^ 16 + 9 * X ^ 17 + 21 * X ^ 18 + 6 * X ^ 19 + 14 * X ^ 20 + 2 * X ^ 21 + 6 * X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q221_step_5 :
    Q221 ∣ Q221R5 ^ 3 - Q221R6 := by
  have hZ : Q221R5z ^ 3 = Q221z * Q221Q5z + Q221R6z + 3 * Q221E5z := by
    simp only [Q221R5z, Q221z, Q221Q5z, Q221R6z, Q221E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q5, ?_⟩
  change (Polynomial.map I3 Q221R5z) ^ 3 - Polynomial.map I3 Q221R6z =
    Q221 * Polynomial.map I3 Q221Q5z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q6z : ℤ[X] := X + X ^ 2 + 2 * X ^ 4 + X ^ 7 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q221Q6 : (ZMod 3)[X] := Polynomial.map I3 Q221Q6z
noncomputable def Q221E6z : ℤ[X] := 2 - X + 3 * X ^ 2 + 8 * X ^ 3 + 11 * X ^ 5 + 11 * X ^ 6 + 12 * X ^ 7 + 23 * X ^ 8 + 17 * X ^ 9 + 29 * X ^ 10 + 28 * X ^ 11 + 22 * X ^ 12 + 33 * X ^ 13 + 30 * X ^ 14 + 31 * X ^ 15 + 31 * X ^ 16 + 24 * X ^ 17 + 23 * X ^ 18 + 15 * X ^ 19 + 12 * X ^ 20 + 13 * X ^ 21 + 10 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q221_step_6 :
    Q221 ∣ Q221R6 ^ 3 - Q221R7 := by
  have hZ : Q221R6z ^ 3 = Q221z * Q221Q6z + Q221R7z + 3 * Q221E6z := by
    simp only [Q221R6z, Q221z, Q221Q6z, Q221R7z, Q221E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q6, ?_⟩
  change (Polynomial.map I3 Q221R6z) ^ 3 - Polynomial.map I3 Q221R7z =
    Q221 * Polynomial.map I3 Q221Q6z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q221Q7 : (ZMod 3)[X] := Polynomial.map I3 Q221Q7z
noncomputable def Q221E7z : ℤ[X] := 1 + 2 * X + 6 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 15 * X ^ 6 + 17 * X ^ 7 + 21 * X ^ 8 + 15 * X ^ 9 + 18 * X ^ 10 + 20 * X ^ 11 + 26 * X ^ 12 + 24 * X ^ 13 + 23 * X ^ 14 + 16 * X ^ 15 + 16 * X ^ 16 + 12 * X ^ 17 + 11 * X ^ 18 + 9 * X ^ 19 + 7 * X ^ 20 + 4 * X ^ 21 + 2 * X ^ 22

theorem Q221_step_7 :
    Q221 ∣ Q221R7 ^ 3 - Q221R8 := by
  have hZ : Q221R7z ^ 3 = Q221z * Q221Q7z + Q221R8z + 3 * Q221E7z := by
    simp only [Q221R7z, Q221z, Q221Q7z, Q221R8z, Q221E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q7, ?_⟩
  change (Polynomial.map I3 Q221R7z) ^ 3 - Polynomial.map I3 Q221R8z =
    Q221 * Polynomial.map I3 Q221Q7z
  rw [hm]
  unfold Q221
  ring

noncomputable def Q221Q8z : ℤ[X] := 2 + X + X ^ 6 + X ^ 8 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12
noncomputable def Q221Q8 : (ZMod 3)[X] := Polynomial.map I3 Q221Q8z
noncomputable def Q221E8z : ℤ[X] := (-1) + X + 4 * X ^ 2 + 4 * X ^ 3 + 9 * X ^ 4 + 16 * X ^ 5 + 16 * X ^ 6 + 26 * X ^ 7 + 34 * X ^ 8 + 33 * X ^ 9 + 35 * X ^ 10 + 46 * X ^ 11 + 38 * X ^ 12 + 35 * X ^ 13 + 36 * X ^ 14 + 28 * X ^ 15 + 17 * X ^ 16 + 18 * X ^ 17 + 11 * X ^ 18 + 4 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21

theorem Q221_step_8 :
    Q221 ∣ Q221R8 ^ 3 - Q221R9 := by
  have hZ : Q221R8z ^ 3 = Q221z * Q221Q8z + Q221R9z + 3 * Q221E8z := by
    simp only [Q221R8z, Q221z, Q221Q8z, Q221R9z, Q221E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q221Q8, ?_⟩
  change (Polynomial.map I3 Q221R8z) ^ 3 - Polynomial.map I3 Q221R9z =
    Q221 * Polynomial.map I3 Q221Q8z
  rw [hm]
  unfold Q221
  ring

theorem Q221_chain_0 : Q221 ∣ X ^ (3 ^ 0) - Q221R0 := by
  have hR0 : Q221R0 = X := by
    unfold Q221R0
    simp [Q221R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q221

theorem Q221_chain_1 : Q221 ∣ X ^ (3 ^ 1) - Q221R1 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 0)
    (R := Q221R0) (R' := Q221R1) Q221_chain_0 Q221_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_2 : Q221 ∣ X ^ (3 ^ 2) - Q221R2 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 1)
    (R := Q221R1) (R' := Q221R2) Q221_chain_1 Q221_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_3 : Q221 ∣ X ^ (3 ^ 3) - Q221R3 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 2)
    (R := Q221R2) (R' := Q221R3) Q221_chain_2 Q221_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_4 : Q221 ∣ X ^ (3 ^ 4) - Q221R4 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 3)
    (R := Q221R3) (R' := Q221R4) Q221_chain_3 Q221_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_5 : Q221 ∣ X ^ (3 ^ 5) - Q221R5 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 4)
    (R := Q221R4) (R' := Q221R5) Q221_chain_4 Q221_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_6 : Q221 ∣ X ^ (3 ^ 6) - Q221R6 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 5)
    (R := Q221R5) (R' := Q221R6) Q221_chain_5 Q221_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_7 : Q221 ∣ X ^ (3 ^ 7) - Q221R7 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 6)
    (R := Q221R6) (R' := Q221R7) Q221_chain_6 Q221_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_8 : Q221 ∣ X ^ (3 ^ 8) - Q221R8 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 7)
    (R := Q221R7) (R' := Q221R8) Q221_chain_7 Q221_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_chain_9 : Q221 ∣ X ^ (3 ^ 9) - Q221R9 := by
  have h := dvd_pow_three_step (f := Q221) (n := 3 ^ 8)
    (R := Q221R8) (R' := Q221R9) Q221_chain_8 Q221_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q221_dvd_X_pow_sub_X : Q221 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q221_chain_9
  have hR : Q221R9 = X := by
    unfold Q221R9
    simp [Q221R9z]
  rw [hR] at h
  exact h

noncomputable def Q221U1z : ℤ[X] := 2
noncomputable def Q221V1z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def Q221C1z : ℤ[X] := 1 + X ^ 5 + 2 * X ^ 8 + X ^ 9

theorem Q221_coprime_R1 : IsCoprime Q221 (Q221R1 - X) := by
  have hZ : Q221U1z * Q221z + Q221V1z * (Q221R1z - X) =
      1 + 3 * Q221C1z := by
    simp only [Q221U1z, Q221V1z, Q221z, Q221R1z, Q221C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q221U1z, Polynomial.map I3 Q221V1z, hm⟩

theorem Q221_coprime_1 : IsCoprime Q221 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q221_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q221R1 - X) + Q221 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q221_coprime_R1

noncomputable def Q221U3z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 4
noncomputable def Q221V3z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6
noncomputable def Q221C3z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 5 * X ^ 8 + 4 * X ^ 9 + 3 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13

theorem Q221_coprime_R3 : IsCoprime Q221 (Q221R3 - X) := by
  have hZ : Q221U3z * Q221z + Q221V3z * (Q221R3z - X) =
      1 + 3 * Q221C3z := by
    simp only [Q221U3z, Q221V3z, Q221z, Q221R3z, Q221C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q221U3z, Polynomial.map I3 Q221V3z, hm⟩

theorem Q221_coprime_3 : IsCoprime Q221 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q221_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q221R3 - X) + Q221 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q221_coprime_R3

theorem Q221_irreducible : Irreducible Q221 := by
  refine irreducible_of_rabin3 (f := Q221) Q221_deg (by norm_num : 0 < 9)
    Q221_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q221_coprime_1
  · norm_num at hm
  · simpa using Q221_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q221sz : ℤ[X] := 1 + 2 * X ^ 3 + 2 * X ^ 6 + X ^ 9
noncomputable def Q221Iz : ℤ[X] := 1 + X ^ 4 + X ^ 5 + X ^ 8

theorem S1_2_add_Q221 :
    S1_2 + Q221 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  have hZ : Q221z = Q221sz - S1_2z + 3 * Q221Iz := by
    unfold Q221z Q221sz S1_2z Q221Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (2 : ZMod 3) (1 : ZMod 3)]
  unfold Q221 S1_2
  rw [hm]
  rw [add_sub_cancel]
  simp [Q221sz, Polynomial.C_ofNat] <;> ring

theorem cover_221 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (1 : ZMod 3)) ^ 3 := by
  exact ⟨S1_2, Q221, S1_2_monic, S1_2_deg, S1_2_irreducible,
    Q221_monic, Q221_deg, Q221_irreducible, S1_2_add_Q221⟩

-- ---------- target (2,2,2): template T2 shift 0 ----------
noncomputable def Q222z : ℤ[X] := 1 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q222 : (ZMod 3)[X] := Polynomial.map I3 Q222z

theorem Q222z_monic : Q222z.Monic := by
  unfold Q222z
  rw [show (1 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (1 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Q222z_deg : Q222z.natDegree = 9 := by
  unfold Q222z
  compute_degree!

theorem Q222_monic : Q222.Monic := by
  unfold Q222
  exact Q222z_monic.map I3

theorem Q222_deg : Q222.natDegree = 9 := by
  unfold Q222
  rw [natDegree_map_I3 Q222z_monic, Q222z_deg]

noncomputable def Q222R0z : ℤ[X] := X
noncomputable def Q222R0 : (ZMod 3)[X] := Polynomial.map I3 Q222R0z
noncomputable def Q222R1z : ℤ[X] := X ^ 3
noncomputable def Q222R1 : (ZMod 3)[X] := Polynomial.map I3 Q222R1z
noncomputable def Q222R2z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 7 + X ^ 8
noncomputable def Q222R2 : (ZMod 3)[X] := Polynomial.map I3 Q222R2z
noncomputable def Q222R3z : ℤ[X] := X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q222R3 : (ZMod 3)[X] := Polynomial.map I3 Q222R3z
noncomputable def Q222R4z : ℤ[X] := 1 + X + X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def Q222R4 : (ZMod 3)[X] := Polynomial.map I3 Q222R4z
noncomputable def Q222R5z : ℤ[X] := 2 + X + X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def Q222R5 : (ZMod 3)[X] := Polynomial.map I3 Q222R5z
noncomputable def Q222R6z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def Q222R6 : (ZMod 3)[X] := Polynomial.map I3 Q222R6z
noncomputable def Q222R7z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6
noncomputable def Q222R7 : (ZMod 3)[X] := Polynomial.map I3 Q222R7z
noncomputable def Q222R8z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 7 + 2 * X ^ 8
noncomputable def Q222R8 : (ZMod 3)[X] := Polynomial.map I3 Q222R8z
noncomputable def Q222R9z : ℤ[X] := X
noncomputable def Q222R9 : (ZMod 3)[X] := Polynomial.map I3 Q222R9z

noncomputable def Q222Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def Q222Q0 : (ZMod 3)[X] := Polynomial.map I3 Q222Q0z
noncomputable def Q222E0z : ℤ[X] := (0 : ℤ[X])

theorem Q222_step_0 :
    Q222 ∣ Q222R0 ^ 3 - Q222R1 := by
  have hZ : Q222R0z ^ 3 = Q222z * Q222Q0z + Q222R1z + 3 * Q222E0z := by
    simp only [Q222R0z, Q222z, Q222Q0z, Q222R1z, Q222E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q0, ?_⟩
  change (Polynomial.map I3 Q222R0z) ^ 3 - Polynomial.map I3 Q222R1z =
    Q222 * Polynomial.map I3 Q222Q0z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q1z : ℤ[X] := 1
noncomputable def Q222Q1 : (ZMod 3)[X] := Polynomial.map I3 Q222Q1z
noncomputable def Q222E1z : ℤ[X] := (-1) - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 7 - X ^ 8

theorem Q222_step_1 :
    Q222 ∣ Q222R1 ^ 3 - Q222R2 := by
  have hZ : Q222R1z ^ 3 = Q222z * Q222Q1z + Q222R2z + 3 * Q222E1z := by
    simp only [Q222R1z, Q222z, Q222Q1z, Q222R2z, Q222E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q1, ?_⟩
  change (Polynomial.map I3 Q222R1z) ^ 3 - Polynomial.map I3 Q222R2z =
    Q222 * Polynomial.map I3 Q222Q1z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q2z : ℤ[X] := 2 + 2 * X + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q222Q2 : (ZMod 3)[X] := Polynomial.map I3 Q222Q2z
noncomputable def Q222E2z : ℤ[X] := 2 - X + 2 * X ^ 3 + 6 * X ^ 5 + 4 * X ^ 7 + 9 * X ^ 8 + 5 * X ^ 9 + 11 * X ^ 10 + 7 * X ^ 11 + 12 * X ^ 12 + 12 * X ^ 13 + 6 * X ^ 14 + 10 * X ^ 15 + 6 * X ^ 16 + 5 * X ^ 17 + 3 * X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 - X ^ 22

theorem Q222_step_2 :
    Q222 ∣ Q222R2 ^ 3 - Q222R3 := by
  have hZ : Q222R2z ^ 3 = Q222z * Q222Q2z + Q222R3z + 3 * Q222E2z := by
    simp only [Q222R2z, Q222z, Q222Q2z, Q222R3z, Q222E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q2, ?_⟩
  change (Polynomial.map I3 Q222R2z) ^ 3 - Polynomial.map I3 Q222R3z =
    Q222 * Polynomial.map I3 Q222Q2z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q3z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 6 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q222Q3 : (ZMod 3)[X] := Polynomial.map I3 Q222Q3z
noncomputable def Q222E3z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 3 * X ^ 4 - 3 * X ^ 5 - X ^ 6 - 2 * X ^ 7 + 3 * X ^ 8 + X ^ 9 + 3 * X ^ 10 + 11 * X ^ 11 + 9 * X ^ 12 + 15 * X ^ 13 + 13 * X ^ 14 + 13 * X ^ 15 + 14 * X ^ 16 + 11 * X ^ 17 + 11 * X ^ 18 + 6 * X ^ 19 + 5 * X ^ 20 + 2 * X ^ 21 + X ^ 22

theorem Q222_step_3 :
    Q222 ∣ Q222R3 ^ 3 - Q222R4 := by
  have hZ : Q222R3z ^ 3 = Q222z * Q222Q3z + Q222R4z + 3 * Q222E3z := by
    simp only [Q222R3z, Q222z, Q222Q3z, Q222R4z, Q222E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q3, ?_⟩
  change (Polynomial.map I3 Q222R3z) ^ 3 - Polynomial.map I3 Q222R4z =
    Q222 * Polynomial.map I3 Q222Q3z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q4z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def Q222Q4 : (ZMod 3)[X] := Polynomial.map I3 Q222Q4z
noncomputable def Q222E4z : ℤ[X] := (-1) + 2 * X ^ 2 + 2 * X ^ 5 + 7 * X ^ 6 + 9 * X ^ 7 + 9 * X ^ 8 + 12 * X ^ 9 + 16 * X ^ 10 + 21 * X ^ 11 + 25 * X ^ 12 + 27 * X ^ 13 + 25 * X ^ 14 + 23 * X ^ 15 + 21 * X ^ 16 + 20 * X ^ 17 + 17 * X ^ 18 + 13 * X ^ 19 + 8 * X ^ 20 + 4 * X ^ 21 + X ^ 22

theorem Q222_step_4 :
    Q222 ∣ Q222R4 ^ 3 - Q222R5 := by
  have hZ : Q222R4z ^ 3 = Q222z * Q222Q4z + Q222R5z + 3 * Q222E4z := by
    simp only [Q222R4z, Q222z, Q222Q4z, Q222R5z, Q222E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q4, ?_⟩
  change (Polynomial.map I3 Q222R4z) ^ 3 - Polynomial.map I3 Q222R5z =
    Q222 * Polynomial.map I3 Q222Q4z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q5z : ℤ[X] := X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q222Q5 : (ZMod 3)[X] := Polynomial.map I3 Q222Q5z
noncomputable def Q222E5z : ℤ[X] := 2 + 3 * X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 7 * X ^ 6 + 2 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 11 + 4 * X ^ 12 + 4 * X ^ 13 + 9 * X ^ 14 + 9 * X ^ 16 + 4 * X ^ 17 - 4 * X ^ 18 + 4 * X ^ 19 + 2 * X ^ 21 + X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q222_step_5 :
    Q222 ∣ Q222R5 ^ 3 - Q222R6 := by
  have hZ : Q222R5z ^ 3 = Q222z * Q222Q5z + Q222R6z + 3 * Q222E5z := by
    simp only [Q222R5z, Q222z, Q222Q5z, Q222R6z, Q222E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q5, ?_⟩
  change (Polynomial.map I3 Q222R5z) ^ 3 - Polynomial.map I3 Q222R6z =
    Q222 * Polynomial.map I3 Q222Q5z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q6z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q222Q6 : (ZMod 3)[X] := Polynomial.map I3 Q222Q6z
noncomputable def Q222E6z : ℤ[X] := 2 + 7 * X + 11 * X ^ 2 + 9 * X ^ 3 + 12 * X ^ 4 + 23 * X ^ 5 + 29 * X ^ 6 + 29 * X ^ 7 + 38 * X ^ 8 + 54 * X ^ 9 + 47 * X ^ 10 + 37 * X ^ 11 + 52 * X ^ 12 + 61 * X ^ 13 + 44 * X ^ 14 + 37 * X ^ 15 + 47 * X ^ 16 + 36 * X ^ 17 + 16 * X ^ 18 + 20 * X ^ 19 + 21 * X ^ 20 + 8 * X ^ 21 + 5 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q222_step_6 :
    Q222 ∣ Q222R6 ^ 3 - Q222R7 := by
  have hZ : Q222R6z ^ 3 = Q222z * Q222Q6z + Q222R7z + 3 * Q222E6z := by
    simp only [Q222R6z, Q222z, Q222Q6z, Q222R7z, Q222E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q6, ?_⟩
  change (Polynomial.map I3 Q222R6z) ^ 3 - Polynomial.map I3 Q222R7z =
    Q222 * Polynomial.map I3 Q222Q6z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q7z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9
noncomputable def Q222Q7 : (ZMod 3)[X] := Polynomial.map I3 Q222Q7z
noncomputable def Q222E7z : ℤ[X] := (-1) + 2 * X ^ 2 + 3 * X ^ 3 + 6 * X ^ 4 + 7 * X ^ 5 + 8 * X ^ 6 + 8 * X ^ 7 + 8 * X ^ 8 + 8 * X ^ 9 + 6 * X ^ 10 + 4 * X ^ 11 + 2 * X ^ 12 + 3 * X ^ 13 + X ^ 14 - X ^ 15 - X ^ 16

theorem Q222_step_7 :
    Q222 ∣ Q222R7 ^ 3 - Q222R8 := by
  have hZ : Q222R7z ^ 3 = Q222z * Q222Q7z + Q222R8z + 3 * Q222E7z := by
    simp only [Q222R7z, Q222z, Q222Q7z, Q222R8z, Q222E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q7, ?_⟩
  change (Polynomial.map I3 Q222R7z) ^ 3 - Polynomial.map I3 Q222R8z =
    Q222 * Polynomial.map I3 Q222Q7z
  rw [hm]
  unfold Q222
  ring

noncomputable def Q222Q8z : ℤ[X] := 2 + 2 * X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def Q222Q8 : (ZMod 3)[X] := Polynomial.map I3 Q222Q8z
noncomputable def Q222E8z : ℤ[X] := 2 + 7 * X + 16 * X ^ 2 + 21 * X ^ 3 + 21 * X ^ 4 + 22 * X ^ 5 + 19 * X ^ 6 + 19 * X ^ 7 + 26 * X ^ 8 + 33 * X ^ 9 + 39 * X ^ 10 + 32 * X ^ 11 + 23 * X ^ 12 + 19 * X ^ 13 + 13 * X ^ 14 + 17 * X ^ 15 + 19 * X ^ 16 + 14 * X ^ 17 + 10 * X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21 - X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q222_step_8 :
    Q222 ∣ Q222R8 ^ 3 - Q222R9 := by
  have hZ : Q222R8z ^ 3 = Q222z * Q222Q8z + Q222R9z + 3 * Q222E8z := by
    simp only [Q222R8z, Q222z, Q222Q8z, Q222R9z, Q222E8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨Q222Q8, ?_⟩
  change (Polynomial.map I3 Q222R8z) ^ 3 - Polynomial.map I3 Q222R9z =
    Q222 * Polynomial.map I3 Q222Q8z
  rw [hm]
  unfold Q222
  ring

theorem Q222_chain_0 : Q222 ∣ X ^ (3 ^ 0) - Q222R0 := by
  have hR0 : Q222R0 = X := by
    unfold Q222R0
    simp [Q222R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q222

theorem Q222_chain_1 : Q222 ∣ X ^ (3 ^ 1) - Q222R1 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 0)
    (R := Q222R0) (R' := Q222R1) Q222_chain_0 Q222_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_2 : Q222 ∣ X ^ (3 ^ 2) - Q222R2 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 1)
    (R := Q222R1) (R' := Q222R2) Q222_chain_1 Q222_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_3 : Q222 ∣ X ^ (3 ^ 3) - Q222R3 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 2)
    (R := Q222R2) (R' := Q222R3) Q222_chain_2 Q222_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_4 : Q222 ∣ X ^ (3 ^ 4) - Q222R4 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 3)
    (R := Q222R3) (R' := Q222R4) Q222_chain_3 Q222_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_5 : Q222 ∣ X ^ (3 ^ 5) - Q222R5 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 4)
    (R := Q222R4) (R' := Q222R5) Q222_chain_4 Q222_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_6 : Q222 ∣ X ^ (3 ^ 6) - Q222R6 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 5)
    (R := Q222R5) (R' := Q222R6) Q222_chain_5 Q222_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_7 : Q222 ∣ X ^ (3 ^ 7) - Q222R7 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 6)
    (R := Q222R6) (R' := Q222R7) Q222_chain_6 Q222_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_8 : Q222 ∣ X ^ (3 ^ 8) - Q222R8 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 7)
    (R := Q222R7) (R' := Q222R8) Q222_chain_7 Q222_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_chain_9 : Q222 ∣ X ^ (3 ^ 9) - Q222R9 := by
  have h := dvd_pow_three_step (f := Q222) (n := 3 ^ 8)
    (R := Q222R8) (R' := Q222R9) Q222_chain_8 Q222_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q222_dvd_X_pow_sub_X : Q222 ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q222_chain_9
  have hR : Q222R9 = X := by
    unfold Q222R9
    simp [Q222R9z]
  rw [hR] at h
  exact h

noncomputable def Q222U1z : ℤ[X] := 1 + X ^ 2
noncomputable def Q222V1z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def Q222C1z : ℤ[X] := X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11

theorem Q222_coprime_R1 : IsCoprime Q222 (Q222R1 - X) := by
  have hZ : Q222U1z * Q222z + Q222V1z * (Q222R1z - X) =
      1 + 3 * Q222C1z := by
    simp only [Q222U1z, Q222V1z, Q222z, Q222R1z, Q222C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q222U1z, Polynomial.map I3 Q222V1z, hm⟩

theorem Q222_coprime_1 : IsCoprime Q222 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q222_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (Q222R1 - X) + Q222 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q222_coprime_R1

noncomputable def Q222U3z : ℤ[X] := 1 + X ^ 3 + X ^ 5
noncomputable def Q222V3z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def Q222C3z : ℤ[X] := X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 + 3 * X ^ 10 + 2 * X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 + X ^ 14

theorem Q222_coprime_R3 : IsCoprime Q222 (Q222R3 - X) := by
  have hZ : Q222U3z * Q222z + Q222V3z * (Q222R3z - X) =
      1 + 3 * Q222C3z := by
    simp only [Q222U3z, Q222V3z, Q222z, Q222R3z, Q222C3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 Q222U3z, Polynomial.map I3 Q222V3z, hm⟩

theorem Q222_coprime_3 : IsCoprime Q222 (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q222_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (Q222R3 - X) + Q222 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q222_coprime_R3

theorem Q222_irreducible : Irreducible Q222 := by
  refine irreducible_of_rabin3 (f := Q222) Q222_deg (by norm_num : 0 < 9)
    Q222_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q222_coprime_1
  · norm_num at hm
  · simpa using Q222_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Q222sz : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 6 + X ^ 9
noncomputable def Q222Iz : ℤ[X] := X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8

theorem S2_0_add_Q222 :
    S2_0 + Q222 = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  have hZ : Q222z = Q222sz - S2_0z + 3 * Q222Iz := by
    unfold Q222z Q222sz S2_0z Q222Iz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  rw [cube_cubic (2 : ZMod 3) (2 : ZMod 3) (2 : ZMod 3)]
  unfold Q222 S2_0
  rw [hm]
  rw [add_sub_cancel]
  simp [Q222sz, Polynomial.C_ofNat] <;> ring

theorem cover_222 :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) * X + C (2 : ZMod 3)) ^ 3 := by
  exact ⟨S2_0, Q222, S2_0_monic, S2_0_deg, S2_0_irreducible,
    Q222_monic, Q222_deg, Q222_irreducible, S2_0_add_Q222⟩

end FormalDerivativeParity
