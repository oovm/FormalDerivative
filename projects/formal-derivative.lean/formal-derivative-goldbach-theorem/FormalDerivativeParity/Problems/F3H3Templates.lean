import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import FormalDerivativeParity.Problems.F3T9Goldbach

/-!
# $h=3$ 窗口的模板族（$T_1,\dots,T_4$）

Greedy 覆盖得到的 4 个首一 8 次不可约模板：$T_1$ 已在 `F3T9Goldbach` 中证明；
本模块补证 $T_2,T_3,T_4$（Rabin 余式链 + Bézout），供 $(8,9)$ 窗口覆盖使用。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- 模板一（即 `F3T9Goldbach.P`）：$T^8+T^7-T^4+T^3-T^2+1$。 -/
noncomputable def T1 : (ZMod 3)[X] := P
theorem T1_monic : T1.Monic := P_monic
theorem T1_deg : T1.natDegree = 8 := P_deg
theorem T1_irreducible : Irreducible T1 := P_irreducible

noncomputable def T2z : ℤ[X] := 1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def T2 : (ZMod 3)[X] := Polynomial.map I3 T2z

theorem T2z_monic : T2z.Monic := by
  unfold T2z
  rw [show (1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem T2z_deg : T2z.natDegree = 8 := by
  unfold T2z
  compute_degree!

theorem T2_monic : T2.Monic := by
  unfold T2
  exact T2z_monic.map I3

theorem T2_deg : T2.natDegree = 8 := by
  unfold T2
  rw [natDegree_map_I3 T2z_monic, T2z_deg]

noncomputable def T2R0z : ℤ[X] := X
noncomputable def T2R0 : (ZMod 3)[X] := Polynomial.map I3 T2R0z
noncomputable def T2R1z : ℤ[X] := X ^ 3
noncomputable def T2R1 : (ZMod 3)[X] := Polynomial.map I3 T2R1z
noncomputable def T2R2z : ℤ[X] := 1 + 2 * X + X ^ 4 + X ^ 5 + 2 * X ^ 7
noncomputable def T2R2 : (ZMod 3)[X] := Polynomial.map I3 T2R2z
noncomputable def T2R3z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 6 + X ^ 7
noncomputable def T2R3 : (ZMod 3)[X] := Polynomial.map I3 T2R3z
noncomputable def T2R4z : ℤ[X] := 2 + X ^ 2 + X ^ 6 + X ^ 7
noncomputable def T2R4 : (ZMod 3)[X] := Polynomial.map I3 T2R4z
noncomputable def T2R5z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6
noncomputable def T2R5 : (ZMod 3)[X] := Polynomial.map I3 T2R5z
noncomputable def T2R6z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def T2R6 : (ZMod 3)[X] := Polynomial.map I3 T2R6z
noncomputable def T2R7z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def T2R7 : (ZMod 3)[X] := Polynomial.map I3 T2R7z
noncomputable def T2R8z : ℤ[X] := X
noncomputable def T2R8 : (ZMod 3)[X] := Polynomial.map I3 T2R8z

noncomputable def T2Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def T2Q0 : (ZMod 3)[X] := Polynomial.map I3 T2Q0z
noncomputable def T2E0z : ℤ[X] := (0 : ℤ[X])

theorem T2_step_0 :
    T2 ∣ T2R0 ^ 3 - T2R1 := by
  have hZ : T2R0z ^ 3 = T2z * T2Q0z + T2R1z + 3 * T2E0z := by
    simp only [T2R0z, T2z, T2Q0z, T2R1z, T2E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q0, ?_⟩
  change (Polynomial.map I3 T2R0z) ^ 3 - Polynomial.map I3 T2R1z =
    T2 * Polynomial.map I3 T2Q0z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q1z : ℤ[X] := 2 + X
noncomputable def T2Q1 : (ZMod 3)[X] := Polynomial.map I3 T2Q1z
noncomputable def T2E1z : ℤ[X] := (-1) - X - X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - 2 * X ^ 7 - X ^ 8

theorem T2_step_1 :
    T2 ∣ T2R1 ^ 3 - T2R2 := by
  have hZ : T2R1z ^ 3 = T2z * T2Q1z + T2R2z + 3 * T2E1z := by
    simp only [T2R1z, T2z, T2Q1z, T2R2z, T2E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q1, ?_⟩
  change (Polynomial.map I3 T2R1z) ^ 3 - Polynomial.map I3 T2R2z =
    T2 * Polynomial.map I3 T2Q1z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q2z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + 2 * X ^ 13
noncomputable def T2Q2 : (ZMod 3)[X] := Polynomial.map I3 T2Q2z
noncomputable def T2E2z : ℤ[X] := X + 3 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 4 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + 7 * X ^ 8 + 10 * X ^ 9 + 2 * X ^ 10 + 3 * X ^ 11 + 9 * X ^ 12 + 5 * X ^ 13 + 2 * X ^ 14 + 7 * X ^ 15 + X ^ 16 - X ^ 17 + X ^ 18 + 2 * X ^ 19 - X ^ 20 + 2 * X ^ 21

theorem T2_step_2 :
    T2 ∣ T2R2 ^ 3 - T2R3 := by
  have hZ : T2R2z ^ 3 = T2z * T2Q2z + T2R3z + 3 * T2E2z := by
    simp only [T2R2z, T2z, T2Q2z, T2R3z, T2E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q2, ?_⟩
  change (Polynomial.map I3 T2R2z) ^ 3 - Polynomial.map I3 T2R3z =
    T2 * Polynomial.map I3 T2Q2z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q3z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def T2Q3 : (ZMod 3)[X] := Polynomial.map I3 T2Q3z
noncomputable def T2E3z : ℤ[X] := (-1) + 2 * X + 4 * X ^ 2 + 8 * X ^ 3 + 12 * X ^ 4 + 12 * X ^ 5 + 11 * X ^ 6 + 12 * X ^ 7 + 10 * X ^ 8 + 13 * X ^ 9 + 13 * X ^ 10 + 10 * X ^ 11 + 7 * X ^ 12 + 6 * X ^ 13 + 4 * X ^ 14 + 3 * X ^ 15 + X ^ 16 - 2 * X ^ 17 - 3 * X ^ 18 - X ^ 19

theorem T2_step_3 :
    T2 ∣ T2R3 ^ 3 - T2R4 := by
  have hZ : T2R3z ^ 3 = T2z * T2Q3z + T2R4z + 3 * T2E3z := by
    simp only [T2R3z, T2z, T2Q3z, T2R4z, T2E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q3, ?_⟩
  change (Polynomial.map I3 T2R3z) ^ 3 - Polynomial.map I3 T2R4z =
    T2 * Polynomial.map I3 T2Q3z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def T2Q4 : (ZMod 3)[X] := Polynomial.map I3 T2Q4z
noncomputable def T2E4z : ℤ[X] := 2 - X + 3 * X ^ 2 - X ^ 3 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 - 3 * X ^ 10 - 2 * X ^ 11 + 2 * X ^ 13 + X ^ 14 - X ^ 15 - 3 * X ^ 16 - 4 * X ^ 17 - 3 * X ^ 18 - X ^ 19

theorem T2_step_4 :
    T2 ∣ T2R4 ^ 3 - T2R5 := by
  have hZ : T2R4z ^ 3 = T2z * T2Q4z + T2R5z + 3 * T2E4z := by
    simp only [T2R4z, T2z, T2Q4z, T2R5z, T2E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q4, ?_⟩
  change (Polynomial.map I3 T2R4z) ^ 3 - Polynomial.map I3 T2R5z =
    T2 * Polynomial.map I3 T2Q4z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q5z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10
noncomputable def T2Q5 : (ZMod 3)[X] := Polynomial.map I3 T2Q5z
noncomputable def T2E5z : ℤ[X] := 2 * X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 12 * X ^ 5 + 15 * X ^ 6 + 17 * X ^ 7 + 16 * X ^ 8 + 14 * X ^ 9 + 13 * X ^ 10 + 11 * X ^ 11 + 8 * X ^ 12 + 4 * X ^ 13 + X ^ 14

theorem T2_step_5 :
    T2 ∣ T2R5 ^ 3 - T2R6 := by
  have hZ : T2R5z ^ 3 = T2z * T2Q5z + T2R6z + 3 * T2E5z := by
    simp only [T2R5z, T2z, T2Q5z, T2R6z, T2E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q5, ?_⟩
  change (Polynomial.map I3 T2R5z) ^ 3 - Polynomial.map I3 T2R6z =
    T2 * Polynomial.map I3 T2Q5z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q6z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + 2 * X ^ 10
noncomputable def T2Q6 : (ZMod 3)[X] := Polynomial.map I3 T2Q6z
noncomputable def T2E6z : ℤ[X] := (-1) - X + X ^ 2 - X ^ 3 + 4 * X ^ 4 - X ^ 5 + 9 * X ^ 6 + 4 * X ^ 7 + 16 * X ^ 8 + 12 * X ^ 9 + 23 * X ^ 10 + 20 * X ^ 11 + 27 * X ^ 12 + 21 * X ^ 13 + 21 * X ^ 14 + 16 * X ^ 15 + 14 * X ^ 16 + 7 * X ^ 17 + 2 * X ^ 18

theorem T2_step_6 :
    T2 ∣ T2R6 ^ 3 - T2R7 := by
  have hZ : T2R6z ^ 3 = T2z * T2Q6z + T2R7z + 3 * T2E6z := by
    simp only [T2R6z, T2z, T2Q6z, T2R7z, T2E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q6, ?_⟩
  change (Polynomial.map I3 T2R6z) ^ 3 - Polynomial.map I3 T2R7z =
    T2 * Polynomial.map I3 T2Q6z
  rw [hm]
  unfold T2
  ring

noncomputable def T2Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 11 + X ^ 12 + 2 * X ^ 13
noncomputable def T2Q7 : (ZMod 3)[X] := Polynomial.map I3 T2Q7z
noncomputable def T2E7z : ℤ[X] := 2 + 7 * X + 12 * X ^ 2 + 18 * X ^ 3 + 29 * X ^ 4 + 40 * X ^ 5 + 49 * X ^ 6 + 63 * X ^ 7 + 75 * X ^ 8 + 78 * X ^ 9 + 83 * X ^ 10 + 83 * X ^ 11 + 78 * X ^ 12 + 68 * X ^ 13 + 60 * X ^ 14 + 48 * X ^ 15 + 33 * X ^ 16 + 24 * X ^ 17 + 14 * X ^ 18 + 8 * X ^ 19 + 3 * X ^ 20 + 2 * X ^ 21

theorem T2_step_7 :
    T2 ∣ T2R7 ^ 3 - T2R8 := by
  have hZ : T2R7z ^ 3 = T2z * T2Q7z + T2R8z + 3 * T2E7z := by
    simp only [T2R7z, T2z, T2Q7z, T2R8z, T2E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T2Q7, ?_⟩
  change (Polynomial.map I3 T2R7z) ^ 3 - Polynomial.map I3 T2R8z =
    T2 * Polynomial.map I3 T2Q7z
  rw [hm]
  unfold T2
  ring

theorem T2_chain_0 : T2 ∣ X ^ (3 ^ 0) - T2R0 := by
  have hR0 : T2R0 = X := by
    unfold T2R0
    simp [T2R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero T2

theorem T2_chain_1 : T2 ∣ X ^ (3 ^ 1) - T2R1 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 0)
    (R := T2R0) (R' := T2R1) T2_chain_0 T2_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_2 : T2 ∣ X ^ (3 ^ 2) - T2R2 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 1)
    (R := T2R1) (R' := T2R2) T2_chain_1 T2_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_3 : T2 ∣ X ^ (3 ^ 3) - T2R3 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 2)
    (R := T2R2) (R' := T2R3) T2_chain_2 T2_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_4 : T2 ∣ X ^ (3 ^ 4) - T2R4 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 3)
    (R := T2R3) (R' := T2R4) T2_chain_3 T2_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_5 : T2 ∣ X ^ (3 ^ 5) - T2R5 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 4)
    (R := T2R4) (R' := T2R5) T2_chain_4 T2_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_6 : T2 ∣ X ^ (3 ^ 6) - T2R6 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 5)
    (R := T2R5) (R' := T2R6) T2_chain_5 T2_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_7 : T2 ∣ X ^ (3 ^ 7) - T2R7 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 6)
    (R := T2R6) (R' := T2R7) T2_chain_6 T2_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_chain_8 : T2 ∣ X ^ (3 ^ 8) - T2R8 := by
  have h := dvd_pow_three_step (f := T2) (n := 3 ^ 7)
    (R := T2R7) (R' := T2R8) T2_chain_7 T2_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T2_dvd_X_pow_sub_X : T2 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := T2_chain_8
  have hR : T2R8 = X := by
    unfold T2R8
    simp [T2R8z]
  rw [hR] at h
  exact h

noncomputable def T2U1z : ℤ[X] := 1 + X ^ 2
noncomputable def T2V1z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def T2C1z : ℤ[X] := X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10

theorem T2_coprime_R1 : IsCoprime T2 (T2R1 - X) := by
  have hZ : T2U1z * T2z + T2V1z * (T2R1z - X) =
      1 + 3 * T2C1z := by
    simp only [T2U1z, T2V1z, T2z, T2R1z, T2C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T2U1z, Polynomial.map I3 T2V1z, hm⟩

theorem T2_coprime_1 : IsCoprime T2 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := T2_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (T2R1 - X) + T2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T2_coprime_R1

noncomputable def T2U2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5
noncomputable def T2V2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def T2C2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 7 * X ^ 7 + 7 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 3 * X ^ 11 + X ^ 12 + X ^ 13

theorem T2_coprime_R2 : IsCoprime T2 (T2R2 - X) := by
  have hZ : T2U2z * T2z + T2V2z * (T2R2z - X) =
      1 + 3 * T2C2z := by
    simp only [T2U2z, T2V2z, T2z, T2R2z, T2C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T2U2z, Polynomial.map I3 T2V2z, hm⟩

theorem T2_coprime_2 : IsCoprime T2 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := T2_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (T2R2 - X) + T2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T2_coprime_R2

noncomputable def T2U4z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5
noncomputable def T2V4z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6
noncomputable def T2C4z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 3 * X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem T2_coprime_R4 : IsCoprime T2 (T2R4 - X) := by
  have hZ : T2U4z * T2z + T2V4z * (T2R4z - X) =
      1 + 3 * T2C4z := by
    simp only [T2U4z, T2V4z, T2z, T2R4z, T2C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T2U4z, Polynomial.map I3 T2V4z, hm⟩

theorem T2_coprime_4 : IsCoprime T2 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := T2_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (T2R4 - X) + T2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T2_coprime_R4

theorem T2_irreducible : Irreducible T2 := by
  refine irreducible_of_rabin3 (f := T2) T2_deg (by norm_num : 0 < 8)
    T2_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using T2_coprime_1
  · simpa using T2_coprime_2
  · norm_num at hm
  · simpa using T2_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def T3z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8
noncomputable def T3 : (ZMod 3)[X] := Polynomial.map I3 T3z

theorem T3z_monic : T3z.Monic := by
  unfold T3z
  rw [show (1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem T3z_deg : T3z.natDegree = 8 := by
  unfold T3z
  compute_degree!

theorem T3_monic : T3.Monic := by
  unfold T3
  exact T3z_monic.map I3

theorem T3_deg : T3.natDegree = 8 := by
  unfold T3
  rw [natDegree_map_I3 T3z_monic, T3z_deg]

noncomputable def T3R0z : ℤ[X] := X
noncomputable def T3R0 : (ZMod 3)[X] := Polynomial.map I3 T3R0z
noncomputable def T3R1z : ℤ[X] := X ^ 3
noncomputable def T3R1 : (ZMod 3)[X] := Polynomial.map I3 T3R1z
noncomputable def T3R2z : ℤ[X] := 2 * X + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def T3R2 : (ZMod 3)[X] := Polynomial.map I3 T3R2z
noncomputable def T3R3z : ℤ[X] := 1 + X + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def T3R3 : (ZMod 3)[X] := Polynomial.map I3 T3R3z
noncomputable def T3R4z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 7
noncomputable def T3R4 : (ZMod 3)[X] := Polynomial.map I3 T3R4z
noncomputable def T3R5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 5
noncomputable def T3R5 : (ZMod 3)[X] := Polynomial.map I3 T3R5z
noncomputable def T3R6z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def T3R6 : (ZMod 3)[X] := Polynomial.map I3 T3R6z
noncomputable def T3R7z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 7
noncomputable def T3R7 : (ZMod 3)[X] := Polynomial.map I3 T3R7z
noncomputable def T3R8z : ℤ[X] := X
noncomputable def T3R8 : (ZMod 3)[X] := Polynomial.map I3 T3R8z

noncomputable def T3Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def T3Q0 : (ZMod 3)[X] := Polynomial.map I3 T3Q0z
noncomputable def T3E0z : ℤ[X] := (0 : ℤ[X])

theorem T3_step_0 :
    T3 ∣ T3R0 ^ 3 - T3R1 := by
  have hZ : T3R0z ^ 3 = T3z * T3Q0z + T3R1z + 3 * T3E0z := by
    simp only [T3R0z, T3z, T3Q0z, T3R1z, T3E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q0, ?_⟩
  change (Polynomial.map I3 T3R0z) ^ 3 - Polynomial.map I3 T3R1z =
    T3 * Polynomial.map I3 T3Q0z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q1z : ℤ[X] := X
noncomputable def T3Q1 : (ZMod 3)[X] := Polynomial.map I3 T3Q1z
noncomputable def T3E1z : ℤ[X] := -X - X ^ 4 - X ^ 5 - X ^ 6

theorem T3_step_1 :
    T3 ∣ T3R1 ^ 3 - T3R2 := by
  have hZ : T3R1z ^ 3 = T3z * T3Q1z + T3R2z + 3 * T3E1z := by
    simp only [T3R1z, T3z, T3Q1z, T3R2z, T3E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q1, ?_⟩
  change (Polynomial.map I3 T3R1z) ^ 3 - Polynomial.map I3 T3R2z =
    T3 * Polynomial.map I3 T3Q1z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q2z : ℤ[X] := 2 + 2 * X + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 10
noncomputable def T3Q2 : (ZMod 3)[X] := Polynomial.map I3 T3Q2z
noncomputable def T3E2z : ℤ[X] := (-1) - X + 2 * X ^ 3 - 3 * X ^ 4 - 4 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 8 * X ^ 11 + 5 * X ^ 12 + 5 * X ^ 13 + 5 * X ^ 14 + 3 * X ^ 15 + 3 * X ^ 16 + X ^ 17

theorem T3_step_2 :
    T3 ∣ T3R2 ^ 3 - T3R3 := by
  have hZ : T3R2z ^ 3 = T3z * T3Q2z + T3R3z + 3 * T3E2z := by
    simp only [T3R2z, T3z, T3Q2z, T3R3z, T3E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q2, ?_⟩
  change (Polynomial.map I3 T3R2z) ^ 3 - Polynomial.map I3 T3R3z =
    T3 * Polynomial.map I3 T3Q2z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q3z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 10
noncomputable def T3Q3 : (ZMod 3)[X] := Polynomial.map I3 T3Q3z
noncomputable def T3E3z : ℤ[X] := X - X ^ 3 + 4 * X ^ 5 + 5 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 9 * X ^ 9 + 13 * X ^ 10 + 11 * X ^ 11 + 7 * X ^ 12 + 8 * X ^ 13 + 11 * X ^ 14 + 10 * X ^ 15 + 6 * X ^ 16 + 2 * X ^ 17

theorem T3_step_3 :
    T3 ∣ T3R3 ^ 3 - T3R4 := by
  have hZ : T3R3z ^ 3 = T3z * T3Q3z + T3R4z + 3 * T3E3z := by
    simp only [T3R3z, T3z, T3Q3z, T3R4z, T3E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q3, ?_⟩
  change (Polynomial.map I3 T3R3z) ^ 3 - Polynomial.map I3 T3R4z =
    T3 * Polynomial.map I3 T3Q3z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q4z : ℤ[X] := 2 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 13
noncomputable def T3Q4 : (ZMod 3)[X] := Polynomial.map I3 T3Q4z
noncomputable def T3E4z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 - 2 * X ^ 6 + 3 * X ^ 8 + 8 * X ^ 9 + 9 * X ^ 10 + 6 * X ^ 11 + 4 * X ^ 12 + 5 * X ^ 13 + 6 * X ^ 14 + 3 * X ^ 15 + X ^ 17 + X ^ 18

theorem T3_step_4 :
    T3 ∣ T3R4 ^ 3 - T3R5 := by
  have hZ : T3R4z ^ 3 = T3z * T3Q4z + T3R5z + 3 * T3E4z := by
    simp only [T3R4z, T3z, T3Q4z, T3R5z, T3E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q4, ?_⟩
  change (Polynomial.map I3 T3R4z) ^ 3 - Polynomial.map I3 T3R5z =
    T3 * Polynomial.map I3 T3Q4z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q5z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7
noncomputable def T3Q5 : (ZMod 3)[X] := Polynomial.map I3 T3Q5z
noncomputable def T3E5z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 9 * X ^ 3 + 10 * X ^ 4 + 6 * X ^ 5 + 4 * X ^ 6 + 5 * X ^ 7 + 6 * X ^ 8 + 3 * X ^ 9 + X ^ 11 + X ^ 12

theorem T3_step_5 :
    T3 ∣ T3R5 ^ 3 - T3R6 := by
  have hZ : T3R5z ^ 3 = T3z * T3Q5z + T3R6z + 3 * T3E5z := by
    simp only [T3R5z, T3z, T3Q5z, T3R6z, T3E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q5, ?_⟩
  change (Polynomial.map I3 T3R5z) ^ 3 - Polynomial.map I3 T3R6z =
    T3 * Polynomial.map I3 T3Q5z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q6z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 13
noncomputable def T3Q6 : (ZMod 3)[X] := Polynomial.map I3 T3Q6z
noncomputable def T3E6z : ℤ[X] := 2 + 7 * X + 11 * X ^ 2 + 18 * X ^ 3 + 21 * X ^ 4 + 20 * X ^ 5 + 26 * X ^ 6 + 28 * X ^ 7 + 30 * X ^ 8 + 30 * X ^ 9 + 26 * X ^ 10 + 22 * X ^ 11 + 17 * X ^ 12 + 15 * X ^ 13 + 11 * X ^ 14 + 9 * X ^ 15 + 5 * X ^ 16 + 3 * X ^ 17 + X ^ 18 + 2 * X ^ 19 + X ^ 20

theorem T3_step_6 :
    T3 ∣ T3R6 ^ 3 - T3R7 := by
  have hZ : T3R6z ^ 3 = T3z * T3Q6z + T3R7z + 3 * T3E6z := by
    simp only [T3R6z, T3z, T3Q6z, T3R7z, T3E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q6, ?_⟩
  change (Polynomial.map I3 T3R6z) ^ 3 - Polynomial.map I3 T3R7z =
    T3 * Polynomial.map I3 T3Q6z
  rw [hm]
  unfold T3
  ring

noncomputable def T3Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 13
noncomputable def T3Q7 : (ZMod 3)[X] := Polynomial.map I3 T3Q7z
noncomputable def T3E7z : ℤ[X] := 2 + 3 * X + 10 * X ^ 2 + 11 * X ^ 3 + 12 * X ^ 4 + 14 * X ^ 5 + 10 * X ^ 6 + 16 * X ^ 7 + 11 * X ^ 8 + 13 * X ^ 9 + 11 * X ^ 10 + 4 * X ^ 11 + 7 * X ^ 12 + X ^ 13 + 4 * X ^ 14 + 2 * X ^ 15 + X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19

theorem T3_step_7 :
    T3 ∣ T3R7 ^ 3 - T3R8 := by
  have hZ : T3R7z ^ 3 = T3z * T3Q7z + T3R8z + 3 * T3E7z := by
    simp only [T3R7z, T3z, T3Q7z, T3R8z, T3E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T3Q7, ?_⟩
  change (Polynomial.map I3 T3R7z) ^ 3 - Polynomial.map I3 T3R8z =
    T3 * Polynomial.map I3 T3Q7z
  rw [hm]
  unfold T3
  ring

theorem T3_chain_0 : T3 ∣ X ^ (3 ^ 0) - T3R0 := by
  have hR0 : T3R0 = X := by
    unfold T3R0
    simp [T3R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero T3

theorem T3_chain_1 : T3 ∣ X ^ (3 ^ 1) - T3R1 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 0)
    (R := T3R0) (R' := T3R1) T3_chain_0 T3_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_2 : T3 ∣ X ^ (3 ^ 2) - T3R2 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 1)
    (R := T3R1) (R' := T3R2) T3_chain_1 T3_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_3 : T3 ∣ X ^ (3 ^ 3) - T3R3 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 2)
    (R := T3R2) (R' := T3R3) T3_chain_2 T3_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_4 : T3 ∣ X ^ (3 ^ 4) - T3R4 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 3)
    (R := T3R3) (R' := T3R4) T3_chain_3 T3_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_5 : T3 ∣ X ^ (3 ^ 5) - T3R5 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 4)
    (R := T3R4) (R' := T3R5) T3_chain_4 T3_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_6 : T3 ∣ X ^ (3 ^ 6) - T3R6 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 5)
    (R := T3R5) (R' := T3R6) T3_chain_5 T3_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_7 : T3 ∣ X ^ (3 ^ 7) - T3R7 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 6)
    (R := T3R6) (R' := T3R7) T3_chain_6 T3_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_chain_8 : T3 ∣ X ^ (3 ^ 8) - T3R8 := by
  have h := dvd_pow_three_step (f := T3) (n := 3 ^ 7)
    (R := T3R7) (R' := T3R8) T3_chain_7 T3_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T3_dvd_X_pow_sub_X : T3 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := T3_chain_8
  have hR : T3R8 = X := by
    unfold T3R8
    simp [T3R8z]
  rw [hR] at h
  exact h

noncomputable def T3U1z : ℤ[X] := 1
noncomputable def T3V1z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5
noncomputable def T3C1z : ℤ[X] := X ^ 5 + X ^ 8

theorem T3_coprime_R1 : IsCoprime T3 (T3R1 - X) := by
  have hZ : T3U1z * T3z + T3V1z * (T3R1z - X) =
      1 + 3 * T3C1z := by
    simp only [T3U1z, T3V1z, T3z, T3R1z, T3C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T3U1z, Polynomial.map I3 T3V1z, hm⟩

theorem T3_coprime_1 : IsCoprime T3 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := T3_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (T3R1 - X) + T3 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T3_coprime_R1

noncomputable def T3U2z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5
noncomputable def T3V2z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def T3C2z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + 4 * X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13

theorem T3_coprime_R2 : IsCoprime T3 (T3R2 - X) := by
  have hZ : T3U2z * T3z + T3V2z * (T3R2z - X) =
      1 + 3 * T3C2z := by
    simp only [T3U2z, T3V2z, T3z, T3R2z, T3C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T3U2z, Polynomial.map I3 T3V2z, hm⟩

theorem T3_coprime_2 : IsCoprime T3 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := T3_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (T3R2 - X) + T3 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T3_coprime_R2

noncomputable def T3U4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def T3V4z : ℤ[X] := 2 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def T3C4z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 5 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 3 * X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14

theorem T3_coprime_R4 : IsCoprime T3 (T3R4 - X) := by
  have hZ : T3U4z * T3z + T3V4z * (T3R4z - X) =
      1 + 3 * T3C4z := by
    simp only [T3U4z, T3V4z, T3z, T3R4z, T3C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T3U4z, Polynomial.map I3 T3V4z, hm⟩

theorem T3_coprime_4 : IsCoprime T3 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := T3_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (T3R4 - X) + T3 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T3_coprime_R4

theorem T3_irreducible : Irreducible T3 := by
  refine irreducible_of_rabin3 (f := T3) T3_deg (by norm_num : 0 < 8)
    T3_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using T3_coprime_1
  · simpa using T3_coprime_2
  · norm_num at hm
  · simpa using T3_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def T4z : ℤ[X] := 2 + 2 * X ^ 6 + X ^ 8
noncomputable def T4 : (ZMod 3)[X] := Polynomial.map I3 T4z

theorem T4z_monic : T4z.Monic := by
  unfold T4z
  rw [show (2 + 2 * X ^ 6 + X ^ 8 : ℤ[X]) = X ^ 8 + (2 + 2 * X ^ 6) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem T4z_deg : T4z.natDegree = 8 := by
  unfold T4z
  compute_degree!

theorem T4_monic : T4.Monic := by
  unfold T4
  exact T4z_monic.map I3

theorem T4_deg : T4.natDegree = 8 := by
  unfold T4
  rw [natDegree_map_I3 T4z_monic, T4z_deg]

noncomputable def T4R0z : ℤ[X] := X
noncomputable def T4R0 : (ZMod 3)[X] := Polynomial.map I3 T4R0z
noncomputable def T4R1z : ℤ[X] := X ^ 3
noncomputable def T4R1 : (ZMod 3)[X] := Polynomial.map I3 T4R1z
noncomputable def T4R2z : ℤ[X] := X + X ^ 7
noncomputable def T4R2 : (ZMod 3)[X] := Polynomial.map I3 T4R2z
noncomputable def T4R3z : ℤ[X] := X + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7
noncomputable def T4R3 : (ZMod 3)[X] := Polynomial.map I3 T4R3z
noncomputable def T4R4z : ℤ[X] := 2 * X
noncomputable def T4R4 : (ZMod 3)[X] := Polynomial.map I3 T4R4z
noncomputable def T4R5z : ℤ[X] := 2 * X ^ 3
noncomputable def T4R5 : (ZMod 3)[X] := Polynomial.map I3 T4R5z
noncomputable def T4R6z : ℤ[X] := 2 * X + 2 * X ^ 7
noncomputable def T4R6 : (ZMod 3)[X] := Polynomial.map I3 T4R6z
noncomputable def T4R7z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def T4R7 : (ZMod 3)[X] := Polynomial.map I3 T4R7z
noncomputable def T4R8z : ℤ[X] := X
noncomputable def T4R8 : (ZMod 3)[X] := Polynomial.map I3 T4R8z

noncomputable def T4Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def T4Q0 : (ZMod 3)[X] := Polynomial.map I3 T4Q0z
noncomputable def T4E0z : ℤ[X] := (0 : ℤ[X])

theorem T4_step_0 :
    T4 ∣ T4R0 ^ 3 - T4R1 := by
  have hZ : T4R0z ^ 3 = T4z * T4Q0z + T4R1z + 3 * T4E0z := by
    simp only [T4R0z, T4z, T4Q0z, T4R1z, T4E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q0, ?_⟩
  change (Polynomial.map I3 T4R0z) ^ 3 - Polynomial.map I3 T4R1z =
    T4 * Polynomial.map I3 T4Q0z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q1z : ℤ[X] := X
noncomputable def T4Q1 : (ZMod 3)[X] := Polynomial.map I3 T4Q1z
noncomputable def T4E1z : ℤ[X] := -X - X ^ 7

theorem T4_step_1 :
    T4 ∣ T4R1 ^ 3 - T4R2 := by
  have hZ : T4R1z ^ 3 = T4z * T4Q1z + T4R2z + 3 * T4E1z := by
    simp only [T4R1z, T4z, T4Q1z, T4R2z, T4E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q1, ?_⟩
  change (Polynomial.map I3 T4R1z) ^ 3 - Polynomial.map I3 T4R2z =
    T4 * Polynomial.map I3 T4Q1z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q2z : ℤ[X] := X + 2 * X ^ 5 + X ^ 7 + X ^ 9 + X ^ 11 + X ^ 13
noncomputable def T4Q2 : (ZMod 3)[X] := Polynomial.map I3 T4Q2z
noncomputable def T4E2z : ℤ[X] := -X - 2 * X ^ 5 - 2 * X ^ 7 - 2 * X ^ 11 - 2 * X ^ 13 - X ^ 17 - X ^ 19

theorem T4_step_2 :
    T4 ∣ T4R2 ^ 3 - T4R3 := by
  have hZ : T4R2z ^ 3 = T4z * T4Q2z + T4R3z + 3 * T4E2z := by
    simp only [T4R2z, T4z, T4Q2z, T4R3z, T4E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q2, ?_⟩
  change (Polynomial.map I3 T4R2z) ^ 3 - Polynomial.map I3 T4R3z =
    T4 * Polynomial.map I3 T4Q2z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q3z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 13
noncomputable def T4Q3 : (ZMod 3)[X] := Polynomial.map I3 T4Q3z
noncomputable def T4E3z : ℤ[X] := -2 * X - X ^ 3 + X ^ 5 + X ^ 7 + 3 * X ^ 9 + 8 * X ^ 11 + 12 * X ^ 13 + 13 * X ^ 15 + 10 * X ^ 17 + 6 * X ^ 19 + 2 * X ^ 21

theorem T4_step_3 :
    T4 ∣ T4R3 ^ 3 - T4R4 := by
  have hZ : T4R3z ^ 3 = T4z * T4Q3z + T4R4z + 3 * T4E3z := by
    simp only [T4R3z, T4z, T4Q3z, T4R4z, T4E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q3, ?_⟩
  change (Polynomial.map I3 T4R3z) ^ 3 - Polynomial.map I3 T4R4z =
    T4 * Polynomial.map I3 T4Q3z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q4z : ℤ[X] := (0 : ℤ[X])
noncomputable def T4Q4 : (ZMod 3)[X] := Polynomial.map I3 T4Q4z
noncomputable def T4E4z : ℤ[X] := 2 * X ^ 3

theorem T4_step_4 :
    T4 ∣ T4R4 ^ 3 - T4R5 := by
  have hZ : T4R4z ^ 3 = T4z * T4Q4z + T4R5z + 3 * T4E4z := by
    simp only [T4R4z, T4z, T4Q4z, T4R5z, T4E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q4, ?_⟩
  change (Polynomial.map I3 T4R4z) ^ 3 - Polynomial.map I3 T4R5z =
    T4 * Polynomial.map I3 T4Q4z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q5z : ℤ[X] := 2 * X
noncomputable def T4Q5 : (ZMod 3)[X] := Polynomial.map I3 T4Q5z
noncomputable def T4E5z : ℤ[X] := -2 * X - 2 * X ^ 7 + 2 * X ^ 9

theorem T4_step_5 :
    T4 ∣ T4R5 ^ 3 - T4R6 := by
  have hZ : T4R5z ^ 3 = T4z * T4Q5z + T4R6z + 3 * T4E5z := by
    simp only [T4R5z, T4z, T4Q5z, T4R6z, T4E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q5, ?_⟩
  change (Polynomial.map I3 T4R5z) ^ 3 - Polynomial.map I3 T4R6z =
    T4 * Polynomial.map I3 T4Q5z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q6z : ℤ[X] := 2 * X + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 13
noncomputable def T4Q6 : (ZMod 3)[X] := Polynomial.map I3 T4Q6z
noncomputable def T4E6z : ℤ[X] := -2 * X + 2 * X ^ 3 - X ^ 5 - 3 * X ^ 7 + 6 * X ^ 9 - 2 * X ^ 11 - 3 * X ^ 13 + 6 * X ^ 15 - 2 * X ^ 17 - 2 * X ^ 19 + 2 * X ^ 21

theorem T4_step_6 :
    T4 ∣ T4R6 ^ 3 - T4R7 := by
  have hZ : T4R6z ^ 3 = T4z * T4Q6z + T4R7z + 3 * T4E6z := by
    simp only [T4R6z, T4z, T4Q6z, T4R7z, T4E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q6, ?_⟩
  change (Polynomial.map I3 T4R6z) ^ 3 - Polynomial.map I3 T4R7z =
    T4 * Polynomial.map I3 T4Q6z
  rw [hm]
  unfold T4
  ring

noncomputable def T4Q7z : ℤ[X] := X + X ^ 3 + 2 * X ^ 7 + X ^ 9 + X ^ 11 + X ^ 13
noncomputable def T4Q7 : (ZMod 3)[X] := Polynomial.map I3 T4Q7z
noncomputable def T4E7z : ℤ[X] := -X + 2 * X ^ 3 + 8 * X ^ 5 + 10 * X ^ 7 + 13 * X ^ 9 + 13 * X ^ 11 + 8 * X ^ 13 + 5 * X ^ 15 + 2 * X ^ 17

theorem T4_step_7 :
    T4 ∣ T4R7 ^ 3 - T4R8 := by
  have hZ : T4R7z ^ 3 = T4z * T4Q7z + T4R8z + 3 * T4E7z := by
    simp only [T4R7z, T4z, T4Q7z, T4R8z, T4E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨T4Q7, ?_⟩
  change (Polynomial.map I3 T4R7z) ^ 3 - Polynomial.map I3 T4R8z =
    T4 * Polynomial.map I3 T4Q7z
  rw [hm]
  unfold T4
  ring

theorem T4_chain_0 : T4 ∣ X ^ (3 ^ 0) - T4R0 := by
  have hR0 : T4R0 = X := by
    unfold T4R0
    simp [T4R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero T4

theorem T4_chain_1 : T4 ∣ X ^ (3 ^ 1) - T4R1 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 0)
    (R := T4R0) (R' := T4R1) T4_chain_0 T4_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_2 : T4 ∣ X ^ (3 ^ 2) - T4R2 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 1)
    (R := T4R1) (R' := T4R2) T4_chain_1 T4_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_3 : T4 ∣ X ^ (3 ^ 3) - T4R3 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 2)
    (R := T4R2) (R' := T4R3) T4_chain_2 T4_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_4 : T4 ∣ X ^ (3 ^ 4) - T4R4 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 3)
    (R := T4R3) (R' := T4R4) T4_chain_3 T4_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_5 : T4 ∣ X ^ (3 ^ 5) - T4R5 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 4)
    (R := T4R4) (R' := T4R5) T4_chain_4 T4_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_6 : T4 ∣ X ^ (3 ^ 6) - T4R6 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 5)
    (R := T4R5) (R' := T4R6) T4_chain_5 T4_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_7 : T4 ∣ X ^ (3 ^ 7) - T4R7 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 6)
    (R := T4R6) (R' := T4R7) T4_chain_6 T4_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_chain_8 : T4 ∣ X ^ (3 ^ 8) - T4R8 := by
  have h := dvd_pow_three_step (f := T4) (n := 3 ^ 7)
    (R := T4R7) (R' := T4R8) T4_chain_7 T4_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem T4_dvd_X_pow_sub_X : T4 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := T4_chain_8
  have hR : T4R8 = X := by
    unfold T4R8
    simp [T4R8z]
  rw [hR] at h
  exact h

noncomputable def T4U1z : ℤ[X] := 2
noncomputable def T4V1z : ℤ[X] := X ^ 5
noncomputable def T4C1z : ℤ[X] := 1 + X ^ 6 + X ^ 8

theorem T4_coprime_R1 : IsCoprime T4 (T4R1 - X) := by
  have hZ : T4U1z * T4z + T4V1z * (T4R1z - X) =
      1 + 3 * T4C1z := by
    simp only [T4U1z, T4V1z, T4z, T4R1z, T4C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T4U1z, Polynomial.map I3 T4V1z, hm⟩

theorem T4_coprime_1 : IsCoprime T4 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := T4_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (T4R1 - X) + T4 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T4_coprime_R1

noncomputable def T4U2z : ℤ[X] := 2 + X ^ 6
noncomputable def T4V2z : ℤ[X] := X + X ^ 5 + 2 * X ^ 7
noncomputable def T4C2z : ℤ[X] := 1 + 2 * X ^ 6 + X ^ 8 + X ^ 12 + X ^ 14

theorem T4_coprime_R2 : IsCoprime T4 (T4R2 - X) := by
  have hZ : T4U2z * T4z + T4V2z * (T4R2z - X) =
      1 + 3 * T4C2z := by
    simp only [T4U2z, T4V2z, T4z, T4R2z, T4C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T4U2z, Polynomial.map I3 T4V2z, hm⟩

theorem T4_coprime_2 : IsCoprime T4 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := T4_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (T4R2 - X) + T4 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T4_coprime_R2

noncomputable def T4U4z : ℤ[X] := 2
noncomputable def T4V4z : ℤ[X] := 2 * X ^ 5 + X ^ 7
noncomputable def T4C4z : ℤ[X] := 1 + 2 * X ^ 6 + X ^ 8

theorem T4_coprime_R4 : IsCoprime T4 (T4R4 - X) := by
  have hZ : T4U4z * T4z + T4V4z * (T4R4z - X) =
      1 + 3 * T4C4z := by
    simp only [T4U4z, T4V4z, T4z, T4R4z, T4C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 T4U4z, Polynomial.map I3 T4V4z, hm⟩

theorem T4_coprime_4 : IsCoprime T4 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := T4_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (T4R4 - X) + T4 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact T4_coprime_R4

theorem T4_irreducible : Irreducible T4 := by
  refine irreducible_of_rabin3 (f := T4) T4_deg (by norm_num : 0 < 8)
    T4_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using T4_coprime_1
  · simpa using T4_coprime_2
  · norm_num at hm
  · simpa using T4_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

end FormalDerivativeParity
