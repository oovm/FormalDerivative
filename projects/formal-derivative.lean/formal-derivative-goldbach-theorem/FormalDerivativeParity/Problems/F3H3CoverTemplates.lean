import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import FormalDerivativeParity.Problems.F3H3Templates

/-!
# $(8,9)$ 窗口：模板平移的不可约证书

模板 $T_i$ 的 8 个平移（覆盖 27 个目标所需）的 Rabin 余式链与 Bézout 证书。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- 特征三立方恒等式：$(T^3+aT^2+bT+c)^3=T^9+aT^6+bT^3+c$。 -/
theorem cube_cubic (a b c : ZMod 3) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c : (ZMod 3)[X]) ^ 3 =
      X ^ 9 + C a * X ^ 6 + C b * X ^ 3 + C c := by
  have ha : ∀ x : ZMod 3, x ^ 3 = x := by decide
  have h : (X ^ 3 + C a * X ^ 2 + C b * X + C c : (ZMod 3)[X]) =
      (X ^ 3 + C a * X ^ 2) + (C b * X + C c) := by ring
  rw [h, add_pow_char, add_pow_char, add_pow_char]
  simp only [mul_pow, pow_mul, Nat.reduceMul]
  rw [← C_pow, ← C_pow, ← C_pow]
  simp only [ha]
  ring

noncomputable def S1_0z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def S1_0 : (ZMod 3)[X] := Polynomial.map I3 S1_0z

theorem S1_0z_monic : S1_0z.Monic := by
  unfold S1_0z
  rw [show (1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S1_0z_deg : S1_0z.natDegree = 8 := by
  unfold S1_0z
  compute_degree!

theorem S1_0_monic : S1_0.Monic := by
  unfold S1_0
  exact S1_0z_monic.map I3

theorem S1_0_deg : S1_0.natDegree = 8 := by
  unfold S1_0
  rw [natDegree_map_I3 S1_0z_monic, S1_0z_deg]

noncomputable def S1_0R0z : ℤ[X] := X
noncomputable def S1_0R0 : (ZMod 3)[X] := Polynomial.map I3 S1_0R0z
noncomputable def S1_0R1z : ℤ[X] := X ^ 3
noncomputable def S1_0R1 : (ZMod 3)[X] := Polynomial.map I3 S1_0R1z
noncomputable def S1_0R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7
noncomputable def S1_0R2 : (ZMod 3)[X] := Polynomial.map I3 S1_0R2z
noncomputable def S1_0R3z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7
noncomputable def S1_0R3 : (ZMod 3)[X] := Polynomial.map I3 S1_0R3z
noncomputable def S1_0R4z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 6
noncomputable def S1_0R4 : (ZMod 3)[X] := Polynomial.map I3 S1_0R4z
noncomputable def S1_0R5z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7
noncomputable def S1_0R5 : (ZMod 3)[X] := Polynomial.map I3 S1_0R5z
noncomputable def S1_0R6z : ℤ[X] := 1 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def S1_0R6 : (ZMod 3)[X] := Polynomial.map I3 S1_0R6z
noncomputable def S1_0R7z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 7
noncomputable def S1_0R7 : (ZMod 3)[X] := Polynomial.map I3 S1_0R7z
noncomputable def S1_0R8z : ℤ[X] := X
noncomputable def S1_0R8 : (ZMod 3)[X] := Polynomial.map I3 S1_0R8z

noncomputable def S1_0Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S1_0Q0 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q0z
noncomputable def S1_0E0z : ℤ[X] := (0 : ℤ[X])

theorem S1_0_step_0 :
    S1_0 ∣ S1_0R0 ^ 3 - S1_0R1 := by
  have hZ : S1_0R0z ^ 3 = S1_0z * S1_0Q0z + S1_0R1z + 3 * S1_0E0z := by
    simp only [S1_0R0z, S1_0z, S1_0Q0z, S1_0R1z, S1_0E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q0, ?_⟩
  change (Polynomial.map I3 S1_0R0z) ^ 3 - Polynomial.map I3 S1_0R1z =
    S1_0 * Polynomial.map I3 S1_0Q0z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q1z : ℤ[X] := 2 + X
noncomputable def S1_0Q1 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q1z
noncomputable def S1_0E1z : ℤ[X] := (-1) - X - 2 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - X ^ 5 - X ^ 7 - X ^ 8

theorem S1_0_step_1 :
    S1_0 ∣ S1_0R1 ^ 3 - S1_0R2 := by
  have hZ : S1_0R1z ^ 3 = S1_0z * S1_0Q1z + S1_0R2z + 3 * S1_0E1z := by
    simp only [S1_0R1z, S1_0z, S1_0Q1z, S1_0R2z, S1_0E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q1, ?_⟩
  change (Polynomial.map I3 S1_0R1z) ^ 3 - Polynomial.map I3 S1_0R2z =
    S1_0 * Polynomial.map I3 S1_0Q1z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q2z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def S1_0Q2 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q2z
noncomputable def S1_0E2z : ℤ[X] := (-1) + 2 * X + 4 * X ^ 2 + 11 * X ^ 3 + 19 * X ^ 4 + 27 * X ^ 5 + 32 * X ^ 6 + 32 * X ^ 7 + 33 * X ^ 8 + 31 * X ^ 9 + 27 * X ^ 10 + 21 * X ^ 11 + 15 * X ^ 12 + 11 * X ^ 13 + 6 * X ^ 14 + 4 * X ^ 15 + X ^ 16 + X ^ 17 - X ^ 20

theorem S1_0_step_2 :
    S1_0 ∣ S1_0R2 ^ 3 - S1_0R3 := by
  have hZ : S1_0R2z ^ 3 = S1_0z * S1_0Q2z + S1_0R3z + 3 * S1_0E2z := by
    simp only [S1_0R2z, S1_0z, S1_0Q2z, S1_0R3z, S1_0E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q2, ?_⟩
  change (Polynomial.map I3 S1_0R2z) ^ 3 - Polynomial.map I3 S1_0R3z =
    S1_0 * Polynomial.map I3 S1_0Q2z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q3z : ℤ[X] := X + X ^ 2 + X ^ 6 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def S1_0Q3 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q3z
noncomputable def S1_0E3z : ℤ[X] := 2 - X + 7 * X ^ 2 + 3 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6 + 8 * X ^ 7 + 9 * X ^ 8 + 11 * X ^ 9 + 7 * X ^ 10 + 7 * X ^ 11 + 6 * X ^ 12 + 3 * X ^ 13 + 2 * X ^ 14 + 3 * X ^ 15 + 2 * X ^ 16

theorem S1_0_step_3 :
    S1_0 ∣ S1_0R3 ^ 3 - S1_0R4 := by
  have hZ : S1_0R3z ^ 3 = S1_0z * S1_0Q3z + S1_0R4z + 3 * S1_0E3z := by
    simp only [S1_0R3z, S1_0z, S1_0Q3z, S1_0R4z, S1_0E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q3, ?_⟩
  change (Polynomial.map I3 S1_0R3z) ^ 3 - Polynomial.map I3 S1_0R4z =
    S1_0 * Polynomial.map I3 S1_0Q3z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10
noncomputable def S1_0Q4 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q4z
noncomputable def S1_0E4z : ℤ[X] := 2 + 7 * X + 14 * X ^ 2 + 20 * X ^ 3 + 20 * X ^ 4 + 17 * X ^ 5 + 17 * X ^ 6 + 19 * X ^ 7 + 22 * X ^ 8 + 21 * X ^ 9 + 12 * X ^ 10 + 5 * X ^ 11 + 6 * X ^ 12 + 6 * X ^ 13 + 6 * X ^ 14 + 3 * X ^ 15 - X ^ 16 - X ^ 17 + 2 * X ^ 18

theorem S1_0_step_4 :
    S1_0 ∣ S1_0R4 ^ 3 - S1_0R5 := by
  have hZ : S1_0R4z ^ 3 = S1_0z * S1_0Q4z + S1_0R5z + 3 * S1_0E4z := by
    simp only [S1_0R4z, S1_0z, S1_0Q4z, S1_0R5z, S1_0E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q4, ?_⟩
  change (Polynomial.map I3 S1_0R4z) ^ 3 - Polynomial.map I3 S1_0R5z =
    S1_0 * Polynomial.map I3 S1_0Q4z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q5z : ℤ[X] := X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def S1_0Q5 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q5z
noncomputable def S1_0E5z : ℤ[X] := X + 3 * X ^ 2 + 6 * X ^ 3 + 11 * X ^ 4 + 17 * X ^ 5 + 23 * X ^ 6 + 29 * X ^ 7 + 33 * X ^ 8 + 35 * X ^ 9 + 35 * X ^ 10 + 30 * X ^ 11 + 26 * X ^ 12 + 21 * X ^ 13 + 15 * X ^ 14 + 9 * X ^ 15 + 6 * X ^ 16 + 5 * X ^ 17 + 2 * X ^ 18

theorem S1_0_step_5 :
    S1_0 ∣ S1_0R5 ^ 3 - S1_0R6 := by
  have hZ : S1_0R5z ^ 3 = S1_0z * S1_0Q5z + S1_0R6z + 3 * S1_0E5z := by
    simp only [S1_0R5z, S1_0z, S1_0Q5z, S1_0R6z, S1_0E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q5, ?_⟩
  change (Polynomial.map I3 S1_0R5z) ^ 3 - Polynomial.map I3 S1_0R6z =
    S1_0 * Polynomial.map I3 S1_0Q5z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q6z : ℤ[X] := 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13
noncomputable def S1_0Q6 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q6z
noncomputable def S1_0E6z : ℤ[X] := -X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 9 + 3 * X ^ 10 + 5 * X ^ 11 + 7 * X ^ 12 + 5 * X ^ 13 + 5 * X ^ 14 + 3 * X ^ 15 + 8 * X ^ 16 + 12 * X ^ 17 + 14 * X ^ 18 + 11 * X ^ 19 + 7 * X ^ 20 + 2 * X ^ 21

theorem S1_0_step_6 :
    S1_0 ∣ S1_0R6 ^ 3 - S1_0R7 := by
  have hZ : S1_0R6z ^ 3 = S1_0z * S1_0Q6z + S1_0R7z + 3 * S1_0E6z := by
    simp only [S1_0R6z, S1_0z, S1_0Q6z, S1_0R7z, S1_0E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q6, ?_⟩
  change (Polynomial.map I3 S1_0R6z) ^ 3 - Polynomial.map I3 S1_0R7z =
    S1_0 * Polynomial.map I3 S1_0Q6z
  rw [hm]
  unfold S1_0
  ring

noncomputable def S1_0Q7z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def S1_0Q7 : (ZMod 3)[X] := Polynomial.map I3 S1_0Q7z
noncomputable def S1_0E7z : ℤ[X] := -X + X ^ 4 + 2 * X ^ 5 + 7 * X ^ 6 + 10 * X ^ 7 + 11 * X ^ 8 + 13 * X ^ 9 + 17 * X ^ 10 + 17 * X ^ 11 + 13 * X ^ 12 + 10 * X ^ 13 + 9 * X ^ 14 + 5 * X ^ 15 + 2 * X ^ 16 + X ^ 17 + X ^ 18 - X ^ 20

theorem S1_0_step_7 :
    S1_0 ∣ S1_0R7 ^ 3 - S1_0R8 := by
  have hZ : S1_0R7z ^ 3 = S1_0z * S1_0Q7z + S1_0R8z + 3 * S1_0E7z := by
    simp only [S1_0R7z, S1_0z, S1_0Q7z, S1_0R8z, S1_0E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_0Q7, ?_⟩
  change (Polynomial.map I3 S1_0R7z) ^ 3 - Polynomial.map I3 S1_0R8z =
    S1_0 * Polynomial.map I3 S1_0Q7z
  rw [hm]
  unfold S1_0
  ring

theorem S1_0_chain_0 : S1_0 ∣ X ^ (3 ^ 0) - S1_0R0 := by
  have hR0 : S1_0R0 = X := by
    unfold S1_0R0
    simp [S1_0R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S1_0

theorem S1_0_chain_1 : S1_0 ∣ X ^ (3 ^ 1) - S1_0R1 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 0)
    (R := S1_0R0) (R' := S1_0R1) S1_0_chain_0 S1_0_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_2 : S1_0 ∣ X ^ (3 ^ 2) - S1_0R2 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 1)
    (R := S1_0R1) (R' := S1_0R2) S1_0_chain_1 S1_0_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_3 : S1_0 ∣ X ^ (3 ^ 3) - S1_0R3 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 2)
    (R := S1_0R2) (R' := S1_0R3) S1_0_chain_2 S1_0_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_4 : S1_0 ∣ X ^ (3 ^ 4) - S1_0R4 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 3)
    (R := S1_0R3) (R' := S1_0R4) S1_0_chain_3 S1_0_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_5 : S1_0 ∣ X ^ (3 ^ 5) - S1_0R5 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 4)
    (R := S1_0R4) (R' := S1_0R5) S1_0_chain_4 S1_0_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_6 : S1_0 ∣ X ^ (3 ^ 6) - S1_0R6 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 5)
    (R := S1_0R5) (R' := S1_0R6) S1_0_chain_5 S1_0_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_7 : S1_0 ∣ X ^ (3 ^ 7) - S1_0R7 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 6)
    (R := S1_0R6) (R' := S1_0R7) S1_0_chain_6 S1_0_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_chain_8 : S1_0 ∣ X ^ (3 ^ 8) - S1_0R8 := by
  have h := dvd_pow_three_step (f := S1_0) (n := 3 ^ 7)
    (R := S1_0R7) (R' := S1_0R8) S1_0_chain_7 S1_0_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_0_dvd_X_pow_sub_X : S1_0 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S1_0_chain_8
  have hR : S1_0R8 = X := by
    unfold S1_0R8
    simp [S1_0R8z]
  rw [hR] at h
  exact h

noncomputable def S1_0U1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2
noncomputable def S1_0V1z : ℤ[X] := 2 + X + X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def S1_0C1z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 8 + 2 * X ^ 9 + X ^ 10

theorem S1_0_coprime_R1 : IsCoprime S1_0 (S1_0R1 - X) := by
  have hZ : S1_0U1z * S1_0z + S1_0V1z * (S1_0R1z - X) =
      1 + 3 * S1_0C1z := by
    simp only [S1_0U1z, S1_0V1z, S1_0z, S1_0R1z, S1_0C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_0U1z, Polynomial.map I3 S1_0V1z, hm⟩

theorem S1_0_coprime_1 : IsCoprime S1_0 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S1_0_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S1_0R1 - X) + S1_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_0_coprime_R1

noncomputable def S1_0U2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + X ^ 5
noncomputable def S1_0V2z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def S1_0C2z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 + 3 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13

theorem S1_0_coprime_R2 : IsCoprime S1_0 (S1_0R2 - X) := by
  have hZ : S1_0U2z * S1_0z + S1_0V2z * (S1_0R2z - X) =
      1 + 3 * S1_0C2z := by
    simp only [S1_0U2z, S1_0V2z, S1_0z, S1_0R2z, S1_0C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_0U2z, Polynomial.map I3 S1_0V2z, hm⟩

theorem S1_0_coprime_2 : IsCoprime S1_0 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S1_0_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S1_0R2 - X) + S1_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_0_coprime_R2

noncomputable def S1_0U4z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5
noncomputable def S1_0V4z : ℤ[X] := 2 + X + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def S1_0C4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 4 * X ^ 8 + 3 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem S1_0_coprime_R4 : IsCoprime S1_0 (S1_0R4 - X) := by
  have hZ : S1_0U4z * S1_0z + S1_0V4z * (S1_0R4z - X) =
      1 + 3 * S1_0C4z := by
    simp only [S1_0U4z, S1_0V4z, S1_0z, S1_0R4z, S1_0C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_0U4z, Polynomial.map I3 S1_0V4z, hm⟩

theorem S1_0_coprime_4 : IsCoprime S1_0 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S1_0_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S1_0R4 - X) + S1_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_0_coprime_R4

theorem S1_0_irreducible : Irreducible S1_0 := by
  refine irreducible_of_rabin3 (f := S1_0) S1_0_deg (by norm_num : 0 < 8)
    S1_0_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S1_0_coprime_1
  · simpa using S1_0_coprime_2
  · norm_num at hm
  · simpa using S1_0_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S1_1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8
noncomputable def S1_1 : (ZMod 3)[X] := Polynomial.map I3 S1_1z

theorem S1_1z_monic : S1_1z.Monic := by
  unfold S1_1z
  rw [show (1 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + 2 * X + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S1_1z_deg : S1_1z.natDegree = 8 := by
  unfold S1_1z
  compute_degree!

theorem S1_1_monic : S1_1.Monic := by
  unfold S1_1
  exact S1_1z_monic.map I3

theorem S1_1_deg : S1_1.natDegree = 8 := by
  unfold S1_1
  rw [natDegree_map_I3 S1_1z_monic, S1_1z_deg]

noncomputable def S1_1R0z : ℤ[X] := X
noncomputable def S1_1R0 : (ZMod 3)[X] := Polynomial.map I3 S1_1R0z
noncomputable def S1_1R1z : ℤ[X] := X ^ 3
noncomputable def S1_1R1 : (ZMod 3)[X] := Polynomial.map I3 S1_1R1z
noncomputable def S1_1R2z : ℤ[X] := 2 + X ^ 2 + X ^ 3 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def S1_1R2 : (ZMod 3)[X] := Polynomial.map I3 S1_1R2z
noncomputable def S1_1R3z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7
noncomputable def S1_1R3 : (ZMod 3)[X] := Polynomial.map I3 S1_1R3z
noncomputable def S1_1R4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 6
noncomputable def S1_1R4 : (ZMod 3)[X] := Polynomial.map I3 S1_1R4z
noncomputable def S1_1R5z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 7
noncomputable def S1_1R5 : (ZMod 3)[X] := Polynomial.map I3 S1_1R5z
noncomputable def S1_1R6z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 7
noncomputable def S1_1R6 : (ZMod 3)[X] := Polynomial.map I3 S1_1R6z
noncomputable def S1_1R7z : ℤ[X] := 1 + 2 * X + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def S1_1R7 : (ZMod 3)[X] := Polynomial.map I3 S1_1R7z
noncomputable def S1_1R8z : ℤ[X] := X
noncomputable def S1_1R8 : (ZMod 3)[X] := Polynomial.map I3 S1_1R8z

noncomputable def S1_1Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S1_1Q0 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q0z
noncomputable def S1_1E0z : ℤ[X] := (0 : ℤ[X])

theorem S1_1_step_0 :
    S1_1 ∣ S1_1R0 ^ 3 - S1_1R1 := by
  have hZ : S1_1R0z ^ 3 = S1_1z * S1_1Q0z + S1_1R1z + 3 * S1_1E0z := by
    simp only [S1_1R0z, S1_1z, S1_1Q0z, S1_1R1z, S1_1E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q0, ?_⟩
  change (Polynomial.map I3 S1_1R0z) ^ 3 - Polynomial.map I3 S1_1R1z =
    S1_1 * Polynomial.map I3 S1_1Q0z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q1z : ℤ[X] := 1 + X
noncomputable def S1_1Q1 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q1z
noncomputable def S1_1E1z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 - X ^ 8

theorem S1_1_step_1 :
    S1_1 ∣ S1_1R1 ^ 3 - S1_1R2 := by
  have hZ : S1_1R1z ^ 3 = S1_1z * S1_1Q1z + S1_1R2z + 3 * S1_1E1z := by
    simp only [S1_1R1z, S1_1z, S1_1Q1z, S1_1R2z, S1_1E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q1, ?_⟩
  change (Polynomial.map I3 S1_1R1z) ^ 3 - Polynomial.map I3 S1_1R2z =
    S1_1 * Polynomial.map I3 S1_1Q1z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q2z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13
noncomputable def S1_1Q2 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q2z
noncomputable def S1_1E2z : ℤ[X] := 2 - X + 2 * X ^ 2 + X ^ 3 - X ^ 4 + 5 * X ^ 5 + 7 * X ^ 6 + 5 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + 9 * X ^ 11 + 14 * X ^ 12 + 10 * X ^ 13 + 9 * X ^ 14 + 7 * X ^ 15 + 5 * X ^ 16 + 4 * X ^ 17 + 5 * X ^ 18 + 4 * X ^ 19 + X ^ 20

theorem S1_1_step_2 :
    S1_1 ∣ S1_1R2 ^ 3 - S1_1R3 := by
  have hZ : S1_1R2z ^ 3 = S1_1z * S1_1Q2z + S1_1R3z + 3 * S1_1E2z := by
    simp only [S1_1R2z, S1_1z, S1_1Q2z, S1_1R3z, S1_1E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q2, ?_⟩
  change (Polynomial.map I3 S1_1R2z) ^ 3 - Polynomial.map I3 S1_1R3z =
    S1_1 * Polynomial.map I3 S1_1Q2z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q3z : ℤ[X] := 2 * X + 2 * X ^ 4 + X ^ 6 + X ^ 9 + X ^ 11 + X ^ 12 + X ^ 13
noncomputable def S1_1Q3 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q3z
noncomputable def S1_1E3z : ℤ[X] := -X + X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 6 * X ^ 6 + 5 * X ^ 7 + 5 * X ^ 8 + 6 * X ^ 9 + 4 * X ^ 10 + 5 * X ^ 11 + 2 * X ^ 12 + 3 * X ^ 13 + X ^ 14 - X ^ 19 - X ^ 20

theorem S1_1_step_3 :
    S1_1 ∣ S1_1R3 ^ 3 - S1_1R4 := by
  have hZ : S1_1R3z ^ 3 = S1_1z * S1_1Q3z + S1_1R4z + 3 * S1_1E3z := by
    simp only [S1_1R3z, S1_1z, S1_1Q3z, S1_1R4z, S1_1E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q3, ?_⟩
  change (Polynomial.map I3 S1_1R3z) ^ 3 - Polynomial.map I3 S1_1R4z =
    S1_1 * Polynomial.map I3 S1_1Q3z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + 2 * X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10
noncomputable def S1_1Q4 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q4z
noncomputable def S1_1E4z : ℤ[X] := -X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 7 * X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 - 4 * X ^ 11 + 2 * X ^ 12 + 6 * X ^ 14 - 2 * X ^ 15 - 2 * X ^ 16 - 2 * X ^ 17 + 2 * X ^ 18

theorem S1_1_step_4 :
    S1_1 ∣ S1_1R4 ^ 3 - S1_1R5 := by
  have hZ : S1_1R4z ^ 3 = S1_1z * S1_1Q4z + S1_1R5z + 3 * S1_1E4z := by
    simp only [S1_1R4z, S1_1z, S1_1Q4z, S1_1R5z, S1_1E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q4, ?_⟩
  change (Polynomial.map I3 S1_1R4z) ^ 3 - Polynomial.map I3 S1_1R5z =
    S1_1 * Polynomial.map I3 S1_1Q4z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q5z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 + X ^ 9 + X ^ 11 + X ^ 12 + X ^ 13
noncomputable def S1_1Q5 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q5z
noncomputable def S1_1E5z : ℤ[X] := (-1) - X - 2 * X ^ 2 + 5 * X ^ 4 + 5 * X ^ 5 - 4 * X ^ 7 - 2 * X ^ 8 + X ^ 9 + 5 * X ^ 10 + 2 * X ^ 11 - 2 * X ^ 12 - 2 * X ^ 13 - 2 * X ^ 14 + X ^ 15 - X ^ 17 - X ^ 18 - X ^ 19 - X ^ 20

theorem S1_1_step_5 :
    S1_1 ∣ S1_1R5 ^ 3 - S1_1R6 := by
  have hZ : S1_1R5z ^ 3 = S1_1z * S1_1Q5z + S1_1R6z + 3 * S1_1E5z := by
    simp only [S1_1R5z, S1_1z, S1_1Q5z, S1_1R6z, S1_1E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q5, ?_⟩
  change (Polynomial.map I3 S1_1R5z) ^ 3 - Polynomial.map I3 S1_1R6z =
    S1_1 * Polynomial.map I3 S1_1Q5z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q6z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 5 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13
noncomputable def S1_1Q6 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q6z
noncomputable def S1_1E6z : ℤ[X] := 2 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + 10 * X ^ 4 + X ^ 5 + 8 * X ^ 6 + 14 * X ^ 7 + 3 * X ^ 8 + 21 * X ^ 9 + X ^ 10 + 19 * X ^ 11 + 6 * X ^ 12 + 6 * X ^ 13 + 13 * X ^ 14 + 8 * X ^ 16 + 2 * X ^ 18 + 2 * X ^ 19 - 2 * X ^ 20 + 2 * X ^ 21

theorem S1_1_step_6 :
    S1_1 ∣ S1_1R6 ^ 3 - S1_1R7 := by
  have hZ : S1_1R6z ^ 3 = S1_1z * S1_1Q6z + S1_1R7z + 3 * S1_1E6z := by
    simp only [S1_1R6z, S1_1z, S1_1Q6z, S1_1R7z, S1_1E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q6, ?_⟩
  change (Polynomial.map I3 S1_1R6z) ^ 3 - Polynomial.map I3 S1_1R7z =
    S1_1 * Polynomial.map I3 S1_1Q6z
  rw [hm]
  unfold S1_1
  ring

noncomputable def S1_1Q7z : ℤ[X] := 1 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13
noncomputable def S1_1Q7 : (ZMod 3)[X] := Polynomial.map I3 S1_1Q7z
noncomputable def S1_1E7z : ℤ[X] := X + 4 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 5 + 9 * X ^ 6 + 10 * X ^ 7 + 10 * X ^ 8 + 5 * X ^ 9 + 7 * X ^ 10 + 11 * X ^ 11 + 15 * X ^ 12 + 13 * X ^ 13 + 9 * X ^ 14 + 4 * X ^ 15 + 6 * X ^ 16 + 7 * X ^ 17 + 6 * X ^ 18 + 4 * X ^ 19 + X ^ 20

theorem S1_1_step_7 :
    S1_1 ∣ S1_1R7 ^ 3 - S1_1R8 := by
  have hZ : S1_1R7z ^ 3 = S1_1z * S1_1Q7z + S1_1R8z + 3 * S1_1E7z := by
    simp only [S1_1R7z, S1_1z, S1_1Q7z, S1_1R8z, S1_1E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_1Q7, ?_⟩
  change (Polynomial.map I3 S1_1R7z) ^ 3 - Polynomial.map I3 S1_1R8z =
    S1_1 * Polynomial.map I3 S1_1Q7z
  rw [hm]
  unfold S1_1
  ring

theorem S1_1_chain_0 : S1_1 ∣ X ^ (3 ^ 0) - S1_1R0 := by
  have hR0 : S1_1R0 = X := by
    unfold S1_1R0
    simp [S1_1R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S1_1

theorem S1_1_chain_1 : S1_1 ∣ X ^ (3 ^ 1) - S1_1R1 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 0)
    (R := S1_1R0) (R' := S1_1R1) S1_1_chain_0 S1_1_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_2 : S1_1 ∣ X ^ (3 ^ 2) - S1_1R2 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 1)
    (R := S1_1R1) (R' := S1_1R2) S1_1_chain_1 S1_1_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_3 : S1_1 ∣ X ^ (3 ^ 3) - S1_1R3 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 2)
    (R := S1_1R2) (R' := S1_1R3) S1_1_chain_2 S1_1_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_4 : S1_1 ∣ X ^ (3 ^ 4) - S1_1R4 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 3)
    (R := S1_1R3) (R' := S1_1R4) S1_1_chain_3 S1_1_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_5 : S1_1 ∣ X ^ (3 ^ 5) - S1_1R5 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 4)
    (R := S1_1R4) (R' := S1_1R5) S1_1_chain_4 S1_1_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_6 : S1_1 ∣ X ^ (3 ^ 6) - S1_1R6 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 5)
    (R := S1_1R5) (R' := S1_1R6) S1_1_chain_5 S1_1_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_7 : S1_1 ∣ X ^ (3 ^ 7) - S1_1R7 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 6)
    (R := S1_1R6) (R' := S1_1R7) S1_1_chain_6 S1_1_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_chain_8 : S1_1 ∣ X ^ (3 ^ 8) - S1_1R8 := by
  have h := dvd_pow_three_step (f := S1_1) (n := 3 ^ 7)
    (R := S1_1R7) (R' := S1_1R8) S1_1_chain_7 S1_1_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_1_dvd_X_pow_sub_X : S1_1 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S1_1_chain_8
  have hR : S1_1R8 = X := by
    unfold S1_1R8
    simp [S1_1R8z]
  rw [hR] at h
  exact h

noncomputable def S1_1U1z : ℤ[X] := 1 + X + 2 * X ^ 2
noncomputable def S1_1V1z : ℤ[X] := X + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def S1_1C1z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10

theorem S1_1_coprime_R1 : IsCoprime S1_1 (S1_1R1 - X) := by
  have hZ : S1_1U1z * S1_1z + S1_1V1z * (S1_1R1z - X) =
      1 + 3 * S1_1C1z := by
    simp only [S1_1U1z, S1_1V1z, S1_1z, S1_1R1z, S1_1C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_1U1z, Polynomial.map I3 S1_1V1z, hm⟩

theorem S1_1_coprime_1 : IsCoprime S1_1 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S1_1_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S1_1R1 - X) + S1_1 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_1_coprime_R1

noncomputable def S1_1U2z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5
noncomputable def S1_1V2z : ℤ[X] := 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def S1_1C2z : ℤ[X] := X + X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6 + 3 * X ^ 7 + 4 * X ^ 8 + 3 * X ^ 9 + 4 * X ^ 10 + 4 * X ^ 11 + 3 * X ^ 12 + X ^ 13

theorem S1_1_coprime_R2 : IsCoprime S1_1 (S1_1R2 - X) := by
  have hZ : S1_1U2z * S1_1z + S1_1V2z * (S1_1R2z - X) =
      1 + 3 * S1_1C2z := by
    simp only [S1_1U2z, S1_1V2z, S1_1z, S1_1R2z, S1_1C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_1U2z, Polynomial.map I3 S1_1V2z, hm⟩

theorem S1_1_coprime_2 : IsCoprime S1_1 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S1_1_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S1_1R2 - X) + S1_1 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_1_coprime_R2

noncomputable def S1_1U4z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 4 + X ^ 5
noncomputable def S1_1V4z : ℤ[X] := X ^ 2 + 2 * X ^ 5 + X ^ 6 + X ^ 7
noncomputable def S1_1C4z : ℤ[X] := X + X ^ 2 + X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 + 4 * X ^ 7 + 4 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem S1_1_coprime_R4 : IsCoprime S1_1 (S1_1R4 - X) := by
  have hZ : S1_1U4z * S1_1z + S1_1V4z * (S1_1R4z - X) =
      1 + 3 * S1_1C4z := by
    simp only [S1_1U4z, S1_1V4z, S1_1z, S1_1R4z, S1_1C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_1U4z, Polynomial.map I3 S1_1V4z, hm⟩

theorem S1_1_coprime_4 : IsCoprime S1_1 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S1_1_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S1_1R4 - X) + S1_1 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_1_coprime_R4

theorem S1_1_irreducible : Irreducible S1_1 := by
  refine irreducible_of_rabin3 (f := S1_1) S1_1_deg (by norm_num : 0 < 8)
    S1_1_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S1_1_coprime_1
  · simpa using S1_1_coprime_2
  · norm_num at hm
  · simpa using S1_1_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S1_2z : ℤ[X] := 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def S1_2 : (ZMod 3)[X] := Polynomial.map I3 S1_2z

theorem S1_2z_monic : S1_2z.Monic := by
  unfold S1_2z
  rw [show (2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 8 : ℤ[X]) = X ^ 8 + (2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S1_2z_deg : S1_2z.natDegree = 8 := by
  unfold S1_2z
  compute_degree!

theorem S1_2_monic : S1_2.Monic := by
  unfold S1_2
  exact S1_2z_monic.map I3

theorem S1_2_deg : S1_2.natDegree = 8 := by
  unfold S1_2
  rw [natDegree_map_I3 S1_2z_monic, S1_2z_deg]

noncomputable def S1_2R0z : ℤ[X] := X
noncomputable def S1_2R0 : (ZMod 3)[X] := Polynomial.map I3 S1_2R0z
noncomputable def S1_2R1z : ℤ[X] := X ^ 3
noncomputable def S1_2R1 : (ZMod 3)[X] := Polynomial.map I3 S1_2R1z
noncomputable def S1_2R2z : ℤ[X] := X + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def S1_2R2 : (ZMod 3)[X] := Polynomial.map I3 S1_2R2z
noncomputable def S1_2R3z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7
noncomputable def S1_2R3 : (ZMod 3)[X] := Polynomial.map I3 S1_2R3z
noncomputable def S1_2R4z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 6
noncomputable def S1_2R4 : (ZMod 3)[X] := Polynomial.map I3 S1_2R4z
noncomputable def S1_2R5z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 6 + X ^ 7
noncomputable def S1_2R5 : (ZMod 3)[X] := Polynomial.map I3 S1_2R5z
noncomputable def S1_2R6z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def S1_2R6 : (ZMod 3)[X] := Polynomial.map I3 S1_2R6z
noncomputable def S1_2R7z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def S1_2R7 : (ZMod 3)[X] := Polynomial.map I3 S1_2R7z
noncomputable def S1_2R8z : ℤ[X] := X
noncomputable def S1_2R8 : (ZMod 3)[X] := Polynomial.map I3 S1_2R8z

noncomputable def S1_2Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S1_2Q0 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q0z
noncomputable def S1_2E0z : ℤ[X] := (0 : ℤ[X])

theorem S1_2_step_0 :
    S1_2 ∣ S1_2R0 ^ 3 - S1_2R1 := by
  have hZ : S1_2R0z ^ 3 = S1_2z * S1_2Q0z + S1_2R1z + 3 * S1_2E0z := by
    simp only [S1_2R0z, S1_2z, S1_2Q0z, S1_2R1z, S1_2E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q0, ?_⟩
  change (Polynomial.map I3 S1_2R0z) ^ 3 - Polynomial.map I3 S1_2R1z =
    S1_2 * Polynomial.map I3 S1_2Q0z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q1z : ℤ[X] := X
noncomputable def S1_2Q1 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q1z
noncomputable def S1_2E1z : ℤ[X] := -X - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7

theorem S1_2_step_1 :
    S1_2 ∣ S1_2R1 ^ 3 - S1_2R2 := by
  have hZ : S1_2R1z ^ 3 = S1_2z * S1_2Q1z + S1_2R2z + 3 * S1_2E1z := by
    simp only [S1_2R1z, S1_2z, S1_2Q1z, S1_2R2z, S1_2E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q1, ?_⟩
  change (Polynomial.map I3 S1_2R1z) ^ 3 - Polynomial.map I3 S1_2R2z =
    S1_2 * Polynomial.map I3 S1_2Q1z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q2z : ℤ[X] := 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 13
noncomputable def S1_2Q2 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q2z
noncomputable def S1_2E2z : ℤ[X] := -2 * X - 2 * X ^ 2 - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - 3 * X ^ 6 - 3 * X ^ 7 - 3 * X ^ 8 + X ^ 9 + 2 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + 3 * X ^ 14 + 6 * X ^ 15 + 4 * X ^ 16 + 4 * X ^ 17 + 3 * X ^ 18 + X ^ 19 + X ^ 20

theorem S1_2_step_2 :
    S1_2 ∣ S1_2R2 ^ 3 - S1_2R3 := by
  have hZ : S1_2R2z ^ 3 = S1_2z * S1_2Q2z + S1_2R3z + 3 * S1_2E2z := by
    simp only [S1_2R2z, S1_2z, S1_2Q2z, S1_2R3z, S1_2E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q2, ?_⟩
  change (Polynomial.map I3 S1_2R2z) ^ 3 - Polynomial.map I3 S1_2R3z =
    S1_2 * Polynomial.map I3 S1_2Q2z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q3z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 + 2 * X ^ 9 + X ^ 11 + X ^ 13
noncomputable def S1_2Q3 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q3z
noncomputable def S1_2E3z : ℤ[X] := (-2) - 2 * X ^ 2 + 6 * X ^ 4 + 14 * X ^ 5 + 22 * X ^ 6 + 29 * X ^ 7 + 36 * X ^ 8 + 43 * X ^ 9 + 46 * X ^ 10 + 50 * X ^ 11 + 41 * X ^ 12 + 34 * X ^ 13 + 30 * X ^ 14 + 20 * X ^ 15 + 17 * X ^ 16 + 8 * X ^ 17 + 4 * X ^ 18 + 3 * X ^ 19 + 2 * X ^ 20

theorem S1_2_step_3 :
    S1_2 ∣ S1_2R3 ^ 3 - S1_2R4 := by
  have hZ : S1_2R3z ^ 3 = S1_2z * S1_2Q3z + S1_2R4z + 3 * S1_2E3z := by
    simp only [S1_2R3z, S1_2z, S1_2Q3z, S1_2R4z, S1_2E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q3, ?_⟩
  change (Polynomial.map I3 S1_2R3z) ^ 3 - Polynomial.map I3 S1_2R4z =
    S1_2 * Polynomial.map I3 S1_2Q3z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 10
noncomputable def S1_2Q4 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q4z
noncomputable def S1_2E4z : ℤ[X] := 2 - 2 * X + 6 * X ^ 2 + 7 * X ^ 3 + 5 * X ^ 4 + 12 * X ^ 5 + 14 * X ^ 6 + 3 * X ^ 7 + 19 * X ^ 8 + 15 * X ^ 9 + 2 * X ^ 10 + 12 * X ^ 11 + 12 * X ^ 12 - 4 * X ^ 13 + 5 * X ^ 14 + 6 * X ^ 15 - 2 * X ^ 16 + 2 * X ^ 18

theorem S1_2_step_4 :
    S1_2 ∣ S1_2R4 ^ 3 - S1_2R5 := by
  have hZ : S1_2R4z ^ 3 = S1_2z * S1_2Q4z + S1_2R5z + 3 * S1_2E4z := by
    simp only [S1_2R4z, S1_2z, S1_2Q4z, S1_2R5z, S1_2E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q4, ?_⟩
  change (Polynomial.map I3 S1_2R4z) ^ 3 - Polynomial.map I3 S1_2R5z =
    S1_2 * Polynomial.map I3 S1_2Q4z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q5z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 6 + 2 * X ^ 9 + X ^ 11 + X ^ 13
noncomputable def S1_2Q5 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q5z
noncomputable def S1_2E5z : ℤ[X] := -2 * X - X ^ 2 + X ^ 3 + 7 * X ^ 4 + 14 * X ^ 5 + 19 * X ^ 6 + 20 * X ^ 7 + 26 * X ^ 8 + 29 * X ^ 9 + 37 * X ^ 10 + 36 * X ^ 11 + 27 * X ^ 12 + 22 * X ^ 13 + 20 * X ^ 14 + 17 * X ^ 15 + 13 * X ^ 16 + 4 * X ^ 17 + 3 * X ^ 18 + 3 * X ^ 19 + 2 * X ^ 20

theorem S1_2_step_5 :
    S1_2 ∣ S1_2R5 ^ 3 - S1_2R6 := by
  have hZ : S1_2R5z ^ 3 = S1_2z * S1_2Q5z + S1_2R6z + 3 * S1_2E5z := by
    simp only [S1_2R5z, S1_2z, S1_2Q5z, S1_2R6z, S1_2E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q5, ?_⟩
  change (Polynomial.map I3 S1_2R5z) ^ 3 - Polynomial.map I3 S1_2R6z =
    S1_2 * Polynomial.map I3 S1_2Q5z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q6z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 9 + 2 * X ^ 11 + 2 * X ^ 13
noncomputable def S1_2Q6 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q6z
noncomputable def S1_2E6z : ℤ[X] := (-1) - X - 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6 + 8 * X ^ 7 + 12 * X ^ 8 + 19 * X ^ 9 + 18 * X ^ 10 + 18 * X ^ 11 + 20 * X ^ 12 + 19 * X ^ 13 + 19 * X ^ 14 + 19 * X ^ 15 + 12 * X ^ 16 + 8 * X ^ 17 + 7 * X ^ 18 + 4 * X ^ 19 + 4 * X ^ 20 + 2 * X ^ 21

theorem S1_2_step_6 :
    S1_2 ∣ S1_2R6 ^ 3 - S1_2R7 := by
  have hZ : S1_2R6z ^ 3 = S1_2z * S1_2Q6z + S1_2R7z + 3 * S1_2E6z := by
    simp only [S1_2R6z, S1_2z, S1_2Q6z, S1_2R7z, S1_2E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q6, ?_⟩
  change (Polynomial.map I3 S1_2R6z) ^ 3 - Polynomial.map I3 S1_2R7z =
    S1_2 * Polynomial.map I3 S1_2Q6z
  rw [hm]
  unfold S1_2
  ring

noncomputable def S1_2Q7z : ℤ[X] := 2 + X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 13
noncomputable def S1_2Q7 : (ZMod 3)[X] := Polynomial.map I3 S1_2Q7z
noncomputable def S1_2E7z : ℤ[X] := (-1) + 3 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 + 8 * X ^ 5 + 7 * X ^ 6 + 11 * X ^ 7 + 11 * X ^ 8 + 13 * X ^ 9 + 13 * X ^ 10 + 11 * X ^ 11 + 8 * X ^ 12 + 7 * X ^ 13 + 6 * X ^ 14 + 5 * X ^ 15 + 2 * X ^ 16 + X ^ 17 + X ^ 18 + X ^ 19 + X ^ 20

theorem S1_2_step_7 :
    S1_2 ∣ S1_2R7 ^ 3 - S1_2R8 := by
  have hZ : S1_2R7z ^ 3 = S1_2z * S1_2Q7z + S1_2R8z + 3 * S1_2E7z := by
    simp only [S1_2R7z, S1_2z, S1_2Q7z, S1_2R8z, S1_2E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S1_2Q7, ?_⟩
  change (Polynomial.map I3 S1_2R7z) ^ 3 - Polynomial.map I3 S1_2R8z =
    S1_2 * Polynomial.map I3 S1_2Q7z
  rw [hm]
  unfold S1_2
  ring

theorem S1_2_chain_0 : S1_2 ∣ X ^ (3 ^ 0) - S1_2R0 := by
  have hR0 : S1_2R0 = X := by
    unfold S1_2R0
    simp [S1_2R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S1_2

theorem S1_2_chain_1 : S1_2 ∣ X ^ (3 ^ 1) - S1_2R1 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 0)
    (R := S1_2R0) (R' := S1_2R1) S1_2_chain_0 S1_2_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_2 : S1_2 ∣ X ^ (3 ^ 2) - S1_2R2 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 1)
    (R := S1_2R1) (R' := S1_2R2) S1_2_chain_1 S1_2_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_3 : S1_2 ∣ X ^ (3 ^ 3) - S1_2R3 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 2)
    (R := S1_2R2) (R' := S1_2R3) S1_2_chain_2 S1_2_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_4 : S1_2 ∣ X ^ (3 ^ 4) - S1_2R4 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 3)
    (R := S1_2R3) (R' := S1_2R4) S1_2_chain_3 S1_2_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_5 : S1_2 ∣ X ^ (3 ^ 5) - S1_2R5 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 4)
    (R := S1_2R4) (R' := S1_2R5) S1_2_chain_4 S1_2_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_6 : S1_2 ∣ X ^ (3 ^ 6) - S1_2R6 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 5)
    (R := S1_2R5) (R' := S1_2R6) S1_2_chain_5 S1_2_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_7 : S1_2 ∣ X ^ (3 ^ 7) - S1_2R7 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 6)
    (R := S1_2R6) (R' := S1_2R7) S1_2_chain_6 S1_2_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_chain_8 : S1_2 ∣ X ^ (3 ^ 8) - S1_2R8 := by
  have h := dvd_pow_three_step (f := S1_2) (n := 3 ^ 7)
    (R := S1_2R7) (R' := S1_2R8) S1_2_chain_7 S1_2_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S1_2_dvd_X_pow_sub_X : S1_2 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S1_2_chain_8
  have hR : S1_2R8 = X := by
    unfold S1_2R8
    simp [S1_2R8z]
  rw [hR] at h
  exact h

noncomputable def S1_2U1z : ℤ[X] := 2 + 2 * X ^ 2
noncomputable def S1_2V1z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 7
noncomputable def S1_2C1z : ℤ[X] := 1 + X ^ 2 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 10

theorem S1_2_coprime_R1 : IsCoprime S1_2 (S1_2R1 - X) := by
  have hZ : S1_2U1z * S1_2z + S1_2V1z * (S1_2R1z - X) =
      1 + 3 * S1_2C1z := by
    simp only [S1_2U1z, S1_2V1z, S1_2z, S1_2R1z, S1_2C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_2U1z, Polynomial.map I3 S1_2V1z, hm⟩

theorem S1_2_coprime_1 : IsCoprime S1_2 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S1_2_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S1_2R1 - X) + S1_2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_2_coprime_R1

noncomputable def S1_2U2z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5
noncomputable def S1_2V2z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def S1_2C2z : ℤ[X] := 1 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 + 5 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem S1_2_coprime_R2 : IsCoprime S1_2 (S1_2R2 - X) := by
  have hZ : S1_2U2z * S1_2z + S1_2V2z * (S1_2R2z - X) =
      1 + 3 * S1_2C2z := by
    simp only [S1_2U2z, S1_2V2z, S1_2z, S1_2R2z, S1_2C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_2U2z, Polynomial.map I3 S1_2V2z, hm⟩

theorem S1_2_coprime_2 : IsCoprime S1_2 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S1_2_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S1_2R2 - X) + S1_2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_2_coprime_R2

noncomputable def S1_2U4z : ℤ[X] := X + 2 * X ^ 2 + X ^ 5
noncomputable def S1_2V4z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 7
noncomputable def S1_2C4z : ℤ[X] := 1 + 4 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 6 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 + 4 * X ^ 8 + 3 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 13

theorem S1_2_coprime_R4 : IsCoprime S1_2 (S1_2R4 - X) := by
  have hZ : S1_2U4z * S1_2z + S1_2V4z * (S1_2R4z - X) =
      1 + 3 * S1_2C4z := by
    simp only [S1_2U4z, S1_2V4z, S1_2z, S1_2R4z, S1_2C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S1_2U4z, Polynomial.map I3 S1_2V4z, hm⟩

theorem S1_2_coprime_4 : IsCoprime S1_2 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S1_2_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S1_2R4 - X) + S1_2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S1_2_coprime_R4

theorem S1_2_irreducible : Irreducible S1_2 := by
  refine irreducible_of_rabin3 (f := S1_2) S1_2_deg (by norm_num : 0 < 8)
    S1_2_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S1_2_coprime_1
  · simpa using S1_2_coprime_2
  · norm_num at hm
  · simpa using S1_2_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S2_0z : ℤ[X] := 1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def S2_0 : (ZMod 3)[X] := Polynomial.map I3 S2_0z

theorem S2_0z_monic : S2_0z.Monic := by
  unfold S2_0z
  rw [show (1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S2_0z_deg : S2_0z.natDegree = 8 := by
  unfold S2_0z
  compute_degree!

theorem S2_0_monic : S2_0.Monic := by
  unfold S2_0
  exact S2_0z_monic.map I3

theorem S2_0_deg : S2_0.natDegree = 8 := by
  unfold S2_0
  rw [natDegree_map_I3 S2_0z_monic, S2_0z_deg]

noncomputable def S2_0R0z : ℤ[X] := X
noncomputable def S2_0R0 : (ZMod 3)[X] := Polynomial.map I3 S2_0R0z
noncomputable def S2_0R1z : ℤ[X] := X ^ 3
noncomputable def S2_0R1 : (ZMod 3)[X] := Polynomial.map I3 S2_0R1z
noncomputable def S2_0R2z : ℤ[X] := 1 + 2 * X + X ^ 4 + X ^ 5 + 2 * X ^ 7
noncomputable def S2_0R2 : (ZMod 3)[X] := Polynomial.map I3 S2_0R2z
noncomputable def S2_0R3z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 6 + X ^ 7
noncomputable def S2_0R3 : (ZMod 3)[X] := Polynomial.map I3 S2_0R3z
noncomputable def S2_0R4z : ℤ[X] := 2 + X ^ 2 + X ^ 6 + X ^ 7
noncomputable def S2_0R4 : (ZMod 3)[X] := Polynomial.map I3 S2_0R4z
noncomputable def S2_0R5z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6
noncomputable def S2_0R5 : (ZMod 3)[X] := Polynomial.map I3 S2_0R5z
noncomputable def S2_0R6z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def S2_0R6 : (ZMod 3)[X] := Polynomial.map I3 S2_0R6z
noncomputable def S2_0R7z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def S2_0R7 : (ZMod 3)[X] := Polynomial.map I3 S2_0R7z
noncomputable def S2_0R8z : ℤ[X] := X
noncomputable def S2_0R8 : (ZMod 3)[X] := Polynomial.map I3 S2_0R8z

noncomputable def S2_0Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S2_0Q0 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q0z
noncomputable def S2_0E0z : ℤ[X] := (0 : ℤ[X])

theorem S2_0_step_0 :
    S2_0 ∣ S2_0R0 ^ 3 - S2_0R1 := by
  have hZ : S2_0R0z ^ 3 = S2_0z * S2_0Q0z + S2_0R1z + 3 * S2_0E0z := by
    simp only [S2_0R0z, S2_0z, S2_0Q0z, S2_0R1z, S2_0E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q0, ?_⟩
  change (Polynomial.map I3 S2_0R0z) ^ 3 - Polynomial.map I3 S2_0R1z =
    S2_0 * Polynomial.map I3 S2_0Q0z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q1z : ℤ[X] := 2 + X
noncomputable def S2_0Q1 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q1z
noncomputable def S2_0E1z : ℤ[X] := (-1) - X - X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - 2 * X ^ 7 - X ^ 8

theorem S2_0_step_1 :
    S2_0 ∣ S2_0R1 ^ 3 - S2_0R2 := by
  have hZ : S2_0R1z ^ 3 = S2_0z * S2_0Q1z + S2_0R2z + 3 * S2_0E1z := by
    simp only [S2_0R1z, S2_0z, S2_0Q1z, S2_0R2z, S2_0E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q1, ?_⟩
  change (Polynomial.map I3 S2_0R1z) ^ 3 - Polynomial.map I3 S2_0R2z =
    S2_0 * Polynomial.map I3 S2_0Q1z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q2z : ℤ[X] := X + 2 * X ^ 2 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + 2 * X ^ 13
noncomputable def S2_0Q2 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q2z
noncomputable def S2_0E2z : ℤ[X] := X + 3 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 4 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + 7 * X ^ 8 + 10 * X ^ 9 + 2 * X ^ 10 + 3 * X ^ 11 + 9 * X ^ 12 + 5 * X ^ 13 + 2 * X ^ 14 + 7 * X ^ 15 + X ^ 16 - X ^ 17 + X ^ 18 + 2 * X ^ 19 - X ^ 20 + 2 * X ^ 21

theorem S2_0_step_2 :
    S2_0 ∣ S2_0R2 ^ 3 - S2_0R3 := by
  have hZ : S2_0R2z ^ 3 = S2_0z * S2_0Q2z + S2_0R3z + 3 * S2_0E2z := by
    simp only [S2_0R2z, S2_0z, S2_0Q2z, S2_0R3z, S2_0E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q2, ?_⟩
  change (Polynomial.map I3 S2_0R2z) ^ 3 - Polynomial.map I3 S2_0R3z =
    S2_0 * Polynomial.map I3 S2_0Q2z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q3z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def S2_0Q3 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q3z
noncomputable def S2_0E3z : ℤ[X] := (-1) + 2 * X + 4 * X ^ 2 + 8 * X ^ 3 + 12 * X ^ 4 + 12 * X ^ 5 + 11 * X ^ 6 + 12 * X ^ 7 + 10 * X ^ 8 + 13 * X ^ 9 + 13 * X ^ 10 + 10 * X ^ 11 + 7 * X ^ 12 + 6 * X ^ 13 + 4 * X ^ 14 + 3 * X ^ 15 + X ^ 16 - 2 * X ^ 17 - 3 * X ^ 18 - X ^ 19

theorem S2_0_step_3 :
    S2_0 ∣ S2_0R3 ^ 3 - S2_0R4 := by
  have hZ : S2_0R3z ^ 3 = S2_0z * S2_0Q3z + S2_0R4z + 3 * S2_0E3z := by
    simp only [S2_0R3z, S2_0z, S2_0Q3z, S2_0R4z, S2_0E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q3, ?_⟩
  change (Polynomial.map I3 S2_0R3z) ^ 3 - Polynomial.map I3 S2_0R4z =
    S2_0 * Polynomial.map I3 S2_0Q3z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q4z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def S2_0Q4 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q4z
noncomputable def S2_0E4z : ℤ[X] := 2 - X + 3 * X ^ 2 - X ^ 3 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 - 3 * X ^ 10 - 2 * X ^ 11 + 2 * X ^ 13 + X ^ 14 - X ^ 15 - 3 * X ^ 16 - 4 * X ^ 17 - 3 * X ^ 18 - X ^ 19

theorem S2_0_step_4 :
    S2_0 ∣ S2_0R4 ^ 3 - S2_0R5 := by
  have hZ : S2_0R4z ^ 3 = S2_0z * S2_0Q4z + S2_0R5z + 3 * S2_0E4z := by
    simp only [S2_0R4z, S2_0z, S2_0Q4z, S2_0R5z, S2_0E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q4, ?_⟩
  change (Polynomial.map I3 S2_0R4z) ^ 3 - Polynomial.map I3 S2_0R5z =
    S2_0 * Polynomial.map I3 S2_0Q4z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q5z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10
noncomputable def S2_0Q5 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q5z
noncomputable def S2_0E5z : ℤ[X] := 2 * X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 12 * X ^ 5 + 15 * X ^ 6 + 17 * X ^ 7 + 16 * X ^ 8 + 14 * X ^ 9 + 13 * X ^ 10 + 11 * X ^ 11 + 8 * X ^ 12 + 4 * X ^ 13 + X ^ 14

theorem S2_0_step_5 :
    S2_0 ∣ S2_0R5 ^ 3 - S2_0R6 := by
  have hZ : S2_0R5z ^ 3 = S2_0z * S2_0Q5z + S2_0R6z + 3 * S2_0E5z := by
    simp only [S2_0R5z, S2_0z, S2_0Q5z, S2_0R6z, S2_0E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q5, ?_⟩
  change (Polynomial.map I3 S2_0R5z) ^ 3 - Polynomial.map I3 S2_0R6z =
    S2_0 * Polynomial.map I3 S2_0Q5z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q6z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + 2 * X ^ 10
noncomputable def S2_0Q6 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q6z
noncomputable def S2_0E6z : ℤ[X] := (-1) - X + X ^ 2 - X ^ 3 + 4 * X ^ 4 - X ^ 5 + 9 * X ^ 6 + 4 * X ^ 7 + 16 * X ^ 8 + 12 * X ^ 9 + 23 * X ^ 10 + 20 * X ^ 11 + 27 * X ^ 12 + 21 * X ^ 13 + 21 * X ^ 14 + 16 * X ^ 15 + 14 * X ^ 16 + 7 * X ^ 17 + 2 * X ^ 18

theorem S2_0_step_6 :
    S2_0 ∣ S2_0R6 ^ 3 - S2_0R7 := by
  have hZ : S2_0R6z ^ 3 = S2_0z * S2_0Q6z + S2_0R7z + 3 * S2_0E6z := by
    simp only [S2_0R6z, S2_0z, S2_0Q6z, S2_0R7z, S2_0E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q6, ?_⟩
  change (Polynomial.map I3 S2_0R6z) ^ 3 - Polynomial.map I3 S2_0R7z =
    S2_0 * Polynomial.map I3 S2_0Q6z
  rw [hm]
  unfold S2_0
  ring

noncomputable def S2_0Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 11 + X ^ 12 + 2 * X ^ 13
noncomputable def S2_0Q7 : (ZMod 3)[X] := Polynomial.map I3 S2_0Q7z
noncomputable def S2_0E7z : ℤ[X] := 2 + 7 * X + 12 * X ^ 2 + 18 * X ^ 3 + 29 * X ^ 4 + 40 * X ^ 5 + 49 * X ^ 6 + 63 * X ^ 7 + 75 * X ^ 8 + 78 * X ^ 9 + 83 * X ^ 10 + 83 * X ^ 11 + 78 * X ^ 12 + 68 * X ^ 13 + 60 * X ^ 14 + 48 * X ^ 15 + 33 * X ^ 16 + 24 * X ^ 17 + 14 * X ^ 18 + 8 * X ^ 19 + 3 * X ^ 20 + 2 * X ^ 21

theorem S2_0_step_7 :
    S2_0 ∣ S2_0R7 ^ 3 - S2_0R8 := by
  have hZ : S2_0R7z ^ 3 = S2_0z * S2_0Q7z + S2_0R8z + 3 * S2_0E7z := by
    simp only [S2_0R7z, S2_0z, S2_0Q7z, S2_0R8z, S2_0E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_0Q7, ?_⟩
  change (Polynomial.map I3 S2_0R7z) ^ 3 - Polynomial.map I3 S2_0R8z =
    S2_0 * Polynomial.map I3 S2_0Q7z
  rw [hm]
  unfold S2_0
  ring

theorem S2_0_chain_0 : S2_0 ∣ X ^ (3 ^ 0) - S2_0R0 := by
  have hR0 : S2_0R0 = X := by
    unfold S2_0R0
    simp [S2_0R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S2_0

theorem S2_0_chain_1 : S2_0 ∣ X ^ (3 ^ 1) - S2_0R1 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 0)
    (R := S2_0R0) (R' := S2_0R1) S2_0_chain_0 S2_0_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_2 : S2_0 ∣ X ^ (3 ^ 2) - S2_0R2 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 1)
    (R := S2_0R1) (R' := S2_0R2) S2_0_chain_1 S2_0_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_3 : S2_0 ∣ X ^ (3 ^ 3) - S2_0R3 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 2)
    (R := S2_0R2) (R' := S2_0R3) S2_0_chain_2 S2_0_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_4 : S2_0 ∣ X ^ (3 ^ 4) - S2_0R4 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 3)
    (R := S2_0R3) (R' := S2_0R4) S2_0_chain_3 S2_0_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_5 : S2_0 ∣ X ^ (3 ^ 5) - S2_0R5 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 4)
    (R := S2_0R4) (R' := S2_0R5) S2_0_chain_4 S2_0_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_6 : S2_0 ∣ X ^ (3 ^ 6) - S2_0R6 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 5)
    (R := S2_0R5) (R' := S2_0R6) S2_0_chain_5 S2_0_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_7 : S2_0 ∣ X ^ (3 ^ 7) - S2_0R7 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 6)
    (R := S2_0R6) (R' := S2_0R7) S2_0_chain_6 S2_0_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_chain_8 : S2_0 ∣ X ^ (3 ^ 8) - S2_0R8 := by
  have h := dvd_pow_three_step (f := S2_0) (n := 3 ^ 7)
    (R := S2_0R7) (R' := S2_0R8) S2_0_chain_7 S2_0_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_0_dvd_X_pow_sub_X : S2_0 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S2_0_chain_8
  have hR : S2_0R8 = X := by
    unfold S2_0R8
    simp [S2_0R8z]
  rw [hR] at h
  exact h

noncomputable def S2_0U1z : ℤ[X] := 1 + X ^ 2
noncomputable def S2_0V1z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def S2_0C1z : ℤ[X] := X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10

theorem S2_0_coprime_R1 : IsCoprime S2_0 (S2_0R1 - X) := by
  have hZ : S2_0U1z * S2_0z + S2_0V1z * (S2_0R1z - X) =
      1 + 3 * S2_0C1z := by
    simp only [S2_0U1z, S2_0V1z, S2_0z, S2_0R1z, S2_0C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_0U1z, Polynomial.map I3 S2_0V1z, hm⟩

theorem S2_0_coprime_1 : IsCoprime S2_0 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S2_0_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S2_0R1 - X) + S2_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_0_coprime_R1

noncomputable def S2_0U2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5
noncomputable def S2_0V2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def S2_0C2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 7 * X ^ 7 + 7 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 3 * X ^ 11 + X ^ 12 + X ^ 13

theorem S2_0_coprime_R2 : IsCoprime S2_0 (S2_0R2 - X) := by
  have hZ : S2_0U2z * S2_0z + S2_0V2z * (S2_0R2z - X) =
      1 + 3 * S2_0C2z := by
    simp only [S2_0U2z, S2_0V2z, S2_0z, S2_0R2z, S2_0C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_0U2z, Polynomial.map I3 S2_0V2z, hm⟩

theorem S2_0_coprime_2 : IsCoprime S2_0 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S2_0_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S2_0R2 - X) + S2_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_0_coprime_R2

noncomputable def S2_0U4z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5
noncomputable def S2_0V4z : ℤ[X] := 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6
noncomputable def S2_0C4z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 3 * X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem S2_0_coprime_R4 : IsCoprime S2_0 (S2_0R4 - X) := by
  have hZ : S2_0U4z * S2_0z + S2_0V4z * (S2_0R4z - X) =
      1 + 3 * S2_0C4z := by
    simp only [S2_0U4z, S2_0V4z, S2_0z, S2_0R4z, S2_0C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_0U4z, Polynomial.map I3 S2_0V4z, hm⟩

theorem S2_0_coprime_4 : IsCoprime S2_0 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S2_0_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S2_0R4 - X) + S2_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_0_coprime_R4

theorem S2_0_irreducible : Irreducible S2_0 := by
  refine irreducible_of_rabin3 (f := S2_0) S2_0_deg (by norm_num : 0 < 8)
    S2_0_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S2_0_coprime_1
  · simpa using S2_0_coprime_2
  · norm_num at hm
  · simpa using S2_0_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S2_1z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8
noncomputable def S2_1 : (ZMod 3)[X] := Polynomial.map I3 S2_1z

theorem S2_1z_monic : S2_1z.Monic := by
  unfold S2_1z
  rw [show (2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 : ℤ[X]) = X ^ 8 + (2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + 2 * X ^ 7) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S2_1z_deg : S2_1z.natDegree = 8 := by
  unfold S2_1z
  compute_degree!

theorem S2_1_monic : S2_1.Monic := by
  unfold S2_1
  exact S2_1z_monic.map I3

theorem S2_1_deg : S2_1.natDegree = 8 := by
  unfold S2_1
  rw [natDegree_map_I3 S2_1z_monic, S2_1z_deg]

noncomputable def S2_1R0z : ℤ[X] := X
noncomputable def S2_1R0 : (ZMod 3)[X] := Polynomial.map I3 S2_1R0z
noncomputable def S2_1R1z : ℤ[X] := X ^ 3
noncomputable def S2_1R1 : (ZMod 3)[X] := Polynomial.map I3 S2_1R1z
noncomputable def S2_1R2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def S2_1R2 : (ZMod 3)[X] := Polynomial.map I3 S2_1R2z
noncomputable def S2_1R3z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 7
noncomputable def S2_1R3 : (ZMod 3)[X] := Polynomial.map I3 S2_1R3z
noncomputable def S2_1R4z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 4 + X ^ 7
noncomputable def S2_1R4 : (ZMod 3)[X] := Polynomial.map I3 S2_1R4z
noncomputable def S2_1R5z : ℤ[X] := 1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def S2_1R5 : (ZMod 3)[X] := Polynomial.map I3 S2_1R5z
noncomputable def S2_1R6z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def S2_1R6 : (ZMod 3)[X] := Polynomial.map I3 S2_1R6z
noncomputable def S2_1R7z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def S2_1R7 : (ZMod 3)[X] := Polynomial.map I3 S2_1R7z
noncomputable def S2_1R8z : ℤ[X] := X
noncomputable def S2_1R8 : (ZMod 3)[X] := Polynomial.map I3 S2_1R8z

noncomputable def S2_1Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S2_1Q0 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q0z
noncomputable def S2_1E0z : ℤ[X] := (0 : ℤ[X])

theorem S2_1_step_0 :
    S2_1 ∣ S2_1R0 ^ 3 - S2_1R1 := by
  have hZ : S2_1R0z ^ 3 = S2_1z * S2_1Q0z + S2_1R1z + 3 * S2_1E0z := by
    simp only [S2_1R0z, S2_1z, S2_1Q0z, S2_1R1z, S2_1E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q0, ?_⟩
  change (Polynomial.map I3 S2_1R0z) ^ 3 - Polynomial.map I3 S2_1R1z =
    S2_1 * Polynomial.map I3 S2_1Q0z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q1z : ℤ[X] := 1 + X
noncomputable def S2_1Q1 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q1z
noncomputable def S2_1E1z : ℤ[X] := (-1) - 2 * X - 2 * X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - 2 * X ^ 7 - X ^ 8

theorem S2_1_step_1 :
    S2_1 ∣ S2_1R1 ^ 3 - S2_1R2 := by
  have hZ : S2_1R1z ^ 3 = S2_1z * S2_1Q1z + S2_1R2z + 3 * S2_1E1z := by
    simp only [S2_1R1z, S2_1z, S2_1Q1z, S2_1R2z, S2_1E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q1, ?_⟩
  change (Polynomial.map I3 S2_1R1z) ^ 3 - Polynomial.map I3 S2_1R2z =
    S2_1 * Polynomial.map I3 S2_1Q1z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q2z : ℤ[X] := 1 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13
noncomputable def S2_1Q2 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q2z
noncomputable def S2_1E2z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 11 * X ^ 3 + 16 * X ^ 4 + 21 * X ^ 5 + 24 * X ^ 6 + 29 * X ^ 7 + 36 * X ^ 8 + 41 * X ^ 9 + 40 * X ^ 10 + 36 * X ^ 11 + 31 * X ^ 12 + 28 * X ^ 13 + 26 * X ^ 14 + 22 * X ^ 15 + 15 * X ^ 16 + 8 * X ^ 17 + 6 * X ^ 18 + 3 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21

theorem S2_1_step_2 :
    S2_1 ∣ S2_1R2 ^ 3 - S2_1R3 := by
  have hZ : S2_1R2z ^ 3 = S2_1z * S2_1Q2z + S2_1R3z + 3 * S2_1E2z := by
    simp only [S2_1R2z, S2_1z, S2_1Q2z, S2_1R3z, S2_1E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q2, ?_⟩
  change (Polynomial.map I3 S2_1R2z) ^ 3 - Polynomial.map I3 S2_1R3z =
    S2_1 * Polynomial.map I3 S2_1Q2z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q3z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 11 + X ^ 12 + X ^ 13
noncomputable def S2_1Q3 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q3z
noncomputable def S2_1E3z : ℤ[X] := 1 + 2 * X + 3 * X ^ 2 + 11 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5 + 14 * X ^ 6 + 17 * X ^ 7 + 11 * X ^ 8 + 10 * X ^ 9 + 13 * X ^ 10 + 9 * X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 + 3 * X ^ 14 - X ^ 15 - X ^ 18 - 2 * X ^ 19 - X ^ 20

theorem S2_1_step_3 :
    S2_1 ∣ S2_1R3 ^ 3 - S2_1R4 := by
  have hZ : S2_1R3z ^ 3 = S2_1z * S2_1Q3z + S2_1R4z + 3 * S2_1E3z := by
    simp only [S2_1R3z, S2_1z, S2_1Q3z, S2_1R4z, S2_1E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q3, ?_⟩
  change (Polynomial.map I3 S2_1R3z) ^ 3 - Polynomial.map I3 S2_1R4z =
    S2_1 * Polynomial.map I3 S2_1Q3z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q4z : ℤ[X] := X + 2 * X ^ 2 + X ^ 6 + X ^ 7 + X ^ 8 + 2 * X ^ 11 + X ^ 12 + X ^ 13
noncomputable def S2_1Q4 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q4z
noncomputable def S2_1E4z : ℤ[X] := X + 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 4 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8 + 5 * X ^ 9 + 3 * X ^ 10 + X ^ 11 + X ^ 12 - 2 * X ^ 13 - 2 * X ^ 14 - 2 * X ^ 17 - X ^ 18 - 2 * X ^ 19 - X ^ 20

theorem S2_1_step_4 :
    S2_1 ∣ S2_1R4 ^ 3 - S2_1R5 := by
  have hZ : S2_1R4z ^ 3 = S2_1z * S2_1Q4z + S2_1R5z + 3 * S2_1E4z := by
    simp only [S2_1R4z, S2_1z, S2_1Q4z, S2_1R5z, S2_1E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q4, ?_⟩
  change (Polynomial.map I3 S2_1R4z) ^ 3 - Polynomial.map I3 S2_1R5z =
    S2_1 * Polynomial.map I3 S2_1Q4z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q5z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10
noncomputable def S2_1Q5 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q5z
noncomputable def S2_1E5z : ℤ[X] := (-1) - 2 * X - 3 * X ^ 2 - X ^ 3 + 3 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 11 * X ^ 7 + 11 * X ^ 8 + 14 * X ^ 9 + 17 * X ^ 10 + 17 * X ^ 11 + 15 * X ^ 12 + 13 * X ^ 13 + 7 * X ^ 14 + 4 * X ^ 15 + X ^ 16

theorem S2_1_step_5 :
    S2_1 ∣ S2_1R5 ^ 3 - S2_1R6 := by
  have hZ : S2_1R5z ^ 3 = S2_1z * S2_1Q5z + S2_1R6z + 3 * S2_1E5z := by
    simp only [S2_1R5z, S2_1z, S2_1Q5z, S2_1R6z, S2_1E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q5, ?_⟩
  change (Polynomial.map I3 S2_1R5z) ^ 3 - Polynomial.map I3 S2_1R6z =
    S2_1 * Polynomial.map I3 S2_1Q5z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q6z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10
noncomputable def S2_1Q6 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q6z
noncomputable def S2_1E6z : ℤ[X] := (-2) - 3 * X - 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 3 * X ^ 6 + 7 * X ^ 9 + 11 * X ^ 10 + 14 * X ^ 11 + 21 * X ^ 12 + 18 * X ^ 13 + 18 * X ^ 14 + 16 * X ^ 15 + 9 * X ^ 16 + 6 * X ^ 17 + 2 * X ^ 18

theorem S2_1_step_6 :
    S2_1 ∣ S2_1R6 ^ 3 - S2_1R7 := by
  have hZ : S2_1R6z ^ 3 = S2_1z * S2_1Q6z + S2_1R7z + 3 * S2_1E6z := by
    simp only [S2_1R6z, S2_1z, S2_1Q6z, S2_1R7z, S2_1E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q6, ?_⟩
  change (Polynomial.map I3 S2_1R6z) ^ 3 - Polynomial.map I3 S2_1R7z =
    S2_1 * Polynomial.map I3 S2_1Q6z
  rw [hm]
  unfold S2_1
  ring

noncomputable def S2_1Q7z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 6 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13
noncomputable def S2_1Q7 : (ZMod 3)[X] := Polynomial.map I3 S2_1Q7z
noncomputable def S2_1E7z : ℤ[X] := 2 + 3 * X + 8 * X ^ 2 + 11 * X ^ 3 + 12 * X ^ 4 + 21 * X ^ 5 + 22 * X ^ 6 + 37 * X ^ 7 + 41 * X ^ 8 + 43 * X ^ 9 + 40 * X ^ 10 + 38 * X ^ 11 + 46 * X ^ 12 + 44 * X ^ 13 + 43 * X ^ 14 + 31 * X ^ 15 + 20 * X ^ 16 + 16 * X ^ 17 + 16 * X ^ 18 + 13 * X ^ 19 + 6 * X ^ 20 + 2 * X ^ 21

theorem S2_1_step_7 :
    S2_1 ∣ S2_1R7 ^ 3 - S2_1R8 := by
  have hZ : S2_1R7z ^ 3 = S2_1z * S2_1Q7z + S2_1R8z + 3 * S2_1E7z := by
    simp only [S2_1R7z, S2_1z, S2_1Q7z, S2_1R8z, S2_1E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_1Q7, ?_⟩
  change (Polynomial.map I3 S2_1R7z) ^ 3 - Polynomial.map I3 S2_1R8z =
    S2_1 * Polynomial.map I3 S2_1Q7z
  rw [hm]
  unfold S2_1
  ring

theorem S2_1_chain_0 : S2_1 ∣ X ^ (3 ^ 0) - S2_1R0 := by
  have hR0 : S2_1R0 = X := by
    unfold S2_1R0
    simp [S2_1R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S2_1

theorem S2_1_chain_1 : S2_1 ∣ X ^ (3 ^ 1) - S2_1R1 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 0)
    (R := S2_1R0) (R' := S2_1R1) S2_1_chain_0 S2_1_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_2 : S2_1 ∣ X ^ (3 ^ 2) - S2_1R2 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 1)
    (R := S2_1R1) (R' := S2_1R2) S2_1_chain_1 S2_1_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_3 : S2_1 ∣ X ^ (3 ^ 3) - S2_1R3 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 2)
    (R := S2_1R2) (R' := S2_1R3) S2_1_chain_2 S2_1_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_4 : S2_1 ∣ X ^ (3 ^ 4) - S2_1R4 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 3)
    (R := S2_1R3) (R' := S2_1R4) S2_1_chain_3 S2_1_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_5 : S2_1 ∣ X ^ (3 ^ 5) - S2_1R5 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 4)
    (R := S2_1R4) (R' := S2_1R5) S2_1_chain_4 S2_1_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_6 : S2_1 ∣ X ^ (3 ^ 6) - S2_1R6 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 5)
    (R := S2_1R5) (R' := S2_1R6) S2_1_chain_5 S2_1_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_7 : S2_1 ∣ X ^ (3 ^ 7) - S2_1R7 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 6)
    (R := S2_1R6) (R' := S2_1R7) S2_1_chain_6 S2_1_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_chain_8 : S2_1 ∣ X ^ (3 ^ 8) - S2_1R8 := by
  have h := dvd_pow_three_step (f := S2_1) (n := 3 ^ 7)
    (R := S2_1R7) (R' := S2_1R8) S2_1_chain_7 S2_1_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_1_dvd_X_pow_sub_X : S2_1 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S2_1_chain_8
  have hR : S2_1R8 = X := by
    unfold S2_1R8
    simp [S2_1R8z]
  rw [hR] at h
  exact h

noncomputable def S2_1U1z : ℤ[X] := 2 + X + X ^ 2
noncomputable def S2_1V1z : ℤ[X] := 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7
noncomputable def S2_1C1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10

theorem S2_1_coprime_R1 : IsCoprime S2_1 (S2_1R1 - X) := by
  have hZ : S2_1U1z * S2_1z + S2_1V1z * (S2_1R1z - X) =
      1 + 3 * S2_1C1z := by
    simp only [S2_1U1z, S2_1V1z, S2_1z, S2_1R1z, S2_1C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_1U1z, Polynomial.map I3 S2_1V1z, hm⟩

theorem S2_1_coprime_1 : IsCoprime S2_1 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S2_1_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S2_1R1 - X) + S2_1 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_1_coprime_R1

noncomputable def S2_1U2z : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 5
noncomputable def S2_1V2z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def S2_1C2z : ℤ[X] := 1 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 6 * X ^ 7 + 4 * X ^ 8 + 5 * X ^ 9 + 3 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13

theorem S2_1_coprime_R2 : IsCoprime S2_1 (S2_1R2 - X) := by
  have hZ : S2_1U2z * S2_1z + S2_1V2z * (S2_1R2z - X) =
      1 + 3 * S2_1C2z := by
    simp only [S2_1U2z, S2_1V2z, S2_1z, S2_1R2z, S2_1C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_1U2z, Polynomial.map I3 S2_1V2z, hm⟩

theorem S2_1_coprime_2 : IsCoprime S2_1 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S2_1_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S2_1R2 - X) + S2_1 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_1_coprime_R2

noncomputable def S2_1U4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 5
noncomputable def S2_1V4z : ℤ[X] := 2 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def S2_1C4z : ℤ[X] := 1 + 3 * X + 5 * X ^ 2 + 5 * X ^ 3 + 6 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 6 * X ^ 7 + 5 * X ^ 8 + 5 * X ^ 9 + 3 * X ^ 10 + 3 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem S2_1_coprime_R4 : IsCoprime S2_1 (S2_1R4 - X) := by
  have hZ : S2_1U4z * S2_1z + S2_1V4z * (S2_1R4z - X) =
      1 + 3 * S2_1C4z := by
    simp only [S2_1U4z, S2_1V4z, S2_1z, S2_1R4z, S2_1C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_1U4z, Polynomial.map I3 S2_1V4z, hm⟩

theorem S2_1_coprime_4 : IsCoprime S2_1 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S2_1_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S2_1R4 - X) + S2_1 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_1_coprime_R4

theorem S2_1_irreducible : Irreducible S2_1 := by
  refine irreducible_of_rabin3 (f := S2_1) S2_1_deg (by norm_num : 0 < 8)
    S2_1_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S2_1_coprime_1
  · simpa using S2_1_coprime_2
  · norm_num at hm
  · simpa using S2_1_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S2_2z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8
noncomputable def S2_2 : (ZMod 3)[X] := Polynomial.map I3 S2_2z

theorem S2_2z_monic : S2_2z.Monic := by
  unfold S2_2z
  rw [show (2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 : ℤ[X]) = X ^ 8 + (2 + 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S2_2z_deg : S2_2z.natDegree = 8 := by
  unfold S2_2z
  compute_degree!

theorem S2_2_monic : S2_2.Monic := by
  unfold S2_2
  exact S2_2z_monic.map I3

theorem S2_2_deg : S2_2.natDegree = 8 := by
  unfold S2_2
  rw [natDegree_map_I3 S2_2z_monic, S2_2z_deg]

noncomputable def S2_2R0z : ℤ[X] := X
noncomputable def S2_2R0 : (ZMod 3)[X] := Polynomial.map I3 S2_2R0z
noncomputable def S2_2R1z : ℤ[X] := X ^ 3
noncomputable def S2_2R1 : (ZMod 3)[X] := Polynomial.map I3 S2_2R1z
noncomputable def S2_2R2z : ℤ[X] := X + X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def S2_2R2 : (ZMod 3)[X] := Polynomial.map I3 S2_2R2z
noncomputable def S2_2R3z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7
noncomputable def S2_2R3 : (ZMod 3)[X] := Polynomial.map I3 S2_2R3z
noncomputable def S2_2R4z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7
noncomputable def S2_2R4 : (ZMod 3)[X] := Polynomial.map I3 S2_2R4z
noncomputable def S2_2R5z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6
noncomputable def S2_2R5 : (ZMod 3)[X] := Polynomial.map I3 S2_2R5z
noncomputable def S2_2R6z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def S2_2R6 : (ZMod 3)[X] := Polynomial.map I3 S2_2R6z
noncomputable def S2_2R7z : ℤ[X] := 1 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 7
noncomputable def S2_2R7 : (ZMod 3)[X] := Polynomial.map I3 S2_2R7z
noncomputable def S2_2R8z : ℤ[X] := X
noncomputable def S2_2R8 : (ZMod 3)[X] := Polynomial.map I3 S2_2R8z

noncomputable def S2_2Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S2_2Q0 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q0z
noncomputable def S2_2E0z : ℤ[X] := (0 : ℤ[X])

theorem S2_2_step_0 :
    S2_2 ∣ S2_2R0 ^ 3 - S2_2R1 := by
  have hZ : S2_2R0z ^ 3 = S2_2z * S2_2Q0z + S2_2R1z + 3 * S2_2E0z := by
    simp only [S2_2R0z, S2_2z, S2_2Q0z, S2_2R1z, S2_2E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q0, ?_⟩
  change (Polynomial.map I3 S2_2R0z) ^ 3 - Polynomial.map I3 S2_2R1z =
    S2_2 * Polynomial.map I3 S2_2Q0z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q1z : ℤ[X] := X
noncomputable def S2_2Q1 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q1z
noncomputable def S2_2E1z : ℤ[X] := -X - X ^ 2 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7

theorem S2_2_step_1 :
    S2_2 ∣ S2_2R1 ^ 3 - S2_2R2 := by
  have hZ : S2_2R1z ^ 3 = S2_2z * S2_2Q1z + S2_2R2z + 3 * S2_2E1z := by
    simp only [S2_2R1z, S2_2z, S2_2Q1z, S2_2R2z, S2_2E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q1, ?_⟩
  change (Polynomial.map I3 S2_2R1z) ^ 3 - Polynomial.map I3 S2_2R2z =
    S2_2 * Polynomial.map I3 S2_2Q1z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q2z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 11 + 2 * X ^ 13
noncomputable def S2_2Q2 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q2z
noncomputable def S2_2E2z : ℤ[X] := (-1) - 2 * X - X ^ 2 - X ^ 3 - 3 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - X ^ 7 + X ^ 8 + 4 * X ^ 9 + 6 * X ^ 10 + 6 * X ^ 11 + 10 * X ^ 12 + 14 * X ^ 13 + 16 * X ^ 14 + 17 * X ^ 15 + 12 * X ^ 16 + 12 * X ^ 17 + 14 * X ^ 18 + 11 * X ^ 19 + 8 * X ^ 20 + 2 * X ^ 21

theorem S2_2_step_2 :
    S2_2 ∣ S2_2R2 ^ 3 - S2_2R3 := by
  have hZ : S2_2R2z ^ 3 = S2_2z * S2_2Q2z + S2_2R3z + 3 * S2_2E2z := by
    simp only [S2_2R2z, S2_2z, S2_2Q2z, S2_2R3z, S2_2E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q2, ?_⟩
  change (Polynomial.map I3 S2_2R2z) ^ 3 - Polynomial.map I3 S2_2R3z =
    S2_2 * Polynomial.map I3 S2_2Q2z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q3z : ℤ[X] := X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 13
noncomputable def S2_2Q3 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q3z
noncomputable def S2_2E3z : ℤ[X] := 2 * X + 4 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 4 + 8 * X ^ 5 + 11 * X ^ 6 + 13 * X ^ 7 + 18 * X ^ 8 + 18 * X ^ 9 + 13 * X ^ 10 + 16 * X ^ 11 + 18 * X ^ 12 + 12 * X ^ 13 + 17 * X ^ 14 + 7 * X ^ 15 + 7 * X ^ 16 + 6 * X ^ 17 + 4 * X ^ 18 + 3 * X ^ 19 + 2 * X ^ 20

theorem S2_2_step_3 :
    S2_2 ∣ S2_2R3 ^ 3 - S2_2R4 := by
  have hZ : S2_2R3z ^ 3 = S2_2z * S2_2Q3z + S2_2R4z + 3 * S2_2E3z := by
    simp only [S2_2R3z, S2_2z, S2_2Q3z, S2_2R4z, S2_2E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q3, ?_⟩
  change (Polynomial.map I3 S2_2R3z) ^ 3 - Polynomial.map I3 S2_2R4z =
    S2_2 * Polynomial.map I3 S2_2Q3z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q4z : ℤ[X] := X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 13
noncomputable def S2_2Q4 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q4z
noncomputable def S2_2E4z : ℤ[X] := -X - X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + 4 * X ^ 6 + 2 * X ^ 7 + 7 * X ^ 8 + 6 * X ^ 9 + 13 * X ^ 10 + 8 * X ^ 11 + 14 * X ^ 12 + 13 * X ^ 13 + 13 * X ^ 14 + 9 * X ^ 15 + 11 * X ^ 16 + 7 * X ^ 17 + 4 * X ^ 18 + 3 * X ^ 19 + 2 * X ^ 20

theorem S2_2_step_4 :
    S2_2 ∣ S2_2R4 ^ 3 - S2_2R5 := by
  have hZ : S2_2R4z ^ 3 = S2_2z * S2_2Q4z + S2_2R5z + 3 * S2_2E4z := by
    simp only [S2_2R4z, S2_2z, S2_2Q4z, S2_2R5z, S2_2E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q4, ?_⟩
  change (Polynomial.map I3 S2_2R4z) ^ 3 - Polynomial.map I3 S2_2R5z =
    S2_2 * Polynomial.map I3 S2_2Q4z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q5z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 10
noncomputable def S2_2Q5 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q5z
noncomputable def S2_2E5z : ℤ[X] := (-1) + 2 * X ^ 2 + 3 * X ^ 3 + 8 * X ^ 4 + 12 * X ^ 5 + 12 * X ^ 6 + 16 * X ^ 7 + 17 * X ^ 8 + 14 * X ^ 9 + 14 * X ^ 10 + 11 * X ^ 11 + 7 * X ^ 12 + 5 * X ^ 13 + 4 * X ^ 14 + 2 * X ^ 15 + X ^ 17

theorem S2_2_step_5 :
    S2_2 ∣ S2_2R5 ^ 3 - S2_2R6 := by
  have hZ : S2_2R5z ^ 3 = S2_2z * S2_2Q5z + S2_2R6z + 3 * S2_2E5z := by
    simp only [S2_2R5z, S2_2z, S2_2Q5z, S2_2R6z, S2_2E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q5, ?_⟩
  change (Polynomial.map I3 S2_2R5z) ^ 3 - Polynomial.map I3 S2_2R6z =
    S2_2 * Polynomial.map I3 S2_2Q5z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q6z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8 + 2 * X ^ 10
noncomputable def S2_2Q6 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q6z
noncomputable def S2_2E6z : ℤ[X] := 1 + 2 * X + 4 * X ^ 2 + 9 * X ^ 3 + 8 * X ^ 4 + 15 * X ^ 5 + 24 * X ^ 6 + 21 * X ^ 7 + 31 * X ^ 8 + 30 * X ^ 9 + 23 * X ^ 10 + 33 * X ^ 11 + 27 * X ^ 12 + 18 * X ^ 13 + 18 * X ^ 14 + 10 * X ^ 15 + 7 * X ^ 16 + 8 * X ^ 17 + 2 * X ^ 18

theorem S2_2_step_6 :
    S2_2 ∣ S2_2R6 ^ 3 - S2_2R7 := by
  have hZ : S2_2R6z ^ 3 = S2_2z * S2_2Q6z + S2_2R7z + 3 * S2_2E6z := by
    simp only [S2_2R6z, S2_2z, S2_2Q6z, S2_2R7z, S2_2E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q6, ?_⟩
  change (Polynomial.map I3 S2_2R6z) ^ 3 - Polynomial.map I3 S2_2R7z =
    S2_2 * Polynomial.map I3 S2_2Q6z
  rw [hm]
  unfold S2_2
  ring

noncomputable def S2_2Q7z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 4 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 13
noncomputable def S2_2Q7 : (ZMod 3)[X] := Polynomial.map I3 S2_2Q7z
noncomputable def S2_2E7z : ℤ[X] := (-1) - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - X ^ 7 - 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 6 * X ^ 12 - X ^ 13 + 5 * X ^ 14 + 3 * X ^ 15 + 6 * X ^ 16 + 6 * X ^ 17 + 3 * X ^ 18 + 7 * X ^ 19 + 2 * X ^ 21

theorem S2_2_step_7 :
    S2_2 ∣ S2_2R7 ^ 3 - S2_2R8 := by
  have hZ : S2_2R7z ^ 3 = S2_2z * S2_2Q7z + S2_2R8z + 3 * S2_2E7z := by
    simp only [S2_2R7z, S2_2z, S2_2Q7z, S2_2R8z, S2_2E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S2_2Q7, ?_⟩
  change (Polynomial.map I3 S2_2R7z) ^ 3 - Polynomial.map I3 S2_2R8z =
    S2_2 * Polynomial.map I3 S2_2Q7z
  rw [hm]
  unfold S2_2
  ring

theorem S2_2_chain_0 : S2_2 ∣ X ^ (3 ^ 0) - S2_2R0 := by
  have hR0 : S2_2R0 = X := by
    unfold S2_2R0
    simp [S2_2R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S2_2

theorem S2_2_chain_1 : S2_2 ∣ X ^ (3 ^ 1) - S2_2R1 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 0)
    (R := S2_2R0) (R' := S2_2R1) S2_2_chain_0 S2_2_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_2 : S2_2 ∣ X ^ (3 ^ 2) - S2_2R2 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 1)
    (R := S2_2R1) (R' := S2_2R2) S2_2_chain_1 S2_2_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_3 : S2_2 ∣ X ^ (3 ^ 3) - S2_2R3 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 2)
    (R := S2_2R2) (R' := S2_2R3) S2_2_chain_2 S2_2_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_4 : S2_2 ∣ X ^ (3 ^ 4) - S2_2R4 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 3)
    (R := S2_2R3) (R' := S2_2R4) S2_2_chain_3 S2_2_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_5 : S2_2 ∣ X ^ (3 ^ 5) - S2_2R5 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 4)
    (R := S2_2R4) (R' := S2_2R5) S2_2_chain_4 S2_2_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_6 : S2_2 ∣ X ^ (3 ^ 6) - S2_2R6 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 5)
    (R := S2_2R5) (R' := S2_2R6) S2_2_chain_5 S2_2_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_7 : S2_2 ∣ X ^ (3 ^ 7) - S2_2R7 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 6)
    (R := S2_2R6) (R' := S2_2R7) S2_2_chain_6 S2_2_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_chain_8 : S2_2 ∣ X ^ (3 ^ 8) - S2_2R8 := by
  have h := dvd_pow_three_step (f := S2_2) (n := 3 ^ 7)
    (R := S2_2R7) (R' := S2_2R8) S2_2_chain_7 S2_2_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S2_2_dvd_X_pow_sub_X : S2_2 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S2_2_chain_8
  have hR : S2_2R8 = X := by
    unfold S2_2R8
    simp [S2_2R8z]
  rw [hR] at h
  exact h

noncomputable def S2_2U1z : ℤ[X] := 2 + 2 * X + X ^ 2
noncomputable def S2_2V1z : ℤ[X] := 2 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7
noncomputable def S2_2C1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10

theorem S2_2_coprime_R1 : IsCoprime S2_2 (S2_2R1 - X) := by
  have hZ : S2_2U1z * S2_2z + S2_2V1z * (S2_2R1z - X) =
      1 + 3 * S2_2C1z := by
    simp only [S2_2U1z, S2_2V1z, S2_2z, S2_2R1z, S2_2C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_2U1z, Polynomial.map I3 S2_2V1z, hm⟩

theorem S2_2_coprime_1 : IsCoprime S2_2 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S2_2_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S2_2R1 - X) + S2_2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_2_coprime_R1

noncomputable def S2_2U2z : ℤ[X] := 2 + X + 2 * X ^ 3 + X ^ 4 + X ^ 5
noncomputable def S2_2V2z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6
noncomputable def S2_2C2z : ℤ[X] := 1 + 2 * X + X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 6 * X ^ 8 + 5 * X ^ 9 + 3 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13

theorem S2_2_coprime_R2 : IsCoprime S2_2 (S2_2R2 - X) := by
  have hZ : S2_2U2z * S2_2z + S2_2V2z * (S2_2R2z - X) =
      1 + 3 * S2_2C2z := by
    simp only [S2_2U2z, S2_2V2z, S2_2z, S2_2R2z, S2_2C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_2U2z, Polynomial.map I3 S2_2V2z, hm⟩

theorem S2_2_coprime_2 : IsCoprime S2_2 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S2_2_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S2_2R2 - X) + S2_2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_2_coprime_R2

noncomputable def S2_2U4z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 5
noncomputable def S2_2V4z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6
noncomputable def S2_2C4z : ℤ[X] := 1 + 2 * X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 3 * X ^ 7 + 4 * X ^ 8 + 5 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13

theorem S2_2_coprime_R4 : IsCoprime S2_2 (S2_2R4 - X) := by
  have hZ : S2_2U4z * S2_2z + S2_2V4z * (S2_2R4z - X) =
      1 + 3 * S2_2C4z := by
    simp only [S2_2U4z, S2_2V4z, S2_2z, S2_2R4z, S2_2C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S2_2U4z, Polynomial.map I3 S2_2V4z, hm⟩

theorem S2_2_coprime_4 : IsCoprime S2_2 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S2_2_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S2_2R4 - X) + S2_2 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S2_2_coprime_R4

theorem S2_2_irreducible : Irreducible S2_2 := by
  refine irreducible_of_rabin3 (f := S2_2) S2_2_deg (by norm_num : 0 < 8)
    S2_2_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S2_2_coprime_1
  · simpa using S2_2_coprime_2
  · norm_num at hm
  · simpa using S2_2_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S3_0z : ℤ[X] := 1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8
noncomputable def S3_0 : (ZMod 3)[X] := Polynomial.map I3 S3_0z

theorem S3_0z_monic : S3_0z.Monic := by
  unfold S3_0z
  rw [show (1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S3_0z_deg : S3_0z.natDegree = 8 := by
  unfold S3_0z
  compute_degree!

theorem S3_0_monic : S3_0.Monic := by
  unfold S3_0
  exact S3_0z_monic.map I3

theorem S3_0_deg : S3_0.natDegree = 8 := by
  unfold S3_0
  rw [natDegree_map_I3 S3_0z_monic, S3_0z_deg]

noncomputable def S3_0R0z : ℤ[X] := X
noncomputable def S3_0R0 : (ZMod 3)[X] := Polynomial.map I3 S3_0R0z
noncomputable def S3_0R1z : ℤ[X] := X ^ 3
noncomputable def S3_0R1 : (ZMod 3)[X] := Polynomial.map I3 S3_0R1z
noncomputable def S3_0R2z : ℤ[X] := 2 * X + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def S3_0R2 : (ZMod 3)[X] := Polynomial.map I3 S3_0R2z
noncomputable def S3_0R3z : ℤ[X] := 1 + X + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6
noncomputable def S3_0R3 : (ZMod 3)[X] := Polynomial.map I3 S3_0R3z
noncomputable def S3_0R4z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 7
noncomputable def S3_0R4 : (ZMod 3)[X] := Polynomial.map I3 S3_0R4z
noncomputable def S3_0R5z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 5
noncomputable def S3_0R5 : (ZMod 3)[X] := Polynomial.map I3 S3_0R5z
noncomputable def S3_0R6z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def S3_0R6 : (ZMod 3)[X] := Polynomial.map I3 S3_0R6z
noncomputable def S3_0R7z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 7
noncomputable def S3_0R7 : (ZMod 3)[X] := Polynomial.map I3 S3_0R7z
noncomputable def S3_0R8z : ℤ[X] := X
noncomputable def S3_0R8 : (ZMod 3)[X] := Polynomial.map I3 S3_0R8z

noncomputable def S3_0Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S3_0Q0 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q0z
noncomputable def S3_0E0z : ℤ[X] := (0 : ℤ[X])

theorem S3_0_step_0 :
    S3_0 ∣ S3_0R0 ^ 3 - S3_0R1 := by
  have hZ : S3_0R0z ^ 3 = S3_0z * S3_0Q0z + S3_0R1z + 3 * S3_0E0z := by
    simp only [S3_0R0z, S3_0z, S3_0Q0z, S3_0R1z, S3_0E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q0, ?_⟩
  change (Polynomial.map I3 S3_0R0z) ^ 3 - Polynomial.map I3 S3_0R1z =
    S3_0 * Polynomial.map I3 S3_0Q0z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q1z : ℤ[X] := X
noncomputable def S3_0Q1 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q1z
noncomputable def S3_0E1z : ℤ[X] := -X - X ^ 4 - X ^ 5 - X ^ 6

theorem S3_0_step_1 :
    S3_0 ∣ S3_0R1 ^ 3 - S3_0R2 := by
  have hZ : S3_0R1z ^ 3 = S3_0z * S3_0Q1z + S3_0R2z + 3 * S3_0E1z := by
    simp only [S3_0R1z, S3_0z, S3_0Q1z, S3_0R2z, S3_0E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q1, ?_⟩
  change (Polynomial.map I3 S3_0R1z) ^ 3 - Polynomial.map I3 S3_0R2z =
    S3_0 * Polynomial.map I3 S3_0Q1z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q2z : ℤ[X] := 2 + 2 * X + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 10
noncomputable def S3_0Q2 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q2z
noncomputable def S3_0E2z : ℤ[X] := (-1) - X + 2 * X ^ 3 - 3 * X ^ 4 - 4 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 8 * X ^ 11 + 5 * X ^ 12 + 5 * X ^ 13 + 5 * X ^ 14 + 3 * X ^ 15 + 3 * X ^ 16 + X ^ 17

theorem S3_0_step_2 :
    S3_0 ∣ S3_0R2 ^ 3 - S3_0R3 := by
  have hZ : S3_0R2z ^ 3 = S3_0z * S3_0Q2z + S3_0R3z + 3 * S3_0E2z := by
    simp only [S3_0R2z, S3_0z, S3_0Q2z, S3_0R3z, S3_0E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q2, ?_⟩
  change (Polynomial.map I3 S3_0R2z) ^ 3 - Polynomial.map I3 S3_0R3z =
    S3_0 * Polynomial.map I3 S3_0Q2z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q3z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 10
noncomputable def S3_0Q3 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q3z
noncomputable def S3_0E3z : ℤ[X] := X - X ^ 3 + 4 * X ^ 5 + 5 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 9 * X ^ 9 + 13 * X ^ 10 + 11 * X ^ 11 + 7 * X ^ 12 + 8 * X ^ 13 + 11 * X ^ 14 + 10 * X ^ 15 + 6 * X ^ 16 + 2 * X ^ 17

theorem S3_0_step_3 :
    S3_0 ∣ S3_0R3 ^ 3 - S3_0R4 := by
  have hZ : S3_0R3z ^ 3 = S3_0z * S3_0Q3z + S3_0R4z + 3 * S3_0E3z := by
    simp only [S3_0R3z, S3_0z, S3_0Q3z, S3_0R4z, S3_0E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q3, ?_⟩
  change (Polynomial.map I3 S3_0R3z) ^ 3 - Polynomial.map I3 S3_0R4z =
    S3_0 * Polynomial.map I3 S3_0Q3z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q4z : ℤ[X] := 2 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 13
noncomputable def S3_0Q4 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q4z
noncomputable def S3_0E4z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 - 2 * X ^ 6 + 3 * X ^ 8 + 8 * X ^ 9 + 9 * X ^ 10 + 6 * X ^ 11 + 4 * X ^ 12 + 5 * X ^ 13 + 6 * X ^ 14 + 3 * X ^ 15 + X ^ 17 + X ^ 18

theorem S3_0_step_4 :
    S3_0 ∣ S3_0R4 ^ 3 - S3_0R5 := by
  have hZ : S3_0R4z ^ 3 = S3_0z * S3_0Q4z + S3_0R5z + 3 * S3_0E4z := by
    simp only [S3_0R4z, S3_0z, S3_0Q4z, S3_0R5z, S3_0E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q4, ?_⟩
  change (Polynomial.map I3 S3_0R4z) ^ 3 - Polynomial.map I3 S3_0R5z =
    S3_0 * Polynomial.map I3 S3_0Q4z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q5z : ℤ[X] := 2 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7
noncomputable def S3_0Q5 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q5z
noncomputable def S3_0E5z : ℤ[X] := (-1) + X + 5 * X ^ 2 + 9 * X ^ 3 + 10 * X ^ 4 + 6 * X ^ 5 + 4 * X ^ 6 + 5 * X ^ 7 + 6 * X ^ 8 + 3 * X ^ 9 + X ^ 11 + X ^ 12

theorem S3_0_step_5 :
    S3_0 ∣ S3_0R5 ^ 3 - S3_0R6 := by
  have hZ : S3_0R5z ^ 3 = S3_0z * S3_0Q5z + S3_0R6z + 3 * S3_0E5z := by
    simp only [S3_0R5z, S3_0z, S3_0Q5z, S3_0R6z, S3_0E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q5, ?_⟩
  change (Polynomial.map I3 S3_0R5z) ^ 3 - Polynomial.map I3 S3_0R6z =
    S3_0 * Polynomial.map I3 S3_0Q5z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q6z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 13
noncomputable def S3_0Q6 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q6z
noncomputable def S3_0E6z : ℤ[X] := 2 + 7 * X + 11 * X ^ 2 + 18 * X ^ 3 + 21 * X ^ 4 + 20 * X ^ 5 + 26 * X ^ 6 + 28 * X ^ 7 + 30 * X ^ 8 + 30 * X ^ 9 + 26 * X ^ 10 + 22 * X ^ 11 + 17 * X ^ 12 + 15 * X ^ 13 + 11 * X ^ 14 + 9 * X ^ 15 + 5 * X ^ 16 + 3 * X ^ 17 + X ^ 18 + 2 * X ^ 19 + X ^ 20

theorem S3_0_step_6 :
    S3_0 ∣ S3_0R6 ^ 3 - S3_0R7 := by
  have hZ : S3_0R6z ^ 3 = S3_0z * S3_0Q6z + S3_0R7z + 3 * S3_0E6z := by
    simp only [S3_0R6z, S3_0z, S3_0Q6z, S3_0R7z, S3_0E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q6, ?_⟩
  change (Polynomial.map I3 S3_0R6z) ^ 3 - Polynomial.map I3 S3_0R7z =
    S3_0 * Polynomial.map I3 S3_0Q6z
  rw [hm]
  unfold S3_0
  ring

noncomputable def S3_0Q7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + X ^ 13
noncomputable def S3_0Q7 : (ZMod 3)[X] := Polynomial.map I3 S3_0Q7z
noncomputable def S3_0E7z : ℤ[X] := 2 + 3 * X + 10 * X ^ 2 + 11 * X ^ 3 + 12 * X ^ 4 + 14 * X ^ 5 + 10 * X ^ 6 + 16 * X ^ 7 + 11 * X ^ 8 + 13 * X ^ 9 + 11 * X ^ 10 + 4 * X ^ 11 + 7 * X ^ 12 + X ^ 13 + 4 * X ^ 14 + 2 * X ^ 15 + X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19

theorem S3_0_step_7 :
    S3_0 ∣ S3_0R7 ^ 3 - S3_0R8 := by
  have hZ : S3_0R7z ^ 3 = S3_0z * S3_0Q7z + S3_0R8z + 3 * S3_0E7z := by
    simp only [S3_0R7z, S3_0z, S3_0Q7z, S3_0R8z, S3_0E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S3_0Q7, ?_⟩
  change (Polynomial.map I3 S3_0R7z) ^ 3 - Polynomial.map I3 S3_0R8z =
    S3_0 * Polynomial.map I3 S3_0Q7z
  rw [hm]
  unfold S3_0
  ring

theorem S3_0_chain_0 : S3_0 ∣ X ^ (3 ^ 0) - S3_0R0 := by
  have hR0 : S3_0R0 = X := by
    unfold S3_0R0
    simp [S3_0R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S3_0

theorem S3_0_chain_1 : S3_0 ∣ X ^ (3 ^ 1) - S3_0R1 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 0)
    (R := S3_0R0) (R' := S3_0R1) S3_0_chain_0 S3_0_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_2 : S3_0 ∣ X ^ (3 ^ 2) - S3_0R2 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 1)
    (R := S3_0R1) (R' := S3_0R2) S3_0_chain_1 S3_0_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_3 : S3_0 ∣ X ^ (3 ^ 3) - S3_0R3 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 2)
    (R := S3_0R2) (R' := S3_0R3) S3_0_chain_2 S3_0_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_4 : S3_0 ∣ X ^ (3 ^ 4) - S3_0R4 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 3)
    (R := S3_0R3) (R' := S3_0R4) S3_0_chain_3 S3_0_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_5 : S3_0 ∣ X ^ (3 ^ 5) - S3_0R5 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 4)
    (R := S3_0R4) (R' := S3_0R5) S3_0_chain_4 S3_0_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_6 : S3_0 ∣ X ^ (3 ^ 6) - S3_0R6 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 5)
    (R := S3_0R5) (R' := S3_0R6) S3_0_chain_5 S3_0_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_7 : S3_0 ∣ X ^ (3 ^ 7) - S3_0R7 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 6)
    (R := S3_0R6) (R' := S3_0R7) S3_0_chain_6 S3_0_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_chain_8 : S3_0 ∣ X ^ (3 ^ 8) - S3_0R8 := by
  have h := dvd_pow_three_step (f := S3_0) (n := 3 ^ 7)
    (R := S3_0R7) (R' := S3_0R8) S3_0_chain_7 S3_0_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S3_0_dvd_X_pow_sub_X : S3_0 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S3_0_chain_8
  have hR : S3_0R8 = X := by
    unfold S3_0R8
    simp [S3_0R8z]
  rw [hR] at h
  exact h

noncomputable def S3_0U1z : ℤ[X] := 1
noncomputable def S3_0V1z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5
noncomputable def S3_0C1z : ℤ[X] := X ^ 5 + X ^ 8

theorem S3_0_coprime_R1 : IsCoprime S3_0 (S3_0R1 - X) := by
  have hZ : S3_0U1z * S3_0z + S3_0V1z * (S3_0R1z - X) =
      1 + 3 * S3_0C1z := by
    simp only [S3_0U1z, S3_0V1z, S3_0z, S3_0R1z, S3_0C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S3_0U1z, Polynomial.map I3 S3_0V1z, hm⟩

theorem S3_0_coprime_1 : IsCoprime S3_0 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S3_0_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S3_0R1 - X) + S3_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S3_0_coprime_R1

noncomputable def S3_0U2z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5
noncomputable def S3_0V2z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def S3_0C2z : ℤ[X] := X ^ 2 + X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + 4 * X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13

theorem S3_0_coprime_R2 : IsCoprime S3_0 (S3_0R2 - X) := by
  have hZ : S3_0U2z * S3_0z + S3_0V2z * (S3_0R2z - X) =
      1 + 3 * S3_0C2z := by
    simp only [S3_0U2z, S3_0V2z, S3_0z, S3_0R2z, S3_0C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S3_0U2z, Polynomial.map I3 S3_0V2z, hm⟩

theorem S3_0_coprime_2 : IsCoprime S3_0 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S3_0_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S3_0R2 - X) + S3_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S3_0_coprime_R2

noncomputable def S3_0U4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6
noncomputable def S3_0V4z : ℤ[X] := 2 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def S3_0C4z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 5 * X ^ 8 + 6 * X ^ 9 + 5 * X ^ 10 + 3 * X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14

theorem S3_0_coprime_R4 : IsCoprime S3_0 (S3_0R4 - X) := by
  have hZ : S3_0U4z * S3_0z + S3_0V4z * (S3_0R4z - X) =
      1 + 3 * S3_0C4z := by
    simp only [S3_0U4z, S3_0V4z, S3_0z, S3_0R4z, S3_0C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S3_0U4z, Polynomial.map I3 S3_0V4z, hm⟩

theorem S3_0_coprime_4 : IsCoprime S3_0 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S3_0_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S3_0R4 - X) + S3_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S3_0_coprime_R4

theorem S3_0_irreducible : Irreducible S3_0 := by
  refine irreducible_of_rabin3 (f := S3_0) S3_0_deg (by norm_num : 0 < 8)
    S3_0_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S3_0_coprime_1
  · simpa using S3_0_coprime_2
  · norm_num at hm
  · simpa using S3_0_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def S4_0z : ℤ[X] := 2 + 2 * X ^ 6 + X ^ 8
noncomputable def S4_0 : (ZMod 3)[X] := Polynomial.map I3 S4_0z

theorem S4_0z_monic : S4_0z.Monic := by
  unfold S4_0z
  rw [show (2 + 2 * X ^ 6 + X ^ 8 : ℤ[X]) = X ^ 8 + (2 + 2 * X ^ 6) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem S4_0z_deg : S4_0z.natDegree = 8 := by
  unfold S4_0z
  compute_degree!

theorem S4_0_monic : S4_0.Monic := by
  unfold S4_0
  exact S4_0z_monic.map I3

theorem S4_0_deg : S4_0.natDegree = 8 := by
  unfold S4_0
  rw [natDegree_map_I3 S4_0z_monic, S4_0z_deg]

noncomputable def S4_0R0z : ℤ[X] := X
noncomputable def S4_0R0 : (ZMod 3)[X] := Polynomial.map I3 S4_0R0z
noncomputable def S4_0R1z : ℤ[X] := X ^ 3
noncomputable def S4_0R1 : (ZMod 3)[X] := Polynomial.map I3 S4_0R1z
noncomputable def S4_0R2z : ℤ[X] := X + X ^ 7
noncomputable def S4_0R2 : (ZMod 3)[X] := Polynomial.map I3 S4_0R2z
noncomputable def S4_0R3z : ℤ[X] := X + X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7
noncomputable def S4_0R3 : (ZMod 3)[X] := Polynomial.map I3 S4_0R3z
noncomputable def S4_0R4z : ℤ[X] := 2 * X
noncomputable def S4_0R4 : (ZMod 3)[X] := Polynomial.map I3 S4_0R4z
noncomputable def S4_0R5z : ℤ[X] := 2 * X ^ 3
noncomputable def S4_0R5 : (ZMod 3)[X] := Polynomial.map I3 S4_0R5z
noncomputable def S4_0R6z : ℤ[X] := 2 * X + 2 * X ^ 7
noncomputable def S4_0R6 : (ZMod 3)[X] := Polynomial.map I3 S4_0R6z
noncomputable def S4_0R7z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 5 + X ^ 7
noncomputable def S4_0R7 : (ZMod 3)[X] := Polynomial.map I3 S4_0R7z
noncomputable def S4_0R8z : ℤ[X] := X
noncomputable def S4_0R8 : (ZMod 3)[X] := Polynomial.map I3 S4_0R8z

noncomputable def S4_0Q0z : ℤ[X] := (0 : ℤ[X])
noncomputable def S4_0Q0 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q0z
noncomputable def S4_0E0z : ℤ[X] := (0 : ℤ[X])

theorem S4_0_step_0 :
    S4_0 ∣ S4_0R0 ^ 3 - S4_0R1 := by
  have hZ : S4_0R0z ^ 3 = S4_0z * S4_0Q0z + S4_0R1z + 3 * S4_0E0z := by
    simp only [S4_0R0z, S4_0z, S4_0Q0z, S4_0R1z, S4_0E0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q0, ?_⟩
  change (Polynomial.map I3 S4_0R0z) ^ 3 - Polynomial.map I3 S4_0R1z =
    S4_0 * Polynomial.map I3 S4_0Q0z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q1z : ℤ[X] := X
noncomputable def S4_0Q1 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q1z
noncomputable def S4_0E1z : ℤ[X] := -X - X ^ 7

theorem S4_0_step_1 :
    S4_0 ∣ S4_0R1 ^ 3 - S4_0R2 := by
  have hZ : S4_0R1z ^ 3 = S4_0z * S4_0Q1z + S4_0R2z + 3 * S4_0E1z := by
    simp only [S4_0R1z, S4_0z, S4_0Q1z, S4_0R2z, S4_0E1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q1, ?_⟩
  change (Polynomial.map I3 S4_0R1z) ^ 3 - Polynomial.map I3 S4_0R2z =
    S4_0 * Polynomial.map I3 S4_0Q1z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q2z : ℤ[X] := X + 2 * X ^ 5 + X ^ 7 + X ^ 9 + X ^ 11 + X ^ 13
noncomputable def S4_0Q2 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q2z
noncomputable def S4_0E2z : ℤ[X] := -X - 2 * X ^ 5 - 2 * X ^ 7 - 2 * X ^ 11 - 2 * X ^ 13 - X ^ 17 - X ^ 19

theorem S4_0_step_2 :
    S4_0 ∣ S4_0R2 ^ 3 - S4_0R3 := by
  have hZ : S4_0R2z ^ 3 = S4_0z * S4_0Q2z + S4_0R3z + 3 * S4_0E2z := by
    simp only [S4_0R2z, S4_0z, S4_0Q2z, S4_0R3z, S4_0E2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q2, ?_⟩
  change (Polynomial.map I3 S4_0R2z) ^ 3 - Polynomial.map I3 S4_0R3z =
    S4_0 * Polynomial.map I3 S4_0Q2z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q3z : ℤ[X] := 2 * X + 2 * X ^ 3 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 13
noncomputable def S4_0Q3 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q3z
noncomputable def S4_0E3z : ℤ[X] := -2 * X - X ^ 3 + X ^ 5 + X ^ 7 + 3 * X ^ 9 + 8 * X ^ 11 + 12 * X ^ 13 + 13 * X ^ 15 + 10 * X ^ 17 + 6 * X ^ 19 + 2 * X ^ 21

theorem S4_0_step_3 :
    S4_0 ∣ S4_0R3 ^ 3 - S4_0R4 := by
  have hZ : S4_0R3z ^ 3 = S4_0z * S4_0Q3z + S4_0R4z + 3 * S4_0E3z := by
    simp only [S4_0R3z, S4_0z, S4_0Q3z, S4_0R4z, S4_0E3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q3, ?_⟩
  change (Polynomial.map I3 S4_0R3z) ^ 3 - Polynomial.map I3 S4_0R4z =
    S4_0 * Polynomial.map I3 S4_0Q3z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q4z : ℤ[X] := (0 : ℤ[X])
noncomputable def S4_0Q4 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q4z
noncomputable def S4_0E4z : ℤ[X] := 2 * X ^ 3

theorem S4_0_step_4 :
    S4_0 ∣ S4_0R4 ^ 3 - S4_0R5 := by
  have hZ : S4_0R4z ^ 3 = S4_0z * S4_0Q4z + S4_0R5z + 3 * S4_0E4z := by
    simp only [S4_0R4z, S4_0z, S4_0Q4z, S4_0R5z, S4_0E4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q4, ?_⟩
  change (Polynomial.map I3 S4_0R4z) ^ 3 - Polynomial.map I3 S4_0R5z =
    S4_0 * Polynomial.map I3 S4_0Q4z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q5z : ℤ[X] := 2 * X
noncomputable def S4_0Q5 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q5z
noncomputable def S4_0E5z : ℤ[X] := -2 * X - 2 * X ^ 7 + 2 * X ^ 9

theorem S4_0_step_5 :
    S4_0 ∣ S4_0R5 ^ 3 - S4_0R6 := by
  have hZ : S4_0R5z ^ 3 = S4_0z * S4_0Q5z + S4_0R6z + 3 * S4_0E5z := by
    simp only [S4_0R5z, S4_0z, S4_0Q5z, S4_0R6z, S4_0E5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q5, ?_⟩
  change (Polynomial.map I3 S4_0R5z) ^ 3 - Polynomial.map I3 S4_0R6z =
    S4_0 * Polynomial.map I3 S4_0Q5z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q6z : ℤ[X] := 2 * X + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + 2 * X ^ 13
noncomputable def S4_0Q6 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q6z
noncomputable def S4_0E6z : ℤ[X] := -2 * X + 2 * X ^ 3 - X ^ 5 - 3 * X ^ 7 + 6 * X ^ 9 - 2 * X ^ 11 - 3 * X ^ 13 + 6 * X ^ 15 - 2 * X ^ 17 - 2 * X ^ 19 + 2 * X ^ 21

theorem S4_0_step_6 :
    S4_0 ∣ S4_0R6 ^ 3 - S4_0R7 := by
  have hZ : S4_0R6z ^ 3 = S4_0z * S4_0Q6z + S4_0R7z + 3 * S4_0E6z := by
    simp only [S4_0R6z, S4_0z, S4_0Q6z, S4_0R7z, S4_0E6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q6, ?_⟩
  change (Polynomial.map I3 S4_0R6z) ^ 3 - Polynomial.map I3 S4_0R7z =
    S4_0 * Polynomial.map I3 S4_0Q6z
  rw [hm]
  unfold S4_0
  ring

noncomputable def S4_0Q7z : ℤ[X] := X + X ^ 3 + 2 * X ^ 7 + X ^ 9 + X ^ 11 + X ^ 13
noncomputable def S4_0Q7 : (ZMod 3)[X] := Polynomial.map I3 S4_0Q7z
noncomputable def S4_0E7z : ℤ[X] := -X + 2 * X ^ 3 + 8 * X ^ 5 + 10 * X ^ 7 + 13 * X ^ 9 + 13 * X ^ 11 + 8 * X ^ 13 + 5 * X ^ 15 + 2 * X ^ 17

theorem S4_0_step_7 :
    S4_0 ∣ S4_0R7 ^ 3 - S4_0R8 := by
  have hZ : S4_0R7z ^ 3 = S4_0z * S4_0Q7z + S4_0R8z + 3 * S4_0E7z := by
    simp only [S4_0R7z, S4_0z, S4_0Q7z, S4_0R8z, S4_0E7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨S4_0Q7, ?_⟩
  change (Polynomial.map I3 S4_0R7z) ^ 3 - Polynomial.map I3 S4_0R8z =
    S4_0 * Polynomial.map I3 S4_0Q7z
  rw [hm]
  unfold S4_0
  ring

theorem S4_0_chain_0 : S4_0 ∣ X ^ (3 ^ 0) - S4_0R0 := by
  have hR0 : S4_0R0 = X := by
    unfold S4_0R0
    simp [S4_0R0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero S4_0

theorem S4_0_chain_1 : S4_0 ∣ X ^ (3 ^ 1) - S4_0R1 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 0)
    (R := S4_0R0) (R' := S4_0R1) S4_0_chain_0 S4_0_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_2 : S4_0 ∣ X ^ (3 ^ 2) - S4_0R2 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 1)
    (R := S4_0R1) (R' := S4_0R2) S4_0_chain_1 S4_0_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_3 : S4_0 ∣ X ^ (3 ^ 3) - S4_0R3 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 2)
    (R := S4_0R2) (R' := S4_0R3) S4_0_chain_2 S4_0_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_4 : S4_0 ∣ X ^ (3 ^ 4) - S4_0R4 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 3)
    (R := S4_0R3) (R' := S4_0R4) S4_0_chain_3 S4_0_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_5 : S4_0 ∣ X ^ (3 ^ 5) - S4_0R5 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 4)
    (R := S4_0R4) (R' := S4_0R5) S4_0_chain_4 S4_0_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_6 : S4_0 ∣ X ^ (3 ^ 6) - S4_0R6 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 5)
    (R := S4_0R5) (R' := S4_0R6) S4_0_chain_5 S4_0_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_7 : S4_0 ∣ X ^ (3 ^ 7) - S4_0R7 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 6)
    (R := S4_0R6) (R' := S4_0R7) S4_0_chain_6 S4_0_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_chain_8 : S4_0 ∣ X ^ (3 ^ 8) - S4_0R8 := by
  have h := dvd_pow_three_step (f := S4_0) (n := 3 ^ 7)
    (R := S4_0R7) (R' := S4_0R8) S4_0_chain_7 S4_0_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem S4_0_dvd_X_pow_sub_X : S4_0 ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := S4_0_chain_8
  have hR : S4_0R8 = X := by
    unfold S4_0R8
    simp [S4_0R8z]
  rw [hR] at h
  exact h

noncomputable def S4_0U1z : ℤ[X] := 2
noncomputable def S4_0V1z : ℤ[X] := X ^ 5
noncomputable def S4_0C1z : ℤ[X] := 1 + X ^ 6 + X ^ 8

theorem S4_0_coprime_R1 : IsCoprime S4_0 (S4_0R1 - X) := by
  have hZ : S4_0U1z * S4_0z + S4_0V1z * (S4_0R1z - X) =
      1 + 3 * S4_0C1z := by
    simp only [S4_0U1z, S4_0V1z, S4_0z, S4_0R1z, S4_0C1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S4_0U1z, Polynomial.map I3 S4_0V1z, hm⟩

theorem S4_0_coprime_1 : IsCoprime S4_0 (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := S4_0_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (S4_0R1 - X) + S4_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S4_0_coprime_R1

noncomputable def S4_0U2z : ℤ[X] := 2 + X ^ 6
noncomputable def S4_0V2z : ℤ[X] := X + X ^ 5 + 2 * X ^ 7
noncomputable def S4_0C2z : ℤ[X] := 1 + 2 * X ^ 6 + X ^ 8 + X ^ 12 + X ^ 14

theorem S4_0_coprime_R2 : IsCoprime S4_0 (S4_0R2 - X) := by
  have hZ : S4_0U2z * S4_0z + S4_0V2z * (S4_0R2z - X) =
      1 + 3 * S4_0C2z := by
    simp only [S4_0U2z, S4_0V2z, S4_0z, S4_0R2z, S4_0C2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S4_0U2z, Polynomial.map I3 S4_0V2z, hm⟩

theorem S4_0_coprime_2 : IsCoprime S4_0 (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := S4_0_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (S4_0R2 - X) + S4_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S4_0_coprime_R2

noncomputable def S4_0U4z : ℤ[X] := 2
noncomputable def S4_0V4z : ℤ[X] := 2 * X ^ 5 + X ^ 7
noncomputable def S4_0C4z : ℤ[X] := 1 + 2 * X ^ 6 + X ^ 8

theorem S4_0_coprime_R4 : IsCoprime S4_0 (S4_0R4 - X) := by
  have hZ : S4_0U4z * S4_0z + S4_0V4z * (S4_0R4z - X) =
      1 + 3 * S4_0C4z := by
    simp only [S4_0U4z, S4_0V4z, S4_0z, S4_0R4z, S4_0C4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 S4_0U4z, Polynomial.map I3 S4_0V4z, hm⟩

theorem S4_0_coprime_4 : IsCoprime S4_0 (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := S4_0_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (S4_0R4 - X) + S4_0 * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact S4_0_coprime_R4

theorem S4_0_irreducible : Irreducible S4_0 := by
  refine irreducible_of_rabin3 (f := S4_0) S4_0_deg (by norm_num : 0 < 8)
    S4_0_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using S4_0_coprime_1
  · simpa using S4_0_coprime_2
  · norm_num at hm
  · simpa using S4_0_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

end FormalDerivativeParity
