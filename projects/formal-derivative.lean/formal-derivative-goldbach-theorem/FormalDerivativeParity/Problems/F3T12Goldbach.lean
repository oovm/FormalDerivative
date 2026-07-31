import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import FormalDerivativeParity.Problems.F3RabinCriterion

/-!
# $T^{12}$ 的 $(11,12)$ 双不可约表示（Rabin 证书）

目标 $F=T^{12}$（$H=T^4$ 的立方）。显式给出
$$P=T^{11}+2T^9+T^8+2T^7+T^5+1,\qquad Q=T^{12}-P,$$
并用 Rabin 余式链 + Bézout 互素见证证明 $P$（11 次）与 $Q$（12 次）都不可约。
这是 $h=4$ 窗口的首个机器验证双不可约表示。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable def Az : ℤ[X] := 1 + X ^ 5 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 11
noncomputable def A : (ZMod 3)[X] := Polynomial.map I3 Az

theorem Az_monic : Az.Monic := by
  unfold Az
  rw [show (1 + X ^ 5 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 11 : ℤ[X]) = X ^ 11 + (1 + X ^ 5 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Az_deg : Az.natDegree = 11 := by
  unfold Az
  compute_degree!

theorem A_monic : A.Monic := by
  unfold A
  exact Az_monic.map I3

theorem A_deg : A.natDegree = 11 := by
  unfold A
  rw [natDegree_map_I3 Az_monic, Az_deg]

noncomputable def AR0z : ℤ[X] := X
noncomputable def AR0 : (ZMod 3)[X] := Polynomial.map I3 AR0z
noncomputable def AR1z : ℤ[X] := X ^ 3
noncomputable def AR1 : (ZMod 3)[X] := Polynomial.map I3 AR1z
noncomputable def AR2z : ℤ[X] := X ^ 9
noncomputable def AR2 : (ZMod 3)[X] := Polynomial.map I3 AR2z
noncomputable def AR3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10
noncomputable def AR3 : (ZMod 3)[X] := Polynomial.map I3 AR3z
noncomputable def AR4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + X ^ 5 + X ^ 10
noncomputable def AR4 : (ZMod 3)[X] := Polynomial.map I3 AR4z
noncomputable def AR5z : ℤ[X] := 1 + 2 * X + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def AR5 : (ZMod 3)[X] := Polynomial.map I3 AR5z
noncomputable def AR6z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10
noncomputable def AR6 : (ZMod 3)[X] := Polynomial.map I3 AR6z
noncomputable def AR7z : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 10
noncomputable def AR7 : (ZMod 3)[X] := Polynomial.map I3 AR7z
noncomputable def AR8z : ℤ[X] := 2 + 2 * X + X ^ 3 + 2 * X ^ 6 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10
noncomputable def AR8 : (ZMod 3)[X] := Polynomial.map I3 AR8z
noncomputable def AR9z : ℤ[X] := X + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 10
noncomputable def AR9 : (ZMod 3)[X] := Polynomial.map I3 AR9z
noncomputable def AR10z : ℤ[X] := 2 + X + 2 * X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9
noncomputable def AR10 : (ZMod 3)[X] := Polynomial.map I3 AR10z
noncomputable def AR11z : ℤ[X] := X
noncomputable def AR11 : (ZMod 3)[X] := Polynomial.map I3 AR11z

noncomputable def AQ0z : ℤ[X] := (0 : ℤ[X])
noncomputable def AQ0 : (ZMod 3)[X] := Polynomial.map I3 AQ0z
noncomputable def AE0z : ℤ[X] := (0 : ℤ[X])

theorem A_step_0 :
    A ∣ AR0 ^ 3 - AR1 := by
  have hZ : AR0z ^ 3 = Az * AQ0z + AR1z + 3 * AE0z := by
    simp only [AR0z, Az, AQ0z, AR1z, AE0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ0, ?_⟩
  change (Polynomial.map I3 AR0z) ^ 3 - Polynomial.map I3 AR1z =
    A * Polynomial.map I3 AQ0z
  rw [hm]
  unfold A
  ring

noncomputable def AQ1z : ℤ[X] := (0 : ℤ[X])
noncomputable def AQ1 : (ZMod 3)[X] := Polynomial.map I3 AQ1z
noncomputable def AE1z : ℤ[X] := (0 : ℤ[X])

theorem A_step_1 :
    A ∣ AR1 ^ 3 - AR2 := by
  have hZ : AR1z ^ 3 = Az * AQ1z + AR2z + 3 * AE1z := by
    simp only [AR1z, Az, AQ1z, AR2z, AE1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ1, ?_⟩
  change (Polynomial.map I3 AR1z) ^ 3 - Polynomial.map I3 AR2z =
    A * Polynomial.map I3 AQ1z
  rw [hm]
  unfold A
  ring

noncomputable def AQ2z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 5 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 16
noncomputable def AQ2 : (ZMod 3)[X] := Polynomial.map I3 AQ2z
noncomputable def AE2z : ℤ[X] := (-1) - X ^ 2 - X ^ 5 - 2 * X ^ 7 - X ^ 8 - 3 * X ^ 9 - 2 * X ^ 10 - 2 * X ^ 11 - 2 * X ^ 12 - 2 * X ^ 13 - 2 * X ^ 14 - 2 * X ^ 16 - X ^ 17 - 2 * X ^ 18 - 2 * X ^ 19 - 3 * X ^ 20 - 3 * X ^ 21 - 2 * X ^ 22 - 2 * X ^ 23 - X ^ 24 - X ^ 25

theorem A_step_2 :
    A ∣ AR2 ^ 3 - AR3 := by
  have hZ : AR2z ^ 3 = Az * AQ2z + AR3z + 3 * AE2z := by
    simp only [AR2z, Az, AQ2z, AR3z, AE2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ2, ?_⟩
  change (Polynomial.map I3 AR2z) ^ 3 - Polynomial.map I3 AR3z =
    A * Polynomial.map I3 AQ2z
  rw [hm]
  unfold A
  ring

noncomputable def AQ3z : ℤ[X] := 1 + X + X ^ 3 + X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 11 + X ^ 14 + X ^ 15 + 2 * X ^ 17 + 2 * X ^ 19
noncomputable def AQ3 : (ZMod 3)[X] := Polynomial.map I3 AQ3z
noncomputable def AE3z : ℤ[X] := 2 - X + 4 * X ^ 2 - X ^ 3 + 2 * X ^ 4 - X ^ 5 + 7 * X ^ 7 + 6 * X ^ 8 + 15 * X ^ 9 + 14 * X ^ 10 + 9 * X ^ 11 + 8 * X ^ 12 + X ^ 13 + 8 * X ^ 14 + 14 * X ^ 15 + 26 * X ^ 16 + 38 * X ^ 17 + 35 * X ^ 18 + 30 * X ^ 19 + 19 * X ^ 20 + 10 * X ^ 21 + 10 * X ^ 22 + 15 * X ^ 23 + 24 * X ^ 24 + 31 * X ^ 25 + 29 * X ^ 26 + 26 * X ^ 27 + 14 * X ^ 28 + 8 * X ^ 29 + 2 * X ^ 30

theorem A_step_3 :
    A ∣ AR3 ^ 3 - AR4 := by
  have hZ : AR3z ^ 3 = Az * AQ3z + AR4z + 3 * AE3z := by
    simp only [AR3z, Az, AQ3z, AR4z, AE3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ3, ?_⟩
  change (Polynomial.map I3 AR3z) ^ 3 - Polynomial.map I3 AR4z =
    A * Polynomial.map I3 AQ3z
  rw [hm]
  unfold A
  ring

noncomputable def AQ4z : ℤ[X] := X + X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 8 + X ^ 12 + X ^ 14 + 2 * X ^ 15 + 2 * X ^ 16 + X ^ 17 + X ^ 19
noncomputable def AQ4 : (ZMod 3)[X] := Polynomial.map I3 AQ4z
noncomputable def AE4z : ℤ[X] := X + 4 * X ^ 2 + 4 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 + 7 * X ^ 6 + 12 * X ^ 7 + 2 * X ^ 8 + 10 * X ^ 9 + 9 * X ^ 11 + X ^ 12 + 4 * X ^ 13 + 6 * X ^ 14 + 6 * X ^ 16 - 2 * X ^ 17 + 4 * X ^ 18 - 2 * X ^ 19 + X ^ 20 - 2 * X ^ 22 - X ^ 23 - 3 * X ^ 24 - X ^ 25 - 2 * X ^ 26 - X ^ 27 - X ^ 28

theorem A_step_4 :
    A ∣ AR4 ^ 3 - AR5 := by
  have hZ : AR4z ^ 3 = Az * AQ4z + AR5z + 3 * AE4z := by
    simp only [AR4z, Az, AQ4z, AR5z, AE4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ4, ?_⟩
  change (Polynomial.map I3 AR4z) ^ 3 - Polynomial.map I3 AR5z =
    A * Polynomial.map I3 AQ4z
  rw [hm]
  unfold A
  ring

noncomputable def AQ5z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 13
noncomputable def AQ5 : (ZMod 3)[X] := Polynomial.map I3 AQ5z
noncomputable def AE5z : ℤ[X] := X + 3 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 12 * X ^ 5 + 14 * X ^ 6 + 16 * X ^ 7 + 21 * X ^ 8 + 20 * X ^ 9 + 27 * X ^ 10 + 25 * X ^ 11 + 25 * X ^ 12 + 27 * X ^ 13 + 19 * X ^ 14 + 21 * X ^ 15 + 13 * X ^ 16 + 11 * X ^ 17 + 8 * X ^ 18 + 3 * X ^ 19 + 4 * X ^ 20 + X ^ 22

theorem A_step_5 :
    A ∣ AR5 ^ 3 - AR6 := by
  have hZ : AR5z ^ 3 = Az * AQ5z + AR6z + 3 * AE5z := by
    simp only [AR5z, Az, AQ5z, AR6z, AE5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ5, ?_⟩
  change (Polynomial.map I3 AR5z) ^ 3 - Polynomial.map I3 AR6z =
    A * Polynomial.map I3 AQ5z
  rw [hm]
  unfold A
  ring

noncomputable def AQ6z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + 2 * X ^ 13 + X ^ 14 + X ^ 15 + 2 * X ^ 17 + 2 * X ^ 19
noncomputable def AQ6 : (ZMod 3)[X] := Polynomial.map I3 AQ6z
noncomputable def AE6z : ℤ[X] := (-1) - X - X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 5 * X ^ 5 + 7 * X ^ 6 + 4 * X ^ 7 + 7 * X ^ 8 + 4 * X ^ 9 + 7 * X ^ 10 + 15 * X ^ 11 + 22 * X ^ 12 + 24 * X ^ 13 + 25 * X ^ 14 + 21 * X ^ 15 + 20 * X ^ 16 + 18 * X ^ 17 + 19 * X ^ 18 + 26 * X ^ 19 + 32 * X ^ 20 + 28 * X ^ 21 + 20 * X ^ 22 + 15 * X ^ 23 + 9 * X ^ 24 + 9 * X ^ 25 + 7 * X ^ 26 + 10 * X ^ 27 + 10 * X ^ 28 + 8 * X ^ 29 + 2 * X ^ 30

theorem A_step_6 :
    A ∣ AR6 ^ 3 - AR7 := by
  have hZ : AR6z ^ 3 = Az * AQ6z + AR7z + 3 * AE6z := by
    simp only [AR6z, Az, AQ6z, AR7z, AE6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ6, ?_⟩
  change (Polynomial.map I3 AR6z) ^ 3 - Polynomial.map I3 AR7z =
    A * Polynomial.map I3 AQ6z
  rw [hm]
  unfold A
  ring

noncomputable def AQ7z : ℤ[X] := 2 + X + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 10 + 2 * X ^ 12 + 2 * X ^ 14 + X ^ 15 + X ^ 16 + 2 * X ^ 17 + 2 * X ^ 19
noncomputable def AQ7 : (ZMod 3)[X] := Polynomial.map I3 AQ7z
noncomputable def AE7z : ℤ[X] := (-1) + 2 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 8 * X ^ 6 + 11 * X ^ 7 + 14 * X ^ 8 + 16 * X ^ 9 + 20 * X ^ 10 + 24 * X ^ 11 + 25 * X ^ 12 + 28 * X ^ 13 + 28 * X ^ 14 + 27 * X ^ 15 + 26 * X ^ 16 + 28 * X ^ 17 + 25 * X ^ 18 + 18 * X ^ 19 + 21 * X ^ 20 + 15 * X ^ 21 + 12 * X ^ 22 + 9 * X ^ 23 + 9 * X ^ 24 + 2 * X ^ 25 + X ^ 26 + 7 * X ^ 27 - 2 * X ^ 28 + 2 * X ^ 30

theorem A_step_7 :
    A ∣ AR7 ^ 3 - AR8 := by
  have hZ : AR7z ^ 3 = Az * AQ7z + AR8z + 3 * AE7z := by
    simp only [AR7z, Az, AQ7z, AR8z, AE7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ7, ?_⟩
  change (Polynomial.map I3 AR7z) ^ 3 - Polynomial.map I3 AR8z =
    A * Polynomial.map I3 AQ7z
  rw [hm]
  unfold A
  ring

noncomputable def AQ8z : ℤ[X] := 2 + 2 * X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 15 + X ^ 16 + X ^ 17 + X ^ 19
noncomputable def AQ8 : (ZMod 3)[X] := Polynomial.map I3 AQ8z
noncomputable def AE8z : ℤ[X] := 2 + 7 * X + 8 * X ^ 2 + 6 * X ^ 3 + 7 * X ^ 4 + 2 * X ^ 5 + 8 * X ^ 6 + 16 * X ^ 7 + 13 * X ^ 8 + 30 * X ^ 9 + 32 * X ^ 10 + 21 * X ^ 11 + 25 * X ^ 12 + 17 * X ^ 13 + 18 * X ^ 14 + 34 * X ^ 15 + 30 * X ^ 16 + 37 * X ^ 17 + 41 * X ^ 18 + 29 * X ^ 19 + 24 * X ^ 20 + 16 * X ^ 21 + 14 * X ^ 22 + 15 * X ^ 23 + 16 * X ^ 24 + 15 * X ^ 25 + 12 * X ^ 26 + 10 * X ^ 27 + 5 * X ^ 28 + 2 * X ^ 29

theorem A_step_8 :
    A ∣ AR8 ^ 3 - AR9 := by
  have hZ : AR8z ^ 3 = Az * AQ8z + AR9z + 3 * AE8z := by
    simp only [AR8z, Az, AQ8z, AR9z, AE8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ8, ?_⟩
  change (Polynomial.map I3 AR8z) ^ 3 - Polynomial.map I3 AR9z =
    A * Polynomial.map I3 AQ8z
  rw [hm]
  unfold A
  ring

noncomputable def AQ9z : ℤ[X] := 1 + 2 * X + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 12 + X ^ 14 + 2 * X ^ 15 + 2 * X ^ 16 + X ^ 17 + X ^ 19
noncomputable def AQ9 : (ZMod 3)[X] := Polynomial.map I3 AQ9z
noncomputable def AE9z : ℤ[X] := (-1) - X - X ^ 3 - X ^ 5 + X ^ 6 - X ^ 8 + 2 * X ^ 9 + 5 * X ^ 10 + 11 * X ^ 11 + 8 * X ^ 12 + 11 * X ^ 13 + 13 * X ^ 14 + 20 * X ^ 15 + 17 * X ^ 16 + 10 * X ^ 17 + 6 * X ^ 18 + 6 * X ^ 19 + 11 * X ^ 20 + 7 * X ^ 21 + 2 * X ^ 22 - 3 * X ^ 23 - X ^ 24 - X ^ 27 - X ^ 28

theorem A_step_9 :
    A ∣ AR9 ^ 3 - AR10 := by
  have hZ : AR9z ^ 3 = Az * AQ9z + AR10z + 3 * AE9z := by
    simp only [AR9z, Az, AQ9z, AR10z, AE9z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ9, ?_⟩
  change (Polynomial.map I3 AR9z) ^ 3 - Polynomial.map I3 AR10z =
    A * Polynomial.map I3 AQ9z
  rw [hm]
  unfold A
  ring

noncomputable def AQ10z : ℤ[X] := 2 + 2 * X + X ^ 3 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 16
noncomputable def AQ10 : (ZMod 3)[X] := Polynomial.map I3 AQ10z
noncomputable def AE10z : ℤ[X] := 2 + 3 * X + 2 * X ^ 2 + 8 * X ^ 3 + 8 * X ^ 4 + 5 * X ^ 5 + 15 * X ^ 6 + 15 * X ^ 7 + 14 * X ^ 8 + 22 * X ^ 9 + 27 * X ^ 10 + 17 * X ^ 11 + 29 * X ^ 12 + 29 * X ^ 13 + 20 * X ^ 14 + 31 * X ^ 15 + 24 * X ^ 16 + 23 * X ^ 17 + 16 * X ^ 18 + 24 * X ^ 19 + 5 * X ^ 20 + 17 * X ^ 21 + 6 * X ^ 22 + 9 * X ^ 23 + 3 * X ^ 24 + 6 * X ^ 25 + 2 * X ^ 27

theorem A_step_10 :
    A ∣ AR10 ^ 3 - AR11 := by
  have hZ : AR10z ^ 3 = Az * AQ10z + AR11z + 3 * AE10z := by
    simp only [AR10z, Az, AQ10z, AR11z, AE10z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨AQ10, ?_⟩
  change (Polynomial.map I3 AR10z) ^ 3 - Polynomial.map I3 AR11z =
    A * Polynomial.map I3 AQ10z
  rw [hm]
  unfold A
  ring

theorem A_chain_0 : A ∣ X ^ (3 ^ 0) - AR0 := by
  have hR0 : AR0 = X := by
    unfold AR0
    simp [AR0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero A

theorem A_chain_1 : A ∣ X ^ (3 ^ 1) - AR1 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 0)
    (R := AR0) (R' := AR1) A_chain_0 A_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_2 : A ∣ X ^ (3 ^ 2) - AR2 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 1)
    (R := AR1) (R' := AR2) A_chain_1 A_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_3 : A ∣ X ^ (3 ^ 3) - AR3 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 2)
    (R := AR2) (R' := AR3) A_chain_2 A_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_4 : A ∣ X ^ (3 ^ 4) - AR4 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 3)
    (R := AR3) (R' := AR4) A_chain_3 A_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_5 : A ∣ X ^ (3 ^ 5) - AR5 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 4)
    (R := AR4) (R' := AR5) A_chain_4 A_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_6 : A ∣ X ^ (3 ^ 6) - AR6 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 5)
    (R := AR5) (R' := AR6) A_chain_5 A_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_7 : A ∣ X ^ (3 ^ 7) - AR7 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 6)
    (R := AR6) (R' := AR7) A_chain_6 A_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_8 : A ∣ X ^ (3 ^ 8) - AR8 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 7)
    (R := AR7) (R' := AR8) A_chain_7 A_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_9 : A ∣ X ^ (3 ^ 9) - AR9 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 8)
    (R := AR8) (R' := AR9) A_chain_8 A_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_10 : A ∣ X ^ (3 ^ 10) - AR10 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 9)
    (R := AR9) (R' := AR10) A_chain_9 A_step_9
  have hexp : 3 * 3 ^ 9 = 3 ^ 10 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_chain_11 : A ∣ X ^ (3 ^ 11) - AR11 := by
  have h := dvd_pow_three_step (f := A) (n := 3 ^ 10)
    (R := AR10) (R' := AR11) A_chain_10 A_step_10
  have hexp : 3 * 3 ^ 10 = 3 ^ 11 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem A_dvd_X_pow_sub_X : A ∣ X ^ (3 : ℕ) ^ 11 - X := by
  have h := A_chain_11
  have hR : AR11 = X := by
    unfold AR11
    simp [AR11z]
  rw [hR] at h
  exact h

noncomputable def AU1z : ℤ[X] := 1 + X ^ 2
noncomputable def AV1z : ℤ[X] := X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 10
noncomputable def AC1z : ℤ[X] := X ^ 7 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 13

theorem A_coprime_R1 : IsCoprime A (AR1 - X) := by
  have hZ : AU1z * Az + AV1z * (AR1z - X) =
      1 + 3 * AC1z := by
    simp only [AU1z, AV1z, Az, AR1z, AC1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 AU1z, Polynomial.map I3 AV1z, hm⟩

theorem A_coprime_1 : IsCoprime A (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := A_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (AR1 - X) + A * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact A_coprime_R1

theorem A_irreducible : Irreducible A := by
  refine irreducible_of_rabin3 (f := A) A_deg (by norm_num : 0 < 11)
    A_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 11 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using A_coprime_1
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Bz : ℤ[X] := 2 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 11 + X ^ 12
noncomputable def B : (ZMod 3)[X] := Polynomial.map I3 Bz

theorem Bz_monic : Bz.Monic := by
  unfold Bz
  rw [show (2 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 11 + X ^ 12 : ℤ[X]) = X ^ 12 + (2 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 11) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Bz_deg : Bz.natDegree = 12 := by
  unfold Bz
  compute_degree!

theorem B_monic : B.Monic := by
  unfold B
  exact Bz_monic.map I3

theorem B_deg : B.natDegree = 12 := by
  unfold B
  rw [natDegree_map_I3 Bz_monic, Bz_deg]

noncomputable def BR0z : ℤ[X] := X
noncomputable def BR0 : (ZMod 3)[X] := Polynomial.map I3 BR0z
noncomputable def BR1z : ℤ[X] := X ^ 3
noncomputable def BR1 : (ZMod 3)[X] := Polynomial.map I3 BR1z
noncomputable def BR2z : ℤ[X] := X ^ 9
noncomputable def BR2 : (ZMod 3)[X] := Polynomial.map I3 BR2z
noncomputable def BR3z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 10 + 2 * X ^ 11
noncomputable def BR3 : (ZMod 3)[X] := Polynomial.map I3 BR3z
noncomputable def BR4z : ℤ[X] := 2 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11
noncomputable def BR4 : (ZMod 3)[X] := Polynomial.map I3 BR4z
noncomputable def BR5z : ℤ[X] := 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 11
noncomputable def BR5 : (ZMod 3)[X] := Polynomial.map I3 BR5z
noncomputable def BR6z : ℤ[X] := X + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 9
noncomputable def BR6 : (ZMod 3)[X] := Polynomial.map I3 BR6z
noncomputable def BR7z : ℤ[X] := 1 + X ^ 2 + X ^ 3 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11
noncomputable def BR7 : (ZMod 3)[X] := Polynomial.map I3 BR7z
noncomputable def BR8z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 8 + X ^ 9 + X ^ 10
noncomputable def BR8 : (ZMod 3)[X] := Polynomial.map I3 BR8z
noncomputable def BR9z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 10 + 2 * X ^ 11
noncomputable def BR9 : (ZMod 3)[X] := Polynomial.map I3 BR9z
noncomputable def BR10z : ℤ[X] := 1 + X ^ 2 + X ^ 6 + X ^ 7 + X ^ 9
noncomputable def BR10 : (ZMod 3)[X] := Polynomial.map I3 BR10z
noncomputable def BR11z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 9 + 2 * X ^ 10 + X ^ 11
noncomputable def BR11 : (ZMod 3)[X] := Polynomial.map I3 BR11z
noncomputable def BR12z : ℤ[X] := X
noncomputable def BR12 : (ZMod 3)[X] := Polynomial.map I3 BR12z

noncomputable def BQ0z : ℤ[X] := (0 : ℤ[X])
noncomputable def BQ0 : (ZMod 3)[X] := Polynomial.map I3 BQ0z
noncomputable def BE0z : ℤ[X] := (0 : ℤ[X])

theorem B_step_0 :
    B ∣ BR0 ^ 3 - BR1 := by
  have hZ : BR0z ^ 3 = Bz * BQ0z + BR1z + 3 * BE0z := by
    simp only [BR0z, Bz, BQ0z, BR1z, BE0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ0, ?_⟩
  change (Polynomial.map I3 BR0z) ^ 3 - Polynomial.map I3 BR1z =
    B * Polynomial.map I3 BQ0z
  rw [hm]
  unfold B
  ring

noncomputable def BQ1z : ℤ[X] := (0 : ℤ[X])
noncomputable def BQ1 : (ZMod 3)[X] := Polynomial.map I3 BQ1z
noncomputable def BE1z : ℤ[X] := (0 : ℤ[X])

theorem B_step_1 :
    B ∣ BR1 ^ 3 - BR2 := by
  have hZ : BR1z ^ 3 = Bz * BQ1z + BR2z + 3 * BE1z := by
    simp only [BR1z, Bz, BQ1z, BR2z, BE1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ1, ?_⟩
  change (Polynomial.map I3 BR1z) ^ 3 - Polynomial.map I3 BR2z =
    B * Polynomial.map I3 BQ1z
  rw [hm]
  unfold B
  ring

noncomputable def BQ2z : ℤ[X] := 2 * X + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def BQ2 : (ZMod 3)[X] := Polynomial.map I3 BQ2z
noncomputable def BE2z : ℤ[X] := -2 * X - 2 * X ^ 3 - 2 * X ^ 4 - 3 * X ^ 6 - X ^ 7 - 4 * X ^ 8 - 4 * X ^ 9 - 3 * X ^ 10 - 4 * X ^ 11 - 4 * X ^ 12 - 4 * X ^ 13 - 5 * X ^ 14 - 6 * X ^ 15 - 3 * X ^ 16 - 4 * X ^ 17 - 4 * X ^ 18 - 3 * X ^ 19 - 3 * X ^ 20 - 3 * X ^ 21 - 2 * X ^ 22 - X ^ 23 - X ^ 24 - X ^ 25 - X ^ 26

theorem B_step_2 :
    B ∣ BR2 ^ 3 - BR3 := by
  have hZ : BR2z ^ 3 = Bz * BQ2z + BR3z + 3 * BE2z := by
    simp only [BR2z, Bz, BQ2z, BR3z, BE2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ2, ?_⟩
  change (Polynomial.map I3 BR2z) ^ 3 - Polynomial.map I3 BR3z =
    B * Polynomial.map I3 BQ2z
  rw [hm]
  unfold B
  ring

noncomputable def BQ3z : ℤ[X] := 2 + X + X ^ 2 + X ^ 4 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + 2 * X ^ 16 + X ^ 17 + X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21
noncomputable def BQ3 : (ZMod 3)[X] := Polynomial.map I3 BQ3z
noncomputable def BE3z : ℤ[X] := (-2) - X - X ^ 2 + 2 * X ^ 3 - X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 5 * X ^ 7 + 17 * X ^ 8 + 11 * X ^ 9 + 22 * X ^ 10 + 20 * X ^ 11 + 30 * X ^ 12 + 35 * X ^ 13 + 29 * X ^ 14 + 52 * X ^ 15 + 38 * X ^ 16 + 38 * X ^ 17 + 46 * X ^ 18 + 40 * X ^ 19 + 38 * X ^ 20 + 29 * X ^ 21 + 44 * X ^ 22 + 30 * X ^ 23 + 17 * X ^ 24 + 26 * X ^ 25 + 17 * X ^ 26 + 9 * X ^ 27 + 6 * X ^ 28 + 9 * X ^ 29 + 6 * X ^ 30 + 2 * X ^ 32 + 2 * X ^ 33

theorem B_step_3 :
    B ∣ BR3 ^ 3 - BR4 := by
  have hZ : BR3z ^ 3 = Bz * BQ3z + BR4z + 3 * BE3z := by
    simp only [BR3z, Bz, BQ3z, BR4z, BE3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ3, ?_⟩
  change (Polynomial.map I3 BR3z) ^ 3 - Polynomial.map I3 BR4z =
    B * Polynomial.map I3 BQ3z
  rw [hm]
  unfold B
  ring

noncomputable def BQ4z : ℤ[X] := X ^ 5 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + 2 * X ^ 16 + X ^ 17 + X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21
noncomputable def BQ4 : (ZMod 3)[X] := Polynomial.map I3 BQ4z
noncomputable def BE4z : ℤ[X] := 2 + 4 * X + 6 * X ^ 2 + 12 * X ^ 3 + 15 * X ^ 4 + 22 * X ^ 5 + 33 * X ^ 6 + 37 * X ^ 7 + 51 * X ^ 8 + 65 * X ^ 9 + 73 * X ^ 10 + 96 * X ^ 11 + 103 * X ^ 12 + 112 * X ^ 13 + 131 * X ^ 14 + 130 * X ^ 15 + 136 * X ^ 16 + 143 * X ^ 17 + 135 * X ^ 18 + 137 * X ^ 19 + 131 * X ^ 20 + 114 * X ^ 21 + 113 * X ^ 22 + 93 * X ^ 23 + 77 * X ^ 24 + 69 * X ^ 25 + 51 * X ^ 26 + 40 * X ^ 27 + 30 * X ^ 28 + 19 * X ^ 29 + 14 * X ^ 30 + 8 * X ^ 31 + 2 * X ^ 32 + 2 * X ^ 33

theorem B_step_4 :
    B ∣ BR4 ^ 3 - BR5 := by
  have hZ : BR4z ^ 3 = Bz * BQ4z + BR5z + 3 * BE4z := by
    simp only [BR4z, Bz, BQ4z, BR5z, BE4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ4, ?_⟩
  change (Polynomial.map I3 BR4z) ^ 3 - Polynomial.map I3 BR5z =
    B * Polynomial.map I3 BQ4z
  rw [hm]
  unfold B
  ring

noncomputable def BQ5z : ℤ[X] := 1 + X + X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13 + 2 * X ^ 16 + X ^ 19 + X ^ 20 + X ^ 21
noncomputable def BQ5 : (ZMod 3)[X] := Polynomial.map I3 BQ5z
noncomputable def BE5z : ℤ[X] := 2 - X + 4 * X ^ 3 - X ^ 4 + 2 * X ^ 5 + 4 * X ^ 6 + 2 * X ^ 7 + 11 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 14 * X ^ 11 + 7 * X ^ 12 + 11 * X ^ 13 + 19 * X ^ 14 + 14 * X ^ 15 + 18 * X ^ 16 + 19 * X ^ 17 + 12 * X ^ 18 + 20 * X ^ 19 + 15 * X ^ 20 + 11 * X ^ 21 + 18 * X ^ 22 + 13 * X ^ 23 + 10 * X ^ 24 + 11 * X ^ 25 + 7 * X ^ 26 + 5 * X ^ 27 + 3 * X ^ 28 + X ^ 29 + X ^ 30 - X ^ 32

theorem B_step_5 :
    B ∣ BR5 ^ 3 - BR6 := by
  have hZ : BR5z ^ 3 = Bz * BQ5z + BR6z + 3 * BE5z := by
    simp only [BR5z, Bz, BQ5z, BR6z, BE5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ5, ?_⟩
  change (Polynomial.map I3 BR5z) ^ 3 - Polynomial.map I3 BR6z =
    B * Polynomial.map I3 BQ5z
  rw [hm]
  unfold B
  ring

noncomputable def BQ6z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 10 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def BQ6 : (ZMod 3)[X] := Polynomial.map I3 BQ6z
noncomputable def BE6z : ℤ[X] := (-1) - X ^ 2 - 2 * X ^ 5 - X ^ 7 + X ^ 8 + X ^ 9 + 7 * X ^ 11 + 8 * X ^ 12 + 7 * X ^ 13 + 9 * X ^ 14 + 13 * X ^ 15 + 18 * X ^ 16 + 17 * X ^ 17 + 12 * X ^ 18 + 13 * X ^ 19 + 11 * X ^ 20 + 6 * X ^ 21 + 3 * X ^ 22 + 2 * X ^ 23 + X ^ 24 - X ^ 26

theorem B_step_6 :
    B ∣ BR6 ^ 3 - BR7 := by
  have hZ : BR6z ^ 3 = Bz * BQ6z + BR7z + 3 * BE6z := by
    simp only [BR6z, Bz, BQ6z, BR7z, BE6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ6, ?_⟩
  change (Polynomial.map I3 BR6z) ^ 3 - Polynomial.map I3 BR7z =
    B * Polynomial.map I3 BQ6z
  rw [hm]
  unfold B
  ring

noncomputable def BQ7z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 16 + 2 * X ^ 17 + 2 * X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21
noncomputable def BQ7 : (ZMod 3)[X] := Polynomial.map I3 BQ7z
noncomputable def BE7z : ℤ[X] := (-1) - 2 * X - X ^ 2 - X ^ 3 + X ^ 4 + X ^ 6 + 4 * X ^ 9 + 4 * X ^ 10 + 5 * X ^ 11 + 8 * X ^ 12 + 11 * X ^ 13 + 10 * X ^ 14 + 14 * X ^ 15 + 18 * X ^ 16 + 21 * X ^ 17 + 20 * X ^ 18 + 25 * X ^ 19 + 29 * X ^ 20 + 24 * X ^ 21 + 21 * X ^ 22 + 24 * X ^ 23 + 24 * X ^ 24 + 19 * X ^ 25 + 18 * X ^ 26 + 19 * X ^ 27 + 14 * X ^ 28 + 8 * X ^ 29 + 6 * X ^ 30 + 4 * X ^ 31 + X ^ 32

theorem B_step_7 :
    B ∣ BR7 ^ 3 - BR8 := by
  have hZ : BR7z ^ 3 = Bz * BQ7z + BR8z + 3 * BE7z := by
    simp only [BR7z, Bz, BQ7z, BR8z, BE7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ7, ?_⟩
  change (Polynomial.map I3 BR7z) ^ 3 - Polynomial.map I3 BR8z =
    B * Polynomial.map I3 BQ7z
  rw [hm]
  unfold B
  ring

noncomputable def BQ8z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 14 + X ^ 15 + X ^ 16 + X ^ 17 + X ^ 18
noncomputable def BQ8 : (ZMod 3)[X] := Polynomial.map I3 BQ8z
noncomputable def BE8z : ℤ[X] := 2 + 8 * X + 14 * X ^ 2 + 26 * X ^ 3 + 32 * X ^ 4 + 30 * X ^ 5 + 25 * X ^ 6 + 13 * X ^ 7 + 14 * X ^ 8 + 21 * X ^ 9 + 32 * X ^ 10 + 48 * X ^ 11 + 50 * X ^ 12 + 40 * X ^ 13 + 24 * X ^ 14 + 8 * X ^ 15 + 8 * X ^ 16 + 11 * X ^ 17 + 22 * X ^ 18 + 26 * X ^ 19 + 21 * X ^ 20 + 13 * X ^ 21 + 3 * X ^ 22 - X ^ 23 + X ^ 24 + 2 * X ^ 25 + 4 * X ^ 26 + 3 * X ^ 27 + 2 * X ^ 28

theorem B_step_8 :
    B ∣ BR8 ^ 3 - BR9 := by
  have hZ : BR8z ^ 3 = Bz * BQ8z + BR9z + 3 * BE8z := by
    simp only [BR8z, Bz, BQ8z, BR9z, BE8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ8, ?_⟩
  change (Polynomial.map I3 BR8z) ^ 3 - Polynomial.map I3 BR9z =
    B * Polynomial.map I3 BQ8z
  rw [hm]
  unfold B
  ring

noncomputable def BQ9z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + X ^ 14 + X ^ 15 + 2 * X ^ 17 + 2 * X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20 + 2 * X ^ 21
noncomputable def BQ9 : (ZMod 3)[X] := Polynomial.map I3 BQ9z
noncomputable def BE9z : ℤ[X] := (-1) - X ^ 2 - 2 * X ^ 5 + X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 9 * X ^ 9 + 18 * X ^ 10 + 21 * X ^ 11 + 25 * X ^ 12 + 20 * X ^ 13 + 30 * X ^ 14 + 50 * X ^ 15 + 40 * X ^ 16 + 36 * X ^ 17 + 45 * X ^ 18 + 53 * X ^ 19 + 47 * X ^ 20 + 32 * X ^ 21 + 31 * X ^ 22 + 46 * X ^ 23 + 37 * X ^ 24 + 20 * X ^ 25 + 15 * X ^ 26 + 21 * X ^ 27 + 16 * X ^ 28 + 4 * X ^ 29 + 6 * X ^ 31 + 6 * X ^ 32 + 2 * X ^ 33

theorem B_step_9 :
    B ∣ BR9 ^ 3 - BR10 := by
  have hZ : BR9z ^ 3 = Bz * BQ9z + BR10z + 3 * BE9z := by
    simp only [BR9z, Bz, BQ9z, BR10z, BE9z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ9, ?_⟩
  change (Polynomial.map I3 BR9z) ^ 3 - Polynomial.map I3 BR10z =
    B * Polynomial.map I3 BQ9z
  rw [hm]
  unfold B
  ring

noncomputable def BQ10z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 10 + X ^ 13 + X ^ 14 + X ^ 15
noncomputable def BQ10 : (ZMod 3)[X] := Polynomial.map I3 BQ10z
noncomputable def BE10z : ℤ[X] := (-1) - 2 * X - X ^ 2 - X ^ 3 - X ^ 4 - 2 * X ^ 5 - 2 * X ^ 7 - X ^ 9 - 4 * X ^ 10 - 4 * X ^ 12 - X ^ 13 - X ^ 14 - X ^ 15 + X ^ 16 + X ^ 17 - X ^ 19 + X ^ 20 - X ^ 21 - X ^ 26

theorem B_step_10 :
    B ∣ BR10 ^ 3 - BR11 := by
  have hZ : BR10z ^ 3 = Bz * BQ10z + BR11z + 3 * BE10z := by
    simp only [BR10z, Bz, BQ10z, BR11z, BE10z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ10, ?_⟩
  change (Polynomial.map I3 BR10z) ^ 3 - Polynomial.map I3 BR11z =
    B * Polynomial.map I3 BQ10z
  rw [hm]
  unfold B
  ring

noncomputable def BQ11z : ℤ[X] := 1 + X + X ^ 3 + 2 * X ^ 5 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 11 + X ^ 16 + 2 * X ^ 17 + 2 * X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21
noncomputable def BQ11 : (ZMod 3)[X] := Polynomial.map I3 BQ11z
noncomputable def BE11z : ℤ[X] := 2 + 7 * X + 16 * X ^ 2 + 22 * X ^ 3 + 32 * X ^ 4 + 42 * X ^ 5 + 52 * X ^ 6 + 53 * X ^ 7 + 47 * X ^ 8 + 50 * X ^ 9 + 56 * X ^ 10 + 60 * X ^ 11 + 60 * X ^ 12 + 61 * X ^ 13 + 69 * X ^ 14 + 74 * X ^ 15 + 61 * X ^ 16 + 45 * X ^ 17 + 35 * X ^ 18 + 35 * X ^ 19 + 35 * X ^ 20 + 31 * X ^ 21 + 26 * X ^ 22 + 24 * X ^ 23 + 24 * X ^ 24 + 18 * X ^ 25 + 7 * X ^ 26 - X ^ 28 + 2 * X ^ 29 + 5 * X ^ 30 + 4 * X ^ 31 + X ^ 32

theorem B_step_11 :
    B ∣ BR11 ^ 3 - BR12 := by
  have hZ : BR11z ^ 3 = Bz * BQ11z + BR12z + 3 * BE11z := by
    simp only [BR11z, Bz, BQ11z, BR12z, BE11z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨BQ11, ?_⟩
  change (Polynomial.map I3 BR11z) ^ 3 - Polynomial.map I3 BR12z =
    B * Polynomial.map I3 BQ11z
  rw [hm]
  unfold B
  ring

theorem B_chain_0 : B ∣ X ^ (3 ^ 0) - BR0 := by
  have hR0 : BR0 = X := by
    unfold BR0
    simp [BR0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero B

theorem B_chain_1 : B ∣ X ^ (3 ^ 1) - BR1 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 0)
    (R := BR0) (R' := BR1) B_chain_0 B_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_2 : B ∣ X ^ (3 ^ 2) - BR2 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 1)
    (R := BR1) (R' := BR2) B_chain_1 B_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_3 : B ∣ X ^ (3 ^ 3) - BR3 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 2)
    (R := BR2) (R' := BR3) B_chain_2 B_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_4 : B ∣ X ^ (3 ^ 4) - BR4 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 3)
    (R := BR3) (R' := BR4) B_chain_3 B_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_5 : B ∣ X ^ (3 ^ 5) - BR5 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 4)
    (R := BR4) (R' := BR5) B_chain_4 B_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_6 : B ∣ X ^ (3 ^ 6) - BR6 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 5)
    (R := BR5) (R' := BR6) B_chain_5 B_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_7 : B ∣ X ^ (3 ^ 7) - BR7 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 6)
    (R := BR6) (R' := BR7) B_chain_6 B_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_8 : B ∣ X ^ (3 ^ 8) - BR8 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 7)
    (R := BR7) (R' := BR8) B_chain_7 B_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_9 : B ∣ X ^ (3 ^ 9) - BR9 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 8)
    (R := BR8) (R' := BR9) B_chain_8 B_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_10 : B ∣ X ^ (3 ^ 10) - BR10 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 9)
    (R := BR9) (R' := BR10) B_chain_9 B_step_9
  have hexp : 3 * 3 ^ 9 = 3 ^ 10 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_11 : B ∣ X ^ (3 ^ 11) - BR11 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 10)
    (R := BR10) (R' := BR11) B_chain_10 B_step_10
  have hexp : 3 * 3 ^ 10 = 3 ^ 11 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_chain_12 : B ∣ X ^ (3 ^ 12) - BR12 := by
  have h := dvd_pow_three_step (f := B) (n := 3 ^ 11)
    (R := BR11) (R' := BR12) B_chain_11 B_step_11
  have hexp : 3 * 3 ^ 11 = 3 ^ 12 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem B_dvd_X_pow_sub_X : B ∣ X ^ (3 : ℕ) ^ 12 - X := by
  have h := B_chain_12
  have hR : BR12 = X := by
    unfold BR12
    simp [BR12z]
  rw [hR] at h
  exact h

noncomputable def BU1z : ℤ[X] := 2
noncomputable def BV1z : ℤ[X] := X ^ 4 + X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def BC1z : ℤ[X] := 1 + X ^ 5 + X ^ 7 + X ^ 8 + 2 * X ^ 11 + X ^ 12

theorem B_coprime_R1 : IsCoprime B (BR1 - X) := by
  have hZ : BU1z * Bz + BV1z * (BR1z - X) =
      1 + 3 * BC1z := by
    simp only [BU1z, BV1z, Bz, BR1z, BC1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 BU1z, Polynomial.map I3 BV1z, hm⟩

theorem B_coprime_1 : IsCoprime B (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := B_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (BR1 - X) + B * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact B_coprime_R1

noncomputable def BU2z : ℤ[X] := 2 + 2 * X + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def BV2z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5 + 2 * X ^ 9 + X ^ 11
noncomputable def BC2z : ℤ[X] := 1 + X + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 4 * X ^ 8 + 3 * X ^ 9 + X ^ 10 + 3 * X ^ 11 + 5 * X ^ 12 + 3 * X ^ 13 + 2 * X ^ 14 + 3 * X ^ 15 + 3 * X ^ 16 + X ^ 17 + 2 * X ^ 18 + 2 * X ^ 19 + X ^ 20

theorem B_coprime_R2 : IsCoprime B (BR2 - X) := by
  have hZ : BU2z * Bz + BV2z * (BR2z - X) =
      1 + 3 * BC2z := by
    simp only [BU2z, BV2z, Bz, BR2z, BC2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 BU2z, Polynomial.map I3 BV2z, hm⟩

theorem B_coprime_2 : IsCoprime B (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := B_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (BR2 - X) + B * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact B_coprime_R2

noncomputable def BU3z : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 4 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def BV3z : ℤ[X] := X + X ^ 5 + X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10
noncomputable def BC3z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 3 * X ^ 7 + 4 * X ^ 8 + 5 * X ^ 9 + 2 * X ^ 10 + 6 * X ^ 11 + 7 * X ^ 12 + 6 * X ^ 13 + 4 * X ^ 14 + 6 * X ^ 15 + 6 * X ^ 16 + 4 * X ^ 17 + 4 * X ^ 18 + 4 * X ^ 19 + 3 * X ^ 20 + X ^ 21

theorem B_coprime_R3 : IsCoprime B (BR3 - X) := by
  have hZ : BU3z * Bz + BV3z * (BR3z - X) =
      1 + 3 * BC3z := by
    simp only [BU3z, BV3z, Bz, BR3z, BC3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 BU3z, Polynomial.map I3 BV3z, hm⟩

theorem B_coprime_3 : IsCoprime B (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := B_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (BR3 - X) + B * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact B_coprime_R3

noncomputable def BU4z : ℤ[X] := 1 + X + 2 * X ^ 3 + X ^ 4
noncomputable def BV4z : ℤ[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5
noncomputable def BC4z : ℤ[X] := 1 + 2 * X + X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 7 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 7 * X ^ 11 + 7 * X ^ 12 + 4 * X ^ 13 + 4 * X ^ 14 + 3 * X ^ 15 + X ^ 16

theorem B_coprime_R4 : IsCoprime B (BR4 - X) := by
  have hZ : BU4z * Bz + BV4z * (BR4z - X) =
      1 + 3 * BC4z := by
    simp only [BU4z, BV4z, Bz, BR4z, BC4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 BU4z, Polynomial.map I3 BV4z, hm⟩

theorem B_coprime_4 : IsCoprime B (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := B_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (BR4 - X) + B * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact B_coprime_R4

noncomputable def BU6z : ℤ[X] := 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 8
noncomputable def BV6z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11
noncomputable def BC6z : ℤ[X] := 1 + X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 5 * X ^ 8 + 5 * X ^ 9 + 4 * X ^ 10 + 6 * X ^ 11 + 5 * X ^ 12 + 6 * X ^ 13 + 5 * X ^ 14 + 5 * X ^ 15 + 5 * X ^ 16 + 4 * X ^ 17 + 2 * X ^ 18 + X ^ 19 + X ^ 20

theorem B_coprime_R6 : IsCoprime B (BR6 - X) := by
  have hZ : BU6z * Bz + BV6z * (BR6z - X) =
      1 + 3 * BC6z := by
    simp only [BU6z, BV6z, Bz, BR6z, BC6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 BU6z, Polynomial.map I3 BV6z, hm⟩

theorem B_coprime_6 : IsCoprime B (X ^ (3 : ℕ) ^ 6 - X) := by
  obtain ⟨z, hz⟩ := B_chain_6
  have hdec : X ^ (3 : ℕ) ^ 6 - X = (BR6 - X) + B * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact B_coprime_R6

theorem B_irreducible : Irreducible B := by
  refine irreducible_of_rabin3 (f := B) B_deg (by norm_num : 0 < 12)
    B_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 12 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using B_coprime_1
  · simpa using B_coprime_2
  · simpa using B_coprime_3
  · simpa using B_coprime_4
  · norm_num at hm
  · simpa using B_coprime_6
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def AEz : ℤ[X] := 1 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 11

theorem A_add_B : A + B = X ^ 12 := by
  have hZ : Bz = X ^ 12 - Az + 3 * AEz := by
    unfold Bz Az AEz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  unfold B A
  rw [hm]
  exact add_sub_cancel _ _

theorem t12_goldbach :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 11 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 12 ∧ Irreducible Q ∧ P + Q = X ^ 12 := by
  exact ⟨A, B, A_monic, A_deg, A_irreducible, B_monic, B_deg, B_irreducible, A_add_B⟩

end FormalDerivativeParity
