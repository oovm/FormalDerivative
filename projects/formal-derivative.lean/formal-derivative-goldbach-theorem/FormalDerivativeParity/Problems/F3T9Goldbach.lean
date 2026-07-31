import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import FormalDerivativeParity.Problems.F3TemplateIrreducible
import FormalDerivativeParity.Problems.F3RabinCriterion
import FormalDerivativeParity.Problems.MonicDegreeFintype

/-!
# $T^9$ 的 $(8,9)$ 双不可约表示（Rabin 证书）

目标 $F=T^9$（$H=T^3$ 的立方）。显式给出
$$P=T^8+T^7-T^4+T^3-T^2+1,\qquad Q=T^9-P,$$
并用 Rabin 判据的余式链 + Bézout 互素见证证明 $P,Q$ 都不可约。
这是 $h=3$ 窗口的首个机器验证双不可约表示。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable def Pz : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def P : (ZMod 3)[X] := Polynomial.map I3 Pz

theorem Pz_monic : Pz.Monic := by
  unfold Pz
  rw [show (1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8 : ℤ[X]) = X ^ 8 + (1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Pz_deg : Pz.natDegree = 8 := by
  unfold Pz
  compute_degree!

theorem P_monic : P.Monic := by
  unfold P
  exact Pz_monic.map I3

theorem P_deg : P.natDegree = 8 := by
  unfold P
  rw [natDegree_map_I3 Pz_monic, Pz_deg]

noncomputable def PR0z : ℤ[X] := X
noncomputable def PR0 : (ZMod 3)[X] := Polynomial.map I3 PR0z
noncomputable def PR1z : ℤ[X] := X ^ 3
noncomputable def PR1 : (ZMod 3)[X] := Polynomial.map I3 PR1z
noncomputable def PR2z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7
noncomputable def PR2 : (ZMod 3)[X] := Polynomial.map I3 PR2z
noncomputable def PR3z : ℤ[X] := 2 + 2 * X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7
noncomputable def PR3 : (ZMod 3)[X] := Polynomial.map I3 PR3z
noncomputable def PR4z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 6
noncomputable def PR4 : (ZMod 3)[X] := Polynomial.map I3 PR4z
noncomputable def PR5z : ℤ[X] := 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 7
noncomputable def PR5 : (ZMod 3)[X] := Polynomial.map I3 PR5z
noncomputable def PR6z : ℤ[X] := 1 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7
noncomputable def PR6 : (ZMod 3)[X] := Polynomial.map I3 PR6z
noncomputable def PR7z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 7
noncomputable def PR7 : (ZMod 3)[X] := Polynomial.map I3 PR7z
noncomputable def PR8z : ℤ[X] := X
noncomputable def PR8 : (ZMod 3)[X] := Polynomial.map I3 PR8z

noncomputable def PQ0z : ℤ[X] := (0 : ℤ[X])
noncomputable def PQ0 : (ZMod 3)[X] := Polynomial.map I3 PQ0z
noncomputable def PE0z : ℤ[X] := (0 : ℤ[X])

theorem P_step_0 :
    P ∣ PR0 ^ 3 - PR1 := by
  have hZ : PR0z ^ 3 = Pz * PQ0z + PR1z + 3 * PE0z := by
    simp only [PR0z, Pz, PQ0z, PR1z, PE0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ0, ?_⟩
  change (Polynomial.map I3 PR0z) ^ 3 - Polynomial.map I3 PR1z =
    P * Polynomial.map I3 PQ0z
  rw [hm]
  unfold P
  ring

noncomputable def PQ1z : ℤ[X] := 2 + X
noncomputable def PQ1 : (ZMod 3)[X] := Polynomial.map I3 PQ1z
noncomputable def PE1z : ℤ[X] := (-1) - X - 2 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - X ^ 5 - X ^ 7 - X ^ 8

theorem P_step_1 :
    P ∣ PR1 ^ 3 - PR2 := by
  have hZ : PR1z ^ 3 = Pz * PQ1z + PR2z + 3 * PE1z := by
    simp only [PR1z, Pz, PQ1z, PR2z, PE1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ1, ?_⟩
  change (Polynomial.map I3 PR1z) ^ 3 - Polynomial.map I3 PR2z =
    P * Polynomial.map I3 PQ1z
  rw [hm]
  unfold P
  ring

noncomputable def PQ2z : ℤ[X] := 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def PQ2 : (ZMod 3)[X] := Polynomial.map I3 PQ2z
noncomputable def PE2z : ℤ[X] := (-1) + 2 * X + 4 * X ^ 2 + 11 * X ^ 3 + 19 * X ^ 4 + 27 * X ^ 5 + 32 * X ^ 6 + 32 * X ^ 7 + 33 * X ^ 8 + 31 * X ^ 9 + 27 * X ^ 10 + 21 * X ^ 11 + 15 * X ^ 12 + 11 * X ^ 13 + 6 * X ^ 14 + 4 * X ^ 15 + X ^ 16 + X ^ 17 - X ^ 20

theorem P_step_2 :
    P ∣ PR2 ^ 3 - PR3 := by
  have hZ : PR2z ^ 3 = Pz * PQ2z + PR3z + 3 * PE2z := by
    simp only [PR2z, Pz, PQ2z, PR3z, PE2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ2, ?_⟩
  change (Polynomial.map I3 PR2z) ^ 3 - Polynomial.map I3 PR3z =
    P * Polynomial.map I3 PQ2z
  rw [hm]
  unfold P
  ring

noncomputable def PQ3z : ℤ[X] := X + X ^ 2 + X ^ 6 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def PQ3 : (ZMod 3)[X] := Polynomial.map I3 PQ3z
noncomputable def PE3z : ℤ[X] := 2 - X + 7 * X ^ 2 + 3 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6 + 8 * X ^ 7 + 9 * X ^ 8 + 11 * X ^ 9 + 7 * X ^ 10 + 7 * X ^ 11 + 6 * X ^ 12 + 3 * X ^ 13 + 2 * X ^ 14 + 3 * X ^ 15 + 2 * X ^ 16

theorem P_step_3 :
    P ∣ PR3 ^ 3 - PR4 := by
  have hZ : PR3z ^ 3 = Pz * PQ3z + PR4z + 3 * PE3z := by
    simp only [PR3z, Pz, PQ3z, PR4z, PE3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ3, ?_⟩
  change (Polynomial.map I3 PR3z) ^ 3 - Polynomial.map I3 PR4z =
    P * Polynomial.map I3 PQ3z
  rw [hm]
  unfold P
  ring

noncomputable def PQ4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10
noncomputable def PQ4 : (ZMod 3)[X] := Polynomial.map I3 PQ4z
noncomputable def PE4z : ℤ[X] := 2 + 7 * X + 14 * X ^ 2 + 20 * X ^ 3 + 20 * X ^ 4 + 17 * X ^ 5 + 17 * X ^ 6 + 19 * X ^ 7 + 22 * X ^ 8 + 21 * X ^ 9 + 12 * X ^ 10 + 5 * X ^ 11 + 6 * X ^ 12 + 6 * X ^ 13 + 6 * X ^ 14 + 3 * X ^ 15 - X ^ 16 - X ^ 17 + 2 * X ^ 18

theorem P_step_4 :
    P ∣ PR4 ^ 3 - PR5 := by
  have hZ : PR4z ^ 3 = Pz * PQ4z + PR5z + 3 * PE4z := by
    simp only [PR4z, Pz, PQ4z, PR5z, PE4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ4, ?_⟩
  change (Polynomial.map I3 PR4z) ^ 3 - Polynomial.map I3 PR5z =
    P * Polynomial.map I3 PQ4z
  rw [hm]
  unfold P
  ring

noncomputable def PQ5z : ℤ[X] := X ^ 3 + 2 * X ^ 4 + X ^ 6 + X ^ 9 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def PQ5 : (ZMod 3)[X] := Polynomial.map I3 PQ5z
noncomputable def PE5z : ℤ[X] := X + 3 * X ^ 2 + 6 * X ^ 3 + 11 * X ^ 4 + 17 * X ^ 5 + 23 * X ^ 6 + 29 * X ^ 7 + 33 * X ^ 8 + 35 * X ^ 9 + 35 * X ^ 10 + 30 * X ^ 11 + 26 * X ^ 12 + 21 * X ^ 13 + 15 * X ^ 14 + 9 * X ^ 15 + 6 * X ^ 16 + 5 * X ^ 17 + 2 * X ^ 18

theorem P_step_5 :
    P ∣ PR5 ^ 3 - PR6 := by
  have hZ : PR5z ^ 3 = Pz * PQ5z + PR6z + 3 * PE5z := by
    simp only [PR5z, Pz, PQ5z, PR6z, PE5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ5, ?_⟩
  change (Polynomial.map I3 PR5z) ^ 3 - Polynomial.map I3 PR6z =
    P * Polynomial.map I3 PQ5z
  rw [hm]
  unfold P
  ring

noncomputable def PQ6z : ℤ[X] := 2 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + 2 * X ^ 9 + 2 * X ^ 11 + X ^ 12 + 2 * X ^ 13
noncomputable def PQ6 : (ZMod 3)[X] := Polynomial.map I3 PQ6z
noncomputable def PE6z : ℤ[X] := -X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 9 + 3 * X ^ 10 + 5 * X ^ 11 + 7 * X ^ 12 + 5 * X ^ 13 + 5 * X ^ 14 + 3 * X ^ 15 + 8 * X ^ 16 + 12 * X ^ 17 + 14 * X ^ 18 + 11 * X ^ 19 + 7 * X ^ 20 + 2 * X ^ 21

theorem P_step_6 :
    P ∣ PR6 ^ 3 - PR7 := by
  have hZ : PR6z ^ 3 = Pz * PQ6z + PR7z + 3 * PE6z := by
    simp only [PR6z, Pz, PQ6z, PR7z, PE6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ6, ?_⟩
  change (Polynomial.map I3 PR6z) ^ 3 - Polynomial.map I3 PR7z =
    P * Polynomial.map I3 PQ6z
  rw [hm]
  unfold P
  ring

noncomputable def PQ7z : ℤ[X] := 1 + 2 * X + X ^ 2 + X ^ 3 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + 2 * X ^ 12 + X ^ 13
noncomputable def PQ7 : (ZMod 3)[X] := Polynomial.map I3 PQ7z
noncomputable def PE7z : ℤ[X] := -X + X ^ 4 + 2 * X ^ 5 + 7 * X ^ 6 + 10 * X ^ 7 + 11 * X ^ 8 + 13 * X ^ 9 + 17 * X ^ 10 + 17 * X ^ 11 + 13 * X ^ 12 + 10 * X ^ 13 + 9 * X ^ 14 + 5 * X ^ 15 + 2 * X ^ 16 + X ^ 17 + X ^ 18 - X ^ 20

theorem P_step_7 :
    P ∣ PR7 ^ 3 - PR8 := by
  have hZ : PR7z ^ 3 = Pz * PQ7z + PR8z + 3 * PE7z := by
    simp only [PR7z, Pz, PQ7z, PR8z, PE7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨PQ7, ?_⟩
  change (Polynomial.map I3 PR7z) ^ 3 - Polynomial.map I3 PR8z =
    P * Polynomial.map I3 PQ7z
  rw [hm]
  unfold P
  ring

theorem P_chain_0 : P ∣ X ^ (3 ^ 0) - PR0 := by
  have hR0 : PR0 = X := by
    unfold PR0
    simp [PR0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero P

theorem P_chain_1 : P ∣ X ^ (3 ^ 1) - PR1 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 0)
    (R := PR0) (R' := PR1) P_chain_0 P_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_2 : P ∣ X ^ (3 ^ 2) - PR2 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 1)
    (R := PR1) (R' := PR2) P_chain_1 P_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_3 : P ∣ X ^ (3 ^ 3) - PR3 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 2)
    (R := PR2) (R' := PR3) P_chain_2 P_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_4 : P ∣ X ^ (3 ^ 4) - PR4 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 3)
    (R := PR3) (R' := PR4) P_chain_3 P_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_5 : P ∣ X ^ (3 ^ 5) - PR5 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 4)
    (R := PR4) (R' := PR5) P_chain_4 P_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_6 : P ∣ X ^ (3 ^ 6) - PR6 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 5)
    (R := PR5) (R' := PR6) P_chain_5 P_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_7 : P ∣ X ^ (3 ^ 7) - PR7 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 6)
    (R := PR6) (R' := PR7) P_chain_6 P_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_chain_8 : P ∣ X ^ (3 ^ 8) - PR8 := by
  have h := dvd_pow_three_step (f := P) (n := 3 ^ 7)
    (R := PR7) (R' := PR8) P_chain_7 P_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem P_dvd_X_pow_sub_X : P ∣ X ^ (3 : ℕ) ^ 8 - X := by
  have h := P_chain_8
  have hR : PR8 = X := by
    unfold PR8
    simp [PR8z]
  rw [hR] at h
  exact h

noncomputable def PU1z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2
noncomputable def PV1z : ℤ[X] := 2 + X + X ^ 2 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def PC1z : ℤ[X] := X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 8 + 2 * X ^ 9 + X ^ 10

theorem P_coprime_R1 : IsCoprime P (PR1 - X) := by
  have hZ : PU1z * Pz + PV1z * (PR1z - X) =
      1 + 3 * PC1z := by
    simp only [PU1z, PV1z, Pz, PR1z, PC1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 PU1z, Polynomial.map I3 PV1z, hm⟩

theorem P_coprime_1 : IsCoprime P (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := P_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (PR1 - X) + P * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact P_coprime_R1

noncomputable def PU2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + X ^ 5
noncomputable def PV2z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 + 2 * X ^ 6
noncomputable def PC2z : ℤ[X] := 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 + 3 * X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13

theorem P_coprime_R2 : IsCoprime P (PR2 - X) := by
  have hZ : PU2z * Pz + PV2z * (PR2z - X) =
      1 + 3 * PC2z := by
    simp only [PU2z, PV2z, Pz, PR2z, PC2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 PU2z, Polynomial.map I3 PV2z, hm⟩

theorem P_coprime_2 : IsCoprime P (X ^ (3 : ℕ) ^ 2 - X) := by
  obtain ⟨z, hz⟩ := P_chain_2
  have hdec : X ^ (3 : ℕ) ^ 2 - X = (PR2 - X) + P * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact P_coprime_R2

noncomputable def PU4z : ℤ[X] := 2 * X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5
noncomputable def PV4z : ℤ[X] := 2 + X + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7
noncomputable def PC4z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 4 * X ^ 8 + 3 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 + X ^ 13

theorem P_coprime_R4 : IsCoprime P (PR4 - X) := by
  have hZ : PU4z * Pz + PV4z * (PR4z - X) =
      1 + 3 * PC4z := by
    simp only [PU4z, PV4z, Pz, PR4z, PC4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 PU4z, Polynomial.map I3 PV4z, hm⟩

theorem P_coprime_4 : IsCoprime P (X ^ (3 : ℕ) ^ 4 - X) := by
  obtain ⟨z, hz⟩ := P_chain_4
  have hdec : X ^ (3 : ℕ) ^ 4 - X = (PR4 - X) + P * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact P_coprime_R4

theorem P_irreducible : Irreducible P := by
  refine irreducible_of_rabin3 (f := P) P_deg (by norm_num : 0 < 8)
    P_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using P_coprime_1
  · simpa using P_coprime_2
  · norm_num at hm
  · simpa using P_coprime_4
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

noncomputable def Qz : ℤ[X] := 2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9
noncomputable def Q : (ZMod 3)[X] := Polynomial.map I3 Qz

theorem Qz_monic : Qz.Monic := by
  unfold Qz
  rw [show (2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 : ℤ[X]) = X ^ 9 + (2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8) by ring]
  refine monic_X_pow_add (R := ℤ) ?_
  compute_degree!

theorem Qz_deg : Qz.natDegree = 9 := by
  unfold Qz
  compute_degree!

theorem Q_monic : Q.Monic := by
  unfold Q
  exact Qz_monic.map I3

theorem Q_deg : Q.natDegree = 9 := by
  unfold Q
  rw [natDegree_map_I3 Qz_monic, Qz_deg]

noncomputable def QR0z : ℤ[X] := X
noncomputable def QR0 : (ZMod 3)[X] := Polynomial.map I3 QR0z
noncomputable def QR1z : ℤ[X] := X ^ 3
noncomputable def QR1 : (ZMod 3)[X] := Polynomial.map I3 QR1z
noncomputable def QR2z : ℤ[X] := 1 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 7 + X ^ 8
noncomputable def QR2 : (ZMod 3)[X] := Polynomial.map I3 QR2z
noncomputable def QR3z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def QR3 : (ZMod 3)[X] := Polynomial.map I3 QR3z
noncomputable def QR4z : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 7 + 2 * X ^ 8
noncomputable def QR4 : (ZMod 3)[X] := Polynomial.map I3 QR4z
noncomputable def QR5z : ℤ[X] := 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 8
noncomputable def QR5 : (ZMod 3)[X] := Polynomial.map I3 QR5z
noncomputable def QR6z : ℤ[X] := 1 + X + 2 * X ^ 2 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + 2 * X ^ 8
noncomputable def QR6 : (ZMod 3)[X] := Polynomial.map I3 QR6z
noncomputable def QR7z : ℤ[X] := 1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 7 + 2 * X ^ 8
noncomputable def QR7 : (ZMod 3)[X] := Polynomial.map I3 QR7z
noncomputable def QR8z : ℤ[X] := 2 * X + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def QR8 : (ZMod 3)[X] := Polynomial.map I3 QR8z
noncomputable def QR9z : ℤ[X] := X
noncomputable def QR9 : (ZMod 3)[X] := Polynomial.map I3 QR9z

noncomputable def QQ0z : ℤ[X] := (0 : ℤ[X])
noncomputable def QQ0 : (ZMod 3)[X] := Polynomial.map I3 QQ0z
noncomputable def QE0z : ℤ[X] := (0 : ℤ[X])

theorem Q_step_0 :
    Q ∣ QR0 ^ 3 - QR1 := by
  have hZ : QR0z ^ 3 = Qz * QQ0z + QR1z + 3 * QE0z := by
    simp only [QR0z, Qz, QQ0z, QR1z, QE0z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ0, ?_⟩
  change (Polynomial.map I3 QR0z) ^ 3 - Polynomial.map I3 QR1z =
    Q * Polynomial.map I3 QQ0z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ1z : ℤ[X] := 1
noncomputable def QQ1 : (ZMod 3)[X] := Polynomial.map I3 QQ1z
noncomputable def QE1z : ℤ[X] := (-1) - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 7 - X ^ 8

theorem Q_step_1 :
    Q ∣ QR1 ^ 3 - QR2 := by
  have hZ : QR1z ^ 3 = Qz * QQ1z + QR2z + 3 * QE1z := by
    simp only [QR1z, Qz, QQ1z, QR2z, QE1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ1, ?_⟩
  change (Polynomial.map I3 QR1z) ^ 3 - Polynomial.map I3 QR2z =
    Q * Polynomial.map I3 QQ1z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ2z : ℤ[X] := 2 + 2 * X + X ^ 2 + X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8 + X ^ 12 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def QQ2 : (ZMod 3)[X] := Polynomial.map I3 QQ2z
noncomputable def QE2z : ℤ[X] := (-1) - 2 * X - X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 9 * X ^ 6 + 6 * X ^ 7 + 10 * X ^ 8 + 8 * X ^ 9 + 13 * X ^ 10 + 12 * X ^ 11 + 13 * X ^ 12 + 10 * X ^ 13 + 11 * X ^ 14 + 6 * X ^ 15 + 4 * X ^ 16 + 3 * X ^ 17 + 5 * X ^ 18 + 4 * X ^ 19 - 2 * X ^ 21 - X ^ 22

theorem Q_step_2 :
    Q ∣ QR2 ^ 3 - QR3 := by
  have hZ : QR2z ^ 3 = Qz * QQ2z + QR3z + 3 * QE2z := by
    simp only [QR2z, Qz, QQ2z, QR3z, QE2z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ2, ?_⟩
  change (Polynomial.map I3 QR2z) ^ 3 - Polynomial.map I3 QR3z =
    Q * Polynomial.map I3 QQ2z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ3z : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 5 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def QQ3 : (ZMod 3)[X] := Polynomial.map I3 QQ3z
noncomputable def QE3z : ℤ[X] := (-1) - 2 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + X ^ 6 + 4 * X ^ 7 + 20 * X ^ 8 + 24 * X ^ 9 + 20 * X ^ 10 + 22 * X ^ 11 + 27 * X ^ 12 + 28 * X ^ 13 + 35 * X ^ 14 + 39 * X ^ 15 + 29 * X ^ 16 + 23 * X ^ 17 + 22 * X ^ 18 + 19 * X ^ 19 + 16 * X ^ 20 + 14 * X ^ 21 + 7 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q_step_3 :
    Q ∣ QR3 ^ 3 - QR4 := by
  have hZ : QR3z ^ 3 = Qz * QQ3z + QR4z + 3 * QE3z := by
    simp only [QR3z, Qz, QQ3z, QR4z, QE3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ3, ?_⟩
  change (Polynomial.map I3 QR3z) ^ 3 - Polynomial.map I3 QR4z =
    Q * Polynomial.map I3 QQ3z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ4z : ℤ[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def QQ4 : (ZMod 3)[X] := Polynomial.map I3 QQ4z
noncomputable def QE4z : ℤ[X] := (-1) - 2 * X - X ^ 2 - 4 * X ^ 3 - 2 * X ^ 5 + 3 * X ^ 6 - X ^ 7 + 6 * X ^ 8 - 2 * X ^ 9 + 9 * X ^ 10 + X ^ 11 + 15 * X ^ 12 + 3 * X ^ 13 + 14 * X ^ 14 + 6 * X ^ 15 + 16 * X ^ 16 + 4 * X ^ 17 + 10 * X ^ 18 + 6 * X ^ 19 + 9 * X ^ 20 + 2 * X ^ 21 + 3 * X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q_step_4 :
    Q ∣ QR4 ^ 3 - QR5 := by
  have hZ : QR4z ^ 3 = Qz * QQ4z + QR5z + 3 * QE4z := by
    simp only [QR4z, Qz, QQ4z, QR5z, QE4z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ4, ?_⟩
  change (Polynomial.map I3 QR4z) ^ 3 - Polynomial.map I3 QR5z =
    Q * Polynomial.map I3 QQ4z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ5z : ℤ[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + 2 * X ^ 8 + X ^ 10 + 2 * X ^ 11 + 2 * X ^ 13 + X ^ 14 + X ^ 15
noncomputable def QQ5 : (ZMod 3)[X] := Polynomial.map I3 QQ5z
noncomputable def QE5z : ℤ[X] := (-1) - X - X ^ 2 + X ^ 3 + 6 * X ^ 4 + 14 * X ^ 5 + 24 * X ^ 6 + 30 * X ^ 7 + 27 * X ^ 8 + 24 * X ^ 9 + 17 * X ^ 10 + 12 * X ^ 11 + 12 * X ^ 12 + 11 * X ^ 13 + 8 * X ^ 14 + 4 * X ^ 15 + X ^ 16 - X ^ 17 - X ^ 18 - 2 * X ^ 21 - 2 * X ^ 22 - X ^ 23

theorem Q_step_5 :
    Q ∣ QR5 ^ 3 - QR6 := by
  have hZ : QR5z ^ 3 = Qz * QQ5z + QR6z + 3 * QE5z := by
    simp only [QR5z, Qz, QQ5z, QR6z, QE5z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ5, ?_⟩
  change (Polynomial.map I3 QR5z) ^ 3 - Polynomial.map I3 QR6z =
    Q * Polynomial.map I3 QQ5z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ6z : ℤ[X] := X + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def QQ6 : (ZMod 3)[X] := Polynomial.map I3 QQ6z
noncomputable def QE6z : ℤ[X] := 3 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 + 7 * X ^ 5 + 11 * X ^ 6 + 13 * X ^ 7 + 17 * X ^ 8 + 19 * X ^ 9 + 21 * X ^ 10 + 21 * X ^ 11 + 26 * X ^ 12 + 20 * X ^ 13 + 23 * X ^ 14 + 22 * X ^ 15 + 15 * X ^ 16 + 9 * X ^ 17 + 16 * X ^ 18 + 6 * X ^ 19 + 5 * X ^ 20 + 6 * X ^ 21 + X ^ 22 - 2 * X ^ 23 + 2 * X ^ 24

theorem Q_step_6 :
    Q ∣ QR6 ^ 3 - QR7 := by
  have hZ : QR6z ^ 3 = Qz * QQ6z + QR7z + 3 * QE6z := by
    simp only [QR6z, Qz, QQ6z, QR7z, QE6z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ6, ?_⟩
  change (Polynomial.map I3 QR6z) ^ 3 - Polynomial.map I3 QR7z =
    Q * Polynomial.map I3 QQ6z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ7z : ℤ[X] := 2 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 10 + 2 * X ^ 11 + X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def QQ7 : (ZMod 3)[X] := Polynomial.map I3 QQ7z
noncomputable def QE7z : ℤ[X] := (-1) - X - X ^ 2 - X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 8 * X ^ 7 + 11 * X ^ 8 + 7 * X ^ 9 + 9 * X ^ 10 + 19 * X ^ 11 + 19 * X ^ 12 + 8 * X ^ 13 + 12 * X ^ 14 + 21 * X ^ 15 + 14 * X ^ 16 + 3 * X ^ 17 + 6 * X ^ 18 + 13 * X ^ 19 + 6 * X ^ 20 - 2 * X ^ 21 - X ^ 22 + 2 * X ^ 23 + 2 * X ^ 24

theorem Q_step_7 :
    Q ∣ QR7 ^ 3 - QR8 := by
  have hZ : QR7z ^ 3 = Qz * QQ7z + QR8z + 3 * QE7z := by
    simp only [QR7z, Qz, QQ7z, QR8z, QE7z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ7, ?_⟩
  change (Polynomial.map I3 QR7z) ^ 3 - Polynomial.map I3 QR8z =
    Q * Polynomial.map I3 QQ7z
  rw [hm]
  unfold Q
  ring

noncomputable def QQ8z : ℤ[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 8 + 2 * X ^ 9 + 2 * X ^ 12 + X ^ 13 + 2 * X ^ 14 + 2 * X ^ 15
noncomputable def QQ8 : (ZMod 3)[X] := Polynomial.map I3 QQ8z
noncomputable def QE8z : ℤ[X] := -X + X ^ 3 - 2 * X ^ 4 - X ^ 5 - 2 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 6 * X ^ 9 + 6 * X ^ 10 + 4 * X ^ 11 + 11 * X ^ 12 + 22 * X ^ 13 + 30 * X ^ 14 + 23 * X ^ 15 + 20 * X ^ 16 + 20 * X ^ 17 + 24 * X ^ 18 + 30 * X ^ 19 + 30 * X ^ 20 + 24 * X ^ 21 + 13 * X ^ 22 + 6 * X ^ 23 + 2 * X ^ 24

theorem Q_step_8 :
    Q ∣ QR8 ^ 3 - QR9 := by
  have hZ : QR8z ^ 3 = Qz * QQ8z + QR9z + 3 * QE8z := by
    simp only [QR8z, Qz, QQ8z, QR9z, QE8z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  refine ⟨QQ8, ?_⟩
  change (Polynomial.map I3 QR8z) ^ 3 - Polynomial.map I3 QR9z =
    Q * Polynomial.map I3 QQ8z
  rw [hm]
  unfold Q
  ring

theorem Q_chain_0 : Q ∣ X ^ (3 ^ 0) - QR0 := by
  have hR0 : QR0 = X := by
    unfold QR0
    simp [QR0z]
  rw [pow_zero, pow_one, hR0, sub_self]
  exact dvd_zero Q

theorem Q_chain_1 : Q ∣ X ^ (3 ^ 1) - QR1 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 0)
    (R := QR0) (R' := QR1) Q_chain_0 Q_step_0
  have hexp : 3 * 3 ^ 0 = 3 ^ 1 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_2 : Q ∣ X ^ (3 ^ 2) - QR2 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 1)
    (R := QR1) (R' := QR2) Q_chain_1 Q_step_1
  have hexp : 3 * 3 ^ 1 = 3 ^ 2 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_3 : Q ∣ X ^ (3 ^ 3) - QR3 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 2)
    (R := QR2) (R' := QR3) Q_chain_2 Q_step_2
  have hexp : 3 * 3 ^ 2 = 3 ^ 3 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_4 : Q ∣ X ^ (3 ^ 4) - QR4 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 3)
    (R := QR3) (R' := QR4) Q_chain_3 Q_step_3
  have hexp : 3 * 3 ^ 3 = 3 ^ 4 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_5 : Q ∣ X ^ (3 ^ 5) - QR5 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 4)
    (R := QR4) (R' := QR5) Q_chain_4 Q_step_4
  have hexp : 3 * 3 ^ 4 = 3 ^ 5 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_6 : Q ∣ X ^ (3 ^ 6) - QR6 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 5)
    (R := QR5) (R' := QR6) Q_chain_5 Q_step_5
  have hexp : 3 * 3 ^ 5 = 3 ^ 6 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_7 : Q ∣ X ^ (3 ^ 7) - QR7 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 6)
    (R := QR6) (R' := QR7) Q_chain_6 Q_step_6
  have hexp : 3 * 3 ^ 6 = 3 ^ 7 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_8 : Q ∣ X ^ (3 ^ 8) - QR8 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 7)
    (R := QR7) (R' := QR8) Q_chain_7 Q_step_7
  have hexp : 3 * 3 ^ 7 = 3 ^ 8 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_chain_9 : Q ∣ X ^ (3 ^ 9) - QR9 := by
  have h := dvd_pow_three_step (f := Q) (n := 3 ^ 8)
    (R := QR8) (R' := QR9) Q_chain_8 Q_step_8
  have hexp : 3 * 3 ^ 8 = 3 ^ 9 := by
    rw [mul_comm, ← pow_succ]
  simpa [hexp] using h

theorem Q_dvd_X_pow_sub_X : Q ∣ X ^ (3 : ℕ) ^ 9 - X := by
  have h := Q_chain_9
  have hR : QR9 = X := by
    unfold QR9
    simp [QR9z]
  rw [hR] at h
  exact h

noncomputable def QU1z : ℤ[X] := 2 + 2 * X + X ^ 2
noncomputable def QV1z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 7 + 2 * X ^ 8
noncomputable def QC1z : ℤ[X] := 1 + X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + 2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 2 * X ^ 10 + X ^ 11

theorem Q_coprime_R1 : IsCoprime Q (QR1 - X) := by
  have hZ : QU1z * Qz + QV1z * (QR1z - X) =
      1 + 3 * QC1z := by
    simp only [QU1z, QV1z, Qz, QR1z, QC1z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 QU1z, Polynomial.map I3 QV1z, hm⟩

theorem Q_coprime_1 : IsCoprime Q (X ^ (3 : ℕ) ^ 1 - X) := by
  obtain ⟨z, hz⟩ := Q_chain_1
  have hdec : X ^ (3 : ℕ) ^ 1 - X = (QR1 - X) + Q * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q_coprime_R1

noncomputable def QU3z : ℤ[X] := 2 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
noncomputable def QV3z : ℤ[X] := 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 8
noncomputable def QC3z : ℤ[X] := 1 + X + 2 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 + 3 * X ^ 5 + 6 * X ^ 6 + 8 * X ^ 7 + 8 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10 + 5 * X ^ 11 + 6 * X ^ 12 + 4 * X ^ 13 + 4 * X ^ 14 + 2 * X ^ 15 + X ^ 16

theorem Q_coprime_R3 : IsCoprime Q (QR3 - X) := by
  have hZ : QU3z * Qz + QV3z * (QR3z - X) =
      1 + 3 * QC3z := by
    simp only [QU3z, QV3z, Qz, QR3z, QC3z]
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  exact ⟨Polynomial.map I3 QU3z, Polynomial.map I3 QV3z, hm⟩

theorem Q_coprime_3 : IsCoprime Q (X ^ (3 : ℕ) ^ 3 - X) := by
  obtain ⟨z, hz⟩ := Q_chain_3
  have hdec : X ^ (3 : ℕ) ^ 3 - X = (QR3 - X) + Q * z := by
    rw [← hz]
    ring
  rw [hdec, IsCoprime.add_mul_left_right_iff]
  exact Q_coprime_R3

theorem Q_irreducible : Irreducible Q := by
  refine irreducible_of_rabin3 (f := Q) Q_deg (by norm_num : 0 < 9)
    Q_dvd_X_pow_sub_X ?_
  intro m hm hne
  have hmle : m ≤ 9 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m
  · simpa using Q_coprime_1
  · norm_num at hm
  · simpa using Q_coprime_3
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

theorem t9_goldbach :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧ P + Q = X ^ 9 := by
  refine ⟨P, Q, P_monic, P_deg, P_irreducible, Q_monic, Q_deg, Q_irreducible, ?_⟩
  have hZ : Qz = X ^ 9 - Pz + 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 7 + X ^ 8) := by
    unfold Qz Pz
    ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_sub, h3map,
    mul_zero, zero_mul, add_zero] at hm
  unfold Q
  rw [hm]
  exact add_sub_cancel _ _


end FormalDerivativeParity
