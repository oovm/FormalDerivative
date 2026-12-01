import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

import FormalDerivativeParity.Grading.PolynomialOmega
import FormalDerivativeParity.Problems.PolynomialQuadratic

/-!
# `𝔽₅[T]` 上的正反例

`T ^ 2 + 2` 在 `𝔽₅` 上不可约，`T ^ 2 + 1 = (T - 2) (T - 3)` 可约。
两者都不被 `T` 整除，所以“是否被 `T` 整除”这一观测无法区分它们；
但前者的判别式 `2` 是非平方，后者的判别式 `1` 是平方。
额外的一项判别式观测把这两类分开了。

重因子对照：`(T - 2) ^ 2` 与 `(T - 2) ^ 3` 的因子数不同，
`lambda` 分别为 `+1` 与 `-1`；`lambda` 不区分一个因子与三个因子。
判别式在重因子时为零的事实留作后续形式化。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 五元域 `𝔽₅`。 -/
abbrev F5 := ZMod 5

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem not_isSquare_two : ¬ IsSquare (2 : F5) := by
  decide

theorem isSquare_one : IsSquare (1 : F5) :=
  ⟨1, by decide⟩

/-- `T ^ 2 + 2`。 -/
noncomputable def fIrr : F5[X] := quadPoly (K := F5) 0 2

/-- `T ^ 2 + 1`。 -/
noncomputable def fRed : F5[X] := quadPoly (K := F5) 0 1

theorem fIrr_irreducible : Irreducible fIrr := by
  rw [fIrr, quadPoly_irreducible_iff_not_isSquare (by decide : (2 : F5) ≠ 0)]
  have h : (0 : F5) ^ 2 - 4 * 2 = 2 := by decide
  rw [h]
  exact not_isSquare_two

theorem fRed_not_irreducible : ¬ Irreducible fRed := by
  rw [fRed, quadPoly_irreducible_iff_not_isSquare (by decide : (2 : F5) ≠ 0)]
  intro h
  apply h
  have h1 : (0 : F5) ^ 2 - 4 * 1 = 1 := by decide
  rw [h1]
  exact isSquare_one

/-- `T ^ 2 + 1 = (T - 2) (T - 3)`。 -/
theorem fRed_factor : fRed = linearPoly (2 : F5) * linearPoly (3 : F5) := by
  calc
    fRed = X ^ 2 + C 1 := by simp [fRed, quadPoly]
    _ = X ^ 2 - (C 2 + C 3) * X + C 2 * C 3 := by
      rw [← C_add, ← C_mul]
      have h5 : (2 : F5) + 3 = 0 := by decide
      have h6 : (2 : F5) * 3 = 1 := by decide
      rw [h5, h6]
      simp
    _ = linearPoly (2 : F5) * linearPoly (3 : F5) := by
      simp [linearPoly]
      ring

theorem omega_fIrr : omegaPoly fIrr = 1 :=
  omegaPoly_irreducible fIrr_irreducible

theorem omega_fRed : omegaPoly fRed = 2 := by
  rw [fRed_factor]
  rw [omegaPoly_mul (linearPoly_monic 2).ne_zero (linearPoly_monic 3).ne_zero,
    omegaPoly_irreducible (linearPoly_irreducible 2),
    omegaPoly_irreducible (linearPoly_irreducible 3)]

theorem fIrr_coeff_zero : fIrr.coeff 0 = 2 := by
  simp [fIrr, quadPoly]

theorem fRed_coeff_zero : fRed.coeff 0 = 1 := by
  simp [fRed, quadPoly]

theorem fIrr_not_dvd_X : ¬ X ∣ fIrr := by
  rw [Polynomial.X_dvd_iff, fIrr_coeff_zero]
  decide

theorem fRed_not_dvd_X : ¬ X ∣ fRed := by
  rw [Polynomial.X_dvd_iff, fRed_coeff_zero]
  decide

theorem discr_fIrr : Polynomial.discr fIrr = 2 := by
  rw [fIrr, quadPoly_discr]
  decide

theorem discr_fRed : Polynomial.discr fRed = 1 := by
  rw [fRed, quadPoly_discr]
  decide

/-- 同一 `T`-整除观测下，判别式观测把两类分开。 -/
theorem discriminant_separates :
    omegaPoly fIrr = 1 ∧ omegaPoly fRed = 2 ∧
      (¬ X ∣ fIrr) ∧ (¬ X ∣ fRed) ∧
      (¬ IsSquare (Polynomial.discr fIrr)) ∧ IsSquare (Polynomial.discr fRed) := by
  rw [discr_fIrr, discr_fRed]
  exact ⟨omega_fIrr, omega_fRed, fIrr_not_dvd_X, fRed_not_dvd_X, not_isSquare_two, isSquare_one⟩

/-- `(T - 2) ^ 2`。 -/
noncomputable def fDouble : F5[X] := (linearPoly (2 : F5)) ^ 2

/-- `(T - 2) ^ 3`。 -/
noncomputable def fTriple : F5[X] := (linearPoly (2 : F5)) ^ 3

theorem omega_fDouble : omegaPoly fDouble = 2 := by
  unfold fDouble
  rw [omegaPoly_pow (linearPoly_monic 2).ne_zero,
    omegaPoly_irreducible (linearPoly_irreducible 2)]

theorem omega_fTriple : omegaPoly fTriple = 3 := by
  unfold fTriple
  rw [omegaPoly_pow (linearPoly_monic 2).ne_zero,
    omegaPoly_irreducible (linearPoly_irreducible 2)]

theorem lambda_fIrr : lambdaPoly fIrr = -1 := by
  rw [lambdaPoly, omega_fIrr]
  norm_num

theorem lambda_fRed : lambdaPoly fRed = 1 := by
  rw [lambdaPoly, omega_fRed]
  norm_num

theorem lambda_fDouble : lambdaPoly fDouble = 1 := by
  rw [lambdaPoly, omega_fDouble]
  norm_num

theorem lambda_fTriple : lambdaPoly fTriple = -1 := by
  rw [lambdaPoly, omega_fTriple]
  norm_num

/-- `lambda` 相同，但一个因子与三个因子的次数不同。 -/
theorem lambda_does_not_determine_factor_count :
    lambdaPoly fIrr = lambdaPoly fTriple ∧ omegaPoly fIrr ≠ omegaPoly fTriple := by
  rw [lambda_fIrr, lambda_fTriple, omega_fIrr, omega_fTriple]
  constructor
  · rfl
  · norm_num

/-- 重因子只改变因子数：`Ω` 从 `2` 到 `3`，而 `lambda` 仍取 `±1`。 -/
theorem repeated_factor_lambda_blind :
    lambdaPoly fDouble = 1 ∧ lambdaPoly fTriple = -1 ∧
      omegaPoly fDouble = 2 ∧ omegaPoly fTriple = 3 :=
  ⟨lambda_fDouble, lambda_fTriple, omega_fDouble, omega_fTriple⟩

/-- `d = 2` 的 Pellet 公式：不可约的 `T ^ 2 + 2` 取 `λ = (-1) ^ 2 χ(disc)`。 -/
theorem pellet_fIrr :
    lambdaPoly fIrr = (-1 : ℤ) ^ 2 * discrChar (Polynomial.discr fIrr) := by
  rw [discr_fIrr]
  unfold discrChar
  rw [if_neg not_isSquare_two]
  norm_num [lambda_fIrr]

/-- `d = 2` 的 Pellet 公式：可约的 `T ^ 2 + 1` 取 `λ = (-1) ^ 2 χ(disc)`。 -/
theorem pellet_fRed :
    lambdaPoly fRed = (-1 : ℤ) ^ 2 * discrChar (Polynomial.discr fRed) := by
  rw [discr_fRed]
  unfold discrChar
  rw [if_pos isSquare_one]
  norm_num [lambda_fRed]

/-- `d = 3` 的可约实例：`T ^ 3 + 2 T = T (T ^ 2 + 2)`，因子数 `Ω = 2`。 -/
noncomputable def cubicRed : F5[X] := X ^ 3 + C 2 * X

theorem cubicRed_factor : cubicRed = X * fIrr := by
  unfold cubicRed fIrr quadPoly
  ring_nf
  simp

theorem omega_cubicRed : omegaPoly cubicRed = 2 := by
  rw [cubicRed_factor]
  rw [omegaPoly_mul (a := X) (b := fIrr) X_ne_zero
    (quadPoly_monic (K := F5) 0 2).ne_zero]
  rw [omegaPoly_irreducible irreducible_X, omega_fIrr]

theorem lambda_cubicRed : lambdaPoly cubicRed = 1 := by
  rw [lambdaPoly, omega_cubicRed]
  norm_num

theorem cubicRed_degree : cubicRed.degree = 3 := by
  unfold cubicRed
  compute_degree!

theorem discr_cubicRed : Polynomial.discr cubicRed = 3 := by
  rw [Polynomial.discr_of_degree_eq_three cubicRed_degree]
  simp [cubicRed]
  decide

theorem not_isSquare_three : ¬ IsSquare (3 : F5) := by
  decide

/-- `d = 3` 的 Pellet 公式：可约的 `T ^ 3 + 2 T` 取 `λ = (-1) ^ 3 χ(disc)`，
判别式 `3` 非平方，故右边为 `+1`，与 `Ω = 2` 一致。 -/
theorem pellet_cubicRed :
    lambdaPoly cubicRed = (-1 : ℤ) ^ 3 * discrChar (Polynomial.discr cubicRed) := by
  rw [discr_cubicRed]
  unfold discrChar
  rw [if_neg not_isSquare_three]
  norm_num [lambda_cubicRed]

end FormalDerivativeParity
