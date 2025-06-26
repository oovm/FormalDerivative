import FormalDerivativeParity.Problems.PolynomialCubeDerivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# 形式导数的双平方自由首例

蓝图 §7.3 的纸面定理 7.6 的代数核心：对首一 `h` 次 `H` 与 `deg A < h`，令

    P_A = A ^ 3 + X ^ (3h - 1),    Q_A = H ^ 3 - P_A.

在特征三下 `P_A' = -X ^ (3h - 2)`、`Q_A' = X ^ (3h - 2)`。因此任何重因子都必须整除
相应的导数，即只能是 `X`。本模块证明：

* `derivative_family_P` / `derivative_family_Q`：两端的导数公式；
* `no_sq_dvd_family_P`：`P_A` 没有平方不可约因子当且仅当 `A(0) ≠ 0`；
* `no_sq_dvd_family_Q`：`Q_A` 没有平方不可约因子当且仅当 `A(0) ≠ H(0)`.

这是“形式导数排除全部重因子，且论证与次数无关”的形式化版本；表示计数与判别式
的单项式形式另见纸面定理 7.6、7.7。
-/

namespace FormalDerivativeParity

open Polynomial

/-- `X ^ (3h - 1)` 在特征三下的导数。 -/
theorem derivative_X_pow_three_mul_sub_one {h : ℕ} (hh : 1 ≤ h) :
    derivative (X ^ (3 * h - 1) : (ZMod 3)[X]) = - X ^ (3 * h - 2) := by
  rw [derivative_X_pow]
  have hcoeff : ((3 * h - 1 : ℕ) : ZMod 3) = -1 := by
    have hdecomp : 3 * h - 1 = 3 * (h - 1) + 2 := by omega
    rw [hdecomp]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add]
    decide
  have hexp : 3 * h - 1 - 1 = 3 * h - 2 := by omega
  rw [hcoeff, hexp]
  simp

/-- 族 `P_A` 的导数。 -/
theorem derivative_family_P (A : (ZMod 3)[X]) {h : ℕ} (hh : 1 ≤ h) :
    derivative (A ^ 3 + X ^ (3 * h - 1) : (ZMod 3)[X]) = - X ^ (3 * h - 2) := by
  rw [derivative_add, derivative_cube, derivative_X_pow_three_mul_sub_one hh, zero_add]

/-- 族 `Q_A` 的导数。 -/
theorem derivative_family_Q (A H : (ZMod 3)[X]) {h : ℕ} (hh : 1 ≤ h) :
    derivative (H ^ 3 - (A ^ 3 + X ^ (3 * h - 1)) : (ZMod 3)[X]) =
      X ^ (3 * h - 2) := by
  rw [derivative_sub, derivative_cube, derivative_family_P A hh]
  ring

/-- `P_A` 的双平方自由判据：没有平方不可约因子当且仅当 `A(0) ≠ 0`。 -/
theorem no_sq_dvd_family_P {h : ℕ} (hh : 1 ≤ h) (A : Polynomial.degreeLT (ZMod 3) h) :
    (∀ L : (ZMod 3)[X], Irreducible L →
      ¬ L ^ 2 ∣ ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)))
      ↔ (A : (ZMod 3)[X]).eval 0 ≠ 0 := by
  classical
  constructor
  · intro hgood hA0
    apply hgood X irreducible_X
    have hX : X ∣ (A : (ZMod 3)[X]) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hA0
    obtain ⟨B, hB⟩ := hX
    refine ⟨X * B ^ 3 + X ^ (3 * h - 3), ?_⟩
    rw [hB]
    have hexp : 3 * h - 1 = 2 + (3 * h - 3) := by omega
    rw [hexp, pow_add]
    ring
  · intro hA0 L hirr hL2
    have hLdvd : L ∣ derivative ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)) := by
      have := pow_sub_one_dvd_derivative_of_pow_dvd (q := L)
        (p := (A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)) (n := 2) hL2
      simpa using this
    rw [derivative_family_P (A : (ZMod 3)[X]) hh] at hLdvd
    have hLprime : Prime L := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hpow : L ∣ X ^ (3 * h - 2) := dvd_neg.mp hLdvd
    have hLX : L ∣ X := hLprime.dvd_of_dvd_pow hpow
    have hXL : X ∣ L := by
      have hassoc : Associated L X := hirr.associated_of_dvd irreducible_X hLX
      exact hassoc.symm.dvd
    have hL2' : L * L ∣ (A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1) := by
      simpa [pow_two] using hL2
    have hLP : L ∣ (A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1) :=
      (dvd_mul_right L L).trans hL2'
    have hXP : X ∣ (A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1) := hXL.trans hLP
    have hP0 : ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)).eval 0 = 0 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hXP
      exact hXP
    have hA0' : (A : (ZMod 3)[X]).eval 0 ^ 3 = 0 := by
      have hexp : 3 * h - 1 ≠ 0 := by omega
      simpa [hexp] using hP0
    rw [zmod3_cube] at hA0'
    exact hA0 hA0'

/-- `Q_A` 的双平方自由判据：没有平方不可约因子当且仅当 `A(0) ≠ H(0)`。 -/
theorem no_sq_dvd_family_Q {h : ℕ} (hh : 1 ≤ h) (H : (ZMod 3)[X])
    (A : Polynomial.degreeLT (ZMod 3) h) :
    (∀ L : (ZMod 3)[X], Irreducible L →
      ¬ L ^ 2 ∣ (H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1))))
      ↔ (A : (ZMod 3)[X]).eval 0 ≠ H.eval 0 := by
  classical
  constructor
  · intro hgood hA0
    apply hgood X irreducible_X
    -- H(0) = A(0) ⇒ X ∣ H - A ⇒ X^2 ∣ (H-A)^3 - X^(3h-1)
    have hHX : X ∣ H - (A : (ZMod 3)[X]) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      rw [Polynomial.eval_sub, hA0]
      simp
    obtain ⟨B, hB⟩ := hHX
    refine ⟨X * B ^ 3 - X ^ (3 * h - 3), ?_⟩
    have hQ : H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)) =
        (H - (A : (ZMod 3)[X])) ^ 3 - X ^ (3 * h - 1) := by
      have hcube : H ^ 3 - (A : (ZMod 3)[X]) ^ 3 = (H - (A : (ZMod 3)[X])) ^ 3 := by
        rw [sub_pow_char]
      rw [← hcube]
      ring
    rw [hQ, hB]
    have hexp : 3 * h - 1 = 2 + (3 * h - 3) := by omega
    rw [hexp, pow_add]
    ring
  · intro hA0 L hirr hL2
    have hLdvd : L ∣ derivative (H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1))) := by
      have := pow_sub_one_dvd_derivative_of_pow_dvd (q := L)
        (p := H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1))) (n := 2) hL2
      simpa using this
    rw [derivative_family_Q (A : (ZMod 3)[X]) H hh] at hLdvd
    have hLprime : Prime L := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hLX : L ∣ X := hLprime.dvd_of_dvd_pow hLdvd
    have hXL : X ∣ L := by
      have hassoc : Associated L X := hirr.associated_of_dvd irreducible_X hLX
      exact hassoc.symm.dvd
    have hL2' : L * L ∣ H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)) := by
      simpa [pow_two] using hL2
    have hLP : L ∣ H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)) :=
      (dvd_mul_right L L).trans hL2'
    have hXP : X ∣ H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1)) := hXL.trans hLP
    have hQ0 : (H ^ 3 - ((A : (ZMod 3)[X]) ^ 3 + X ^ (3 * h - 1))).eval 0 = 0 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hXP
      exact hXP
    have hH0 : H.eval 0 ^ 3 - (A : (ZMod 3)[X]).eval 0 ^ 3 = 0 := by
      have hexp : 3 * h - 1 ≠ 0 := by omega
      simpa [hexp] using hQ0
    have hcube : H.eval 0 ^ 3 = H.eval 0 := zmod3_cube (H.eval 0)
    have hcubeA : (A : (ZMod 3)[X]).eval 0 ^ 3 = (A : (ZMod 3)[X]).eval 0 :=
      zmod3_cube _
    rw [hcube, hcubeA] at hH0
    exact hA0 (sub_eq_zero.mp hH0).symm

-- 公理审计
#print axioms derivative_X_pow_three_mul_sub_one
#print axioms derivative_family_P
#print axioms derivative_family_Q
#print axioms no_sq_dvd_family_P
#print axioms no_sq_dvd_family_Q

end FormalDerivativeParity
