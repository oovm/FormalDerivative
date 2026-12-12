import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Transferring smallness at a true point to jets at an approximation

The arithmetic input separates nonzero coefficients from zero. A bound
on each Taylor remainder then rules out the first nonzero coefficient.
-/

noncomputable section

namespace FormalDerivativeSchanuel.JetTransfer

/-- The bound applies to one displacement and one coefficient sequence.
Neither the separation of nonzero coefficients nor the Taylor remainder
estimate follows from smallness of the final value alone. -/
theorem vanish {r : ℕ} {a : ℕ → ℂ} {u v : ℂ} {B M : ℝ}
    (hu : 0 < ‖u‖) (hu1 : ‖u‖ ≤ 1) (hgap : M * ‖u‖ < B)
    (hsep : ∀ j < r, a j ≠ 0 → B ≤ ‖a j‖)
    (hrem : ∀ n ≤ r, ‖v - ∑ j ∈ Finset.range n, a j * u ^ j‖ ≤ M * ‖u‖ ^ n)
    (hsmall : ‖v‖ < (B - M * ‖u‖) * ‖u‖ ^ r) :
    ∀ j < r, a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hz : ∑ i ∈ Finset.range j, a i * u ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij := Finset.mem_range.mp hi
      rw [ih i hij (hij.trans hj), zero_mul]
    have ht := hrem (j+1) hj
    rw [Finset.sum_range_succ, hz, zero_add, pow_succ ‖u‖] at ht
    have hv : ‖v‖ < (B - M * ‖u‖) * ‖u‖ ^ j :=
      hsmall.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu.le hu1 hj.le) (sub_nonneg.mpr hgap.le))
    by_contra hne
    have low := mul_le_mul_of_nonneg_right (hsep j hj hne) (pow_pos hu j).le
    have up : ‖a j * u ^ j‖ ≤ ‖v‖ + ‖v - a j * u ^ j‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le v (v - a j * u ^ j)
    rw [norm_mul, norm_pow] at up
    linarith

end FormalDerivativeSchanuel.JetTransfer
