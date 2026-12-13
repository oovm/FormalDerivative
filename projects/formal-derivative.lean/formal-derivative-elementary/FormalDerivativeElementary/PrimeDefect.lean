import FormalDerivative.Relations.MeasuredDefect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity

/-! The signed prime sum is the split entropy; total variation retains
the height that disappears by cancellation. -/
namespace FormalDerivativeElementary.PrimeDefect
open Finset FormalDerivative
set_option autoImplicit false

noncomputable def energy (n p : ℕ) : ℝ :=
  (n : ℝ) * (n.factorization p * Real.log p)

noncomputable def localDefect (a b p : ℕ) : ℝ :=
  energy (a+b) p - energy a p - energy b p

def support (a b : ℕ) : Finset ℕ :=
  ((a+b).factorization.support ∪ a.factorization.support) ∪ b.factorization.support

noncomputable def splitEntropy (a b : ℝ) : ℝ :=
  -(a/(a+b))*Real.log (a/(a+b)) - (b/(a+b))*Real.log (b/(a+b))

theorem energy_sum {n : ℕ} {S : Finset ℕ} (h : n.factorization.support ⊆ S) :
    ∑ p ∈ S, energy n p = (n:ℝ) * Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.mul_sum]
  refine (sum_subset h ?_).symm
  intro p _ hp
  simp [energy, Finsupp.notMem_support_iff.mp hp]

theorem energy_nonneg (n p : ℕ) : 0 ≤ energy n p := by
  by_cases hp : p.Prime
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hp.one_le)))
  · simp [energy, Nat.factorization_eq_zero_of_not_prime n hp]

theorem defect_entropy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    additiveDefect (fun t : ℝ => t * Real.log t) x y = (x+y) * splitEntropy x y := by
  have h := (add_pos hx hy).ne'
  unfold additiveDefect splitEntropy
  rw [Real.log_div hx.ne' h, Real.log_div hy.ne' h]
  field_simp
  ring

theorem signed_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ p ∈ support a b, localDefect a b p =
      ((a:ℝ)+b) * splitEntropy a b := by
  rw [← defect_entropy (by exact_mod_cast ha : (0:ℝ) < a) (by exact_mod_cast hb : (0:ℝ) < b)]
  unfold localDefect additiveDefect
  rw [sum_sub_distrib, sum_sub_distrib,
    energy_sum (n := a+b) (by unfold support; exact subset_union_left.trans subset_union_left),
    energy_sum (n := a) (by unfold support; exact subset_union_right.trans subset_union_left),
    energy_sum (n := b) (by unfold support; exact subset_union_right), Nat.cast_add]

theorem local_abs {a b : ℕ} (h : a.Coprime b) (p : ℕ) :
    |localDefect a b p| = energy (a+b) p + energy a p + energy b p := by
  unfold localDefect
  by_cases hp : p.Prime
  · by_cases hc : p ∣ a+b
    · have hna : ¬p ∣ a := fun ha => hp.not_dvd_one (by
        have hd := Nat.dvd_gcd hc ha
        rwa [(Nat.coprime_self_add_left.mpr h.symm).gcd_eq_one] at hd)
      have hnb : ¬p ∣ b := fun hb => hp.not_dvd_one (by
        have hd := Nat.dvd_gcd hc hb
        rwa [(Nat.coprime_add_self_left.mpr h).gcd_eq_one] at hd)
      have ea : energy a p = 0 := by simp [energy, Nat.factorization_eq_zero_of_not_dvd hna]
      have eb : energy b p = 0 := by simp [energy, Nat.factorization_eq_zero_of_not_dvd hnb]
      simp [ea, eb, abs_of_nonneg (energy_nonneg (a+b) p)]
    · have ec : energy (a+b) p = 0 := by simp [energy, Nat.factorization_eq_zero_of_not_dvd hc]
      rw [ec, zero_sub, zero_add, ← neg_add', abs_neg,
        abs_of_nonneg (add_nonneg (energy_nonneg a p) (energy_nonneg b p))]
  · simp [energy, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The output height can be recovered without any cancellation estimate. -/
theorem recover_height {a b : ℕ} (h : a.Coprime b) :
    (∑ p ∈ support a b, |localDefect a b p|) +
      (∑ p ∈ support a b, localDefect a b p) = 2 * ((a+b:ℕ):ℝ) * Real.log (a+b:ℕ) := by
  rw [← sum_add_distrib, mul_assoc, ← energy_sum (n := a+b) (S := support a b)
    (by unfold support; exact subset_union_left.trans subset_union_left), Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [local_abs h, localDefect]
  ring

end FormalDerivativeElementary.PrimeDefect
