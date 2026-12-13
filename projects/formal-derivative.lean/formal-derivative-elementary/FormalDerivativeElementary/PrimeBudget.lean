import FormalDerivativeElementary.PrimeDefect
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith

/-! Sharp relative correction budget for one primitive sum. The correction
is chosen separately for that sum; no integrality or height condition is imposed. -/
namespace FormalDerivativeElementary.PrimeDefect
open Finset
set_option autoImplicit false

def CanBalance (S : Finset ℕ) (d : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, (∀ p ∈ S, |t p| ≤ r) ∧ ∑ p ∈ S, (1 + t p) * d p = 0

theorem balance_iff (S : Finset ℕ) (d : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    CanBalance S d r ↔ |∑ p ∈ S, d p| ≤ r * ∑ p ∈ S, |d p| := by
  constructor
  · rintro ⟨t, ht, he⟩
    simp only [add_mul, one_mul, sum_add_distrib] at he
    rw [eq_neg_of_add_eq_zero_left he, abs_neg, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ht p hp) (abs_nonneg _)
  · intro h
    let m := ∑ p ∈ S, |d p|
    let s := ∑ p ∈ S, d p
    have hm : 0 ≤ m := sum_nonneg fun _ _ => abs_nonneg _
    rcases hm.eq_or_lt with hz | hp
    · have hs : s = 0 := abs_nonpos_iff.mp (h.trans (by change r * m ≤ 0; rw [← hz, mul_zero]))
      exact ⟨fun _ => 0, fun _ _ => by simpa using hr, by simpa [s] using hs⟩
    let k := s / m
    have hk : |k| ≤ r := by
      rw [show k = s / m from rfl, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact h
    let t := fun p => if 0 ≤ d p then -k else k
    refine ⟨t, fun p _ => ?_, ?_⟩
    · unfold t
      split <;> simpa using hk
    · have step (p : ℕ) : (1 + t p) * d p = d p - k * |d p| := by
        unfold t
        split
        · rw [abs_of_nonneg (by assumption)]
          ring
        · rename_i hn
          rw [abs_of_neg (lt_of_not_ge hn)]
          ring
      simp_rw [step]
      rw [sum_sub_distrib, ← mul_sum]
      change s - s / m * m = 0
      rw [div_mul_cancel₀ _ hp.ne', sub_self]

theorem prime_balance_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b)
    {r : ℝ} (hr : 0 ≤ r) :
    CanBalance (support a b) (localDefect a b) r ↔
      |splitEntropy a b| ≤ r * (2 * Real.log (a+b:ℕ) - splitEntropy a b) := by
  have hp : 0 < (a:ℝ) + b := by positivity
  have he := recover_height h
  rw [signed_sum ha hb, Nat.cast_add] at he
  rw [balance_iff _ _ hr, signed_sum ha hb, abs_mul, abs_of_pos hp,
    eq_sub_of_add_eq he, Nat.cast_add]
  refine Iff.trans ?_ (mul_le_mul_iff_right₀ hp)
  ring

theorem splitEntropy_eq_binEntropy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    splitEntropy x y = Real.binEntropy (x / (x+y)) := by
  have h : 1 - x / (x+y) = y / (x+y) := by field_simp; ring
  rw [splitEntropy, Real.binEntropy, h, Real.log_inv, Real.log_inv]
  ring

theorem uniform_balance {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    CanBalance (support a b) (localDefect a b)
      (Real.log 2 / (2 * Real.log (a+b:ℕ) - Real.log 2)) := by
  have hc : (2 : ℝ) ≤ ↑(a+b:ℕ) := by exact_mod_cast (by omega : 2 ≤ a+b)
  have hc' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hc
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < 2 * Real.log (a+b:ℕ) - Real.log 2 := by linarith
  have hr := div_nonneg hl.le hd.le
  rw [prime_balance_iff ha hb h hr, splitEntropy_eq_binEntropy (by positivity) (by positivity)]
  have hx : (a:ℝ) / (a+b) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  rw [abs_of_nonneg (Real.binEntropy_nonneg (by positivity) hx)]
  have hu := Real.binEntropy_le_log_two (p := (a:ℝ)/(a+b))
  refine hu.trans ?_
  conv_lhs => rw [← div_mul_cancel₀ (Real.log 2) hd.ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) hr

end FormalDerivativeElementary.PrimeDefect
