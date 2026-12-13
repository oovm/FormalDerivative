module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! For nonunit ordered pairs the two logarithmic derivatives agree
after summation. Their sum is the derivative of the product, including
the diagonal with its true multiplicity. No multiplicativity of a is needed. -/

namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

def nonunitFactors (n : ℕ) := n.properDivisors.filter fun d => 1 < d

theorem nonunitFactors_flip {n d : ℕ} (hd : d ∈ nonunitFactors n) :
    n/d ∈ nonunitFactors n ∧ n/(n/d) = d := by
  obtain ⟨hp,h⟩ := mem_filter.mp hd
  have hq := Nat.one_lt_div_of_mem_properDivisors hp
  have he := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hp).1
  have he' : n/d * d = n := (mul_comm _ _).trans he
  have hpos : 0 < n/d := by omega
  have hlt : n/d < n := (lt_mul_of_one_lt_right hpos h).trans_eq he'
  exact ⟨mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨⟨d,he'.symm⟩,hlt⟩,hq⟩,
    Nat.div_eq_of_eq_mul_right hpos he'.symm⟩

noncomputable def nonunitPairCount (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ nonunitFactors n, a d * a (n/d)

theorem nonunitPairCount_log (a : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ nonunitFactors n, Real.log d * a d * a (n/d)) =
      Real.log n * nonunitPairCount a n / 2 := by
  let S := nonunitFactors n
  have flip : (∑ d ∈ S, Real.log d * a d * a (n/d)) =
      ∑ d ∈ S, Real.log (n/d : ℕ) * a d * a (n/d) := by
    refine sum_bij (fun d _ => n/d) (fun d hd => (nonunitFactors_flip hd).1) ?_ ?_ ?_
    · intro d hd e he heq
      exact (nonunitFactors_flip hd).2.symm.trans
        ((congrArg (fun j => n/j) heq).trans (nonunitFactors_flip he).2)
    · exact fun d hd => ⟨n/d,(nonunitFactors_flip hd).1,(nonunitFactors_flip hd).2⟩
    · intro d hd
      rw [(nonunitFactors_flip hd).2]
      ring
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [flip]
  rw [← sum_add_distrib,nonunitPairCount,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hp := (mem_filter.mp hd).1
  have he := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hp).1
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_properDivisors hp).ne'
  have hq0 : ((n/d : ℕ):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_lt_div_of_mem_properDivisors hp).ne_zero
  have hlog := Real.log_mul hd0 hq0
  rw [← Nat.cast_mul,he] at hlog
  rw [hlog]
  ring

end FormalDerivativeElementary
