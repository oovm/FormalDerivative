import Mathlib.Data.Nat.Choose.Dvd
import FormalDerivativeSzpiro.MarkedPowerEquivalence

/-! At a finite place the intermediate binomial terms in the prime step
are all divisible by the degree and at least quadratic in the displacement. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem power_nat_integral (P : Place K) (n : ℕ) : P.valuation K (n:K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (P.valuation K).map_add_le ih (map_one _).le

private theorem prime_middle_expansion (y : K) (k : ℕ) :
    (1+y)^(k+2) - 1 - ((↑(k+2 : ℕ):K)*y + y^(k+2)) =
      ∑ i ∈ range k, y^(i+2) * ((k+2).choose (i+2) : K) := by
  rw [add_comm (1:K),add_pow,sum_range_succ,sum_range_succ',sum_range_succ']
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,pow_zero,Nat.choose_zero_right,
    Nat.choose_one_right,pow_one,zero_add,one_mul]
  ring

theorem prime_step_remainder (P : Place K) {p : ℕ} (hp : p.Prime)
    {y : K} (hy : P.valuation K y ≤ 1) :
    P.valuation K ((1+y)^p - 1 - ((p:K)*y + y^p)) ≤
      P.valuation K (p:K) * (P.valuation K y)^2 := by
  let v := P.valuation K
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  rw [prime_middle_expansion]
  apply v.map_sum_le
  intro i hi
  have hik := mem_range.mp hi
  obtain ⟨a,ha⟩ := Nat.Prime.dvd_choose_self hp (show i+2 ≠ 0 by omega) (by omega)
  rw [map_mul,map_pow,ha,Nat.cast_mul,map_mul,mul_comm (v y ^ (i+2))]
  exact mul_le_mul (mul_le_of_le_one_right zero_le (power_nat_integral P a))
    (pow_le_pow_of_le_one zero_le hy (by omega)) zero_le zero_le

theorem prime_step_linear_or_power (P : Place K) {p : ℕ} (hp : p.Prime)
    {y : K} (hy : P.valuation K y < 1)
    (hne : P.valuation K (p:K) * P.valuation K y ≠ (P.valuation K y)^p) :
    P.valuation K ((1+y)^p - 1) =
      max (P.valuation K (p:K) * P.valuation K y) ((P.valuation K y)^p) := by
  let v := P.valuation K
  have h0 : y ≠ 0 := by
    intro e
    apply hne
    rw [e,map_zero,mul_zero,zero_pow hp.ne_zero]
  have ha := zero_lt_iff.mpr (v.ne_zero_iff.mpr h0)
  have hb := zero_lt_iff.mpr (v.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero : (p:K) ≠ 0))
  have hs : v ((p:K)*y + y^p) = max (v (p:K) * v y) (v y ^ p) := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [v.map_add_eq_of_lt_right (by rw [map_mul,map_pow]; exact h),map_pow,max_eq_right h.le]
    · rw [v.map_add_eq_of_lt_left (by rw [map_mul,map_pow]; exact h),map_mul,max_eq_left h.le]
  refine Eq.trans (v.map_eq_of_sub_lt (x := (p:K)*y + y^p) ?_) hs
  rw [hs]
  have hsq : (v y)^2 < v y := by
    rw [sq]
    exact (mul_lt_mul_of_pos_left hy ha).trans_eq (mul_one _)
  exact (prime_step_remainder P hp hy.le).trans_lt
    ((mul_lt_mul_of_pos_left hsq hb).trans_le (le_max_left _ _))

end FormalDerivative.Szpiro.FieldProfile.Line
