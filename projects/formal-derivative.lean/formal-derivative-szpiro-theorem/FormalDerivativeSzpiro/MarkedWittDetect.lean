import FormalDerivativeSzpiro.MarkedWittScale

/-! A weighted polynomial difference detects the second coordinate
if its pure top coefficient survives at the node. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
variable {K : Type*} [Field K]

theorem contact_power_order {V : K[X]} (hv : V ≠ 0) (z : K) (m : ℕ) :
    rootMultiplicity z (V^m) = rootMultiplicity z V * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hv) hv), ih, Nat.mul_succ]

theorem contact_detect {V a : K[X]} {z : K} {m r : ℕ} (hm : 0 < m)
    (ha : eval z a ≠ 0) (b : ℕ → K[X])
    (hb : ∀ i < m, (X - C z)^(r*(m-i)) ∣ b i)
    (h : (X - C z)^(r*m) ∣ (∑ i ∈ Finset.range m, b i * V^i) + a * V^m) :
    (X - C z)^r ∣ V := by
  by_cases hv : V = 0
  · simp [hv]
  rw [← le_rootMultiplicity_iff hv]
  by_contra! hlt
  let k := rootMultiplicity z V
  have hk : k < r := hlt
  have low : (X - C z)^(k*m+1) ∣ ∑ i ∈ Finset.range m, b i * V^i := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hs : k*m < r*(m-i)+k*i := by
      have h1 := Nat.mul_lt_mul_of_pos_right hk (Nat.sub_pos_of_lt hi')
      calc
        k*m = k*(m-i)+k*i := by rw [← Nat.mul_add, Nat.sub_add_cancel hi'.le]
        _ < r*(m-i)+k*i := Nat.add_lt_add_right h1 (k*i)
    apply (pow_dvd_pow (X - C z) hs).trans
    rw [pow_add, pow_mul _ k i]
    exact mul_dvd_mul (hb i hi') (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd V z) i)
  have hall := (pow_dvd_pow (X - C z) (show k*m + 1 ≤ r*m from
    Nat.mul_lt_mul_of_pos_right hk hm)).trans h
  have ht := (dvd_add_right low).mp hall
  have ha0 : a ≠ 0 := fun he => ha (by rw [he, eval_zero])
  have hne := mul_ne_zero ha0 (pow_ne_zero m hv)
  rw [← le_rootMultiplicity_iff hne, rootMultiplicity_mul hne,
    rootMultiplicity_eq_zero (show ¬ IsRoot a z from ha), zero_add, contact_power_order hv] at ht
  exact (Nat.not_succ_le_self (k*m)) ht

end FormalDerivative.Szpiro.FieldProfile.Line
