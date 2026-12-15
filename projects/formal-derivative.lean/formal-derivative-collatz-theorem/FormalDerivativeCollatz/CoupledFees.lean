import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import FormalDerivativeCollatz.CoupledTail

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def fee (d : ℕ) : ℕ := multiplicity 2 d + 3

theorem joint_fee (d : ℕ) (e : ℤ) : joint d e ≤ fee d := by
  by_cases hd : d = 0
  · subst d; exact (joint_le 0 e).trans (by simp)
  have dvd : 2^joint d e ∣ (3:ℕ)^d - 1 := by
    rw [← Int.natCast_dvd_natCast,Int.ofNat_sub (Nat.one_le_pow d 3 (by decide))]
    exact_mod_cast (joint_spec d e).2
  have hlt : 1 < (3:ℕ)^(d*2) := one_lt_pow₀ (by decide) (by omega)
  have h₁ : joint d e ≤ multiplicity 2 ((3:ℕ)^(d*2)-1) :=
    (multiplicity_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).mp
      (dvd.trans (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_right d 2)))
  have h := Nat.multiplicity_pow_two_sub_one (by decide : 1 < 3)
    (by decide) (show d*2 ≠ 0 by omega) (by simp)
  have h₂ : multiplicity 2 (2:ℕ) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have h₄ : multiplicity 2 (4:ℕ) = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [Nat.multiplicity_mul hd (by decide),show 3+1 = 4 by decide,
    show 3-1 = 2 by decide,h₄,h₂] at h
  unfold fee
  omega

theorem fee_budget (H : ℕ) : ∑ i ∈ range H, fee (i+1) ≤ 4*H := by
  have h : ∑ i ∈ range H, fee (i+1) = multiplicity 2 H.factorial + 3*H := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [sum_range_succ,ih,Nat.factorial_succ,Nat.multiplicity_mul
        (Nat.succ_ne_zero H) (Nat.factorial_ne_zero _)]
      unfold fee
      simp only [Nat.succ_eq_add_one]
      omega
  rw [h]
  have hh := multiplicity_factorial_le 2 H
  omega

def charge (i : ℕ) : ℕ := 2*(1 + fee i + fee (i+2))

theorem charge_budget (H : ℕ) : ∑ i ∈ range H, charge i ≤ 18*(H+1) := by
  have h₁ : ∑ i ∈ range H, fee i ≤ 4*H+3 := by
    have h := fee_budget H
    have hf : fee 0 = 3 := by simp [fee]
    have he := sum_range_succ' fee H
    rw [sum_range_succ] at he
    omega
  have h₂ := fee_budget (H+1)
  rw [sum_range_succ'] at h₂
  simp only [add_assoc,one_add_one_eq_two] at h₂
  simp only [charge,← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  omega

end

end FormalDerivativeCollatz.Coupling
