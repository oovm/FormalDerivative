import FormalDerivativeSzpiro.MarkedPowerLifting
import Mathlib.RingTheory.Ideal.Int

/-! A field-only exceptional set for power lifting, obtained by comparing
one place's contribution at its residue prime with the total norm. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def belowPrime (P : Place K) : ℕ := Ideal.absNorm (P.asIdeal.under ℤ)

theorem belowPrime_prime (P : Place K) : (belowPrime P).Prime := by
  letI : NeZero P.asIdeal := ⟨P.ne_bot⟩
  exact Nat.absNorm_under_prime P.asIdeal

theorem belowPrime_positive (P : Place K) : 0 < ord P (belowPrime P : K) :=
  (cast_mem P (belowPrime_prime P).ne_zero).mpr (Int.absNorm_under_mem P.asIdeal)

theorem belowPrime_degree (P : Place K) :
    ord P (belowPrime P : K) ≤ (Module.finrank ℚ K : ℤ) := by
  let p := belowPrime P
  have hp := belowPrime_prime P
  have hpos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hn : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero (fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  have hl : Real.log p ≤ weight P :=
    Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast Nat.le_of_dvd hn (Int.absNorm_under_dvd_absNorm P.asIdeal))
  let S := insert P (cast_finite (K := K) hp.ne_zero).toFinset
  have hs : Function.support (castTerm (K := K) p) ⊆ ↑S := by
    intro Q hQ
    exact mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr hQ)
  have h := cast_sum K hp.ne_zero
  rw [finsum_eq_sum_of_support_subset _ hs] at h
  have hle : castTerm p P ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
    rw [← h]
    exact single_le_sum (f := castTerm p)
      (fun Q _ => mul_nonneg (by exact_mod_cast cast_nonneg Q hp.ne_zero) (weight_nonneg Q))
      (mem_insert_self P _)
  have hh := (mul_le_mul_of_nonneg_left hl
    (show (0:ℝ) ≤ (ord P (p:K) : ℝ) by exact_mod_cast cast_nonneg P hp.ne_zero)).trans hle
  exact_mod_cast le_of_mul_le_mul_right hh hpos

theorem large_prime_lifting (P : Place K) (hl : Module.finrank ℚ K + 1 < belowPrime P)
    {x : K} (hh : 0 < logHeight₁ x) (ht : 0 < ord P (x-1)) {n : ℕ} (hn : 0 < n) :
    ord P (x^n - 1) = ord P (x-1) + ord P (n:K) := by
  apply deep_power_contact (belowPrime_prime P) (belowPrime_positive P) hh ht _ hn
  have he := belowPrime_degree P
  have hbig : ord P (belowPrime P : K) < (belowPrime P : ℤ) - 1 := by omega
  exact hbig.trans_le (le_mul_of_one_le_right (by omega) (by omega))

theorem small_belowPrime_finite (K : Type*) [Field K] [NumberField K] :
    {P : Place K | belowPrime P ≤ Module.finrank ℚ K + 1}.Finite := by
  let b := Module.finrank ℚ K + 1
  have h0 : (b.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  refine (finite_nonunit h0).subset ?_
  intro P hP
  have hd := Nat.dvd_factorial (belowPrime_prime P).pos (show belowPrime P ≤ b from hP)
  have hm : (b.factorial : 𝓞 K) ∈ P.asIdeal :=
    P.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hd) (Int.absNorm_under_mem P.asIdeal)
  have ho := (cast_mem P (Nat.factorial_ne_zero b)).mpr hm
  exact ((depth_pos_iff P h0).mp ho).ne

end FormalDerivative.Szpiro.FieldProfile.Line
