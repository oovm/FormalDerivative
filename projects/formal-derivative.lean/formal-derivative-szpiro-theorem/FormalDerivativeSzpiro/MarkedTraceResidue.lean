import FormalDerivativeSzpiro.MarkedTraceApprox

/-! Reduction modulo one power beyond the order of two detects the exact multiplicative order, including in residue characteristic two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

open scoped QuotientGroup
variable {K : Type*} [Field K] [NumberField K]

noncomputable def traceModulus (P : Place K) : Ideal (𝓞 K) :=
  P.asIdeal ^ ((ord P 2).toNat + 1)

theorem trace_modulus_mem (P : Place K) (y : 𝓞 K) :
    y ∈ traceModulus P ↔ P.intValuation y < P.valuation K 2 := by
  rw [traceModulus, ← P.intValuation_le_pow_iff_mem,
    ord_spec P (by norm_num : (2:K) ≠ 0)]
  by_cases h : P.intValuation y = 0
  · rw [h]
    exact iff_of_true zero_le (zero_lt_iff.mpr WithZero.exp_ne_zero)
  rw [← WithZero.exp_log h, WithZero.exp_le_exp, WithZero.exp_lt_exp]
  have ht := trace_two_nonneg P
  omega

theorem trace_minus_one_ne (P : Place K) :
    (-1 : (𝓞 K) ⧸ traceModulus P) ≠ 1 := by
  intro he
  have ht : Ideal.Quotient.mk (traceModulus P) (2:𝓞 K) = 0 := by
    rw [map_ofNat, show (2 : (𝓞 K) ⧸ traceModulus P) = 1+1 by norm_num]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  have hh := (trace_modulus_mem P _).mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)
  rw [← P.valuation_of_algebraMap (K := K)] at hh
  change P.valuation K (algebraMap (𝓞 K) K 2) < P.valuation K 2 at hh
  rw [map_ofNat] at hh
  exact (lt_irrefl _) hh

theorem trace_residue_order (P : Place K) {x : K} {n : ℕ}
    (h : P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2) :
    ∃ a : (𝓞 K) ⧸ traceModulus P, orderOf a = 2^(n+1) := by
  obtain ⟨y,hy⟩ := trace_integer_lift P h
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr ((trace_modulus_mem P _).mpr hy)
  rw [map_add, map_pow, map_one, ← eq_neg_iff_add_eq_zero] at he
  refine ⟨Ideal.Quotient.mk _ y,orderOf_eq_prime_pow ?_ ?_⟩
  · rw [he]; exact trace_minus_one_ne P
  · rw [pow_succ, pow_mul, he]; norm_num

end FormalDerivative.Szpiro.FieldProfile.Line
