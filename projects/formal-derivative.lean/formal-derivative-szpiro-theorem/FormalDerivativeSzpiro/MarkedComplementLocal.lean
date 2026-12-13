import FormalDerivativeSzpiro.MarkedPeriodPacket
import FormalDerivativeElementary.ComplementResultant

/-! Complementary inputs may occupy different residue classes.
Their common power contact is paid for by a fixed nonzero integer. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

open Polynomial FormalDerivativeElementary

theorem integral_polynomial_value (P : Place K) {x : K} (hx : P.valuation K x ≤ 1)
    (a : ℤ[X]) : P.valuation K (aeval x a) ≤ 1 := by
  let v := P.valuation K
  have hi (z : ℤ) : v (z:K) ≤ 1 := by
    cases z with
    | ofNat k => simpa using power_nat_integral P k
    | negSucc k =>
      rw [Int.cast_negSucc,Valuation.map_neg]
      simpa using power_nat_integral P (k+1)
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact v.map_add_le ha hb
  | monomial i z =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one₀ (hi z) zero_le (pow_le_one₀ zero_le hx)

theorem complement_resultant_local (P : Place K) {x : K} (hx : P.valuation K x ≤ 1)
    {p : ℕ} (hp : 0 < p) (m : ℕ) :
    P.valuation K (complementResultant p m : K) ≤
      max (P.valuation K (x^p-1)) (P.valuation K ((1-x)^m-1)) := by
  let v := P.valuation K
  obtain ⟨a,b,h⟩ := complementResultant_certificate hp m
  have he := congrArg (aeval x) h
  simp only [map_add,map_mul,map_sub,map_pow,map_one,aeval_X,aeval_C,algebraMap_int_eq] at he
  change (x^p-1) * aeval x a + ((1-x)^m-1) * aeval x b = (complementResultant p m : K) at he
  rw [← he]
  apply v.map_add_le
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (integral_polynomial_value P hx a)).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (integral_polynomial_value P hx b)).trans (le_max_right _ _)

theorem complement_depth_local (P : Place K) {x : K} (hx : P.valuation K x ≤ 1)
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (h1 : x^p ≠ 1) (h2 : (1-x)^m ≠ 1) :
    min (ord P (x^p-1)) (ord P ((1-x)^m-1)) ≤
      ord P ((complementResultant p m).natAbs : K) := by
  have hn : (complementResultant p m : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (complementResultant_ne_zero hp hm)
  have he := complement_resultant_local P hx hp.pos m
  rw [ord_spec P hn,ord_spec P (sub_ne_zero.mpr h1),ord_spec P (sub_ne_zero.mpr h2),
    le_max_iff,WithZero.exp_le_exp,WithZero.exp_le_exp] at he
  rw [← ord_abs]
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
