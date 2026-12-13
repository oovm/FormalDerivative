import FormalDerivativeSzpiro.MarkedTraceFresh

/-! Approximation at the precision of two preserves every squaring step, even at dyadic places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_two_le_one (P : Place K) : P.valuation K 2 ≤ 1 := by
  rw [ord_spec P (by norm_num : (2:K) ≠ 0), ← WithZero.exp_zero, WithZero.exp_le_exp]
  exact neg_nonpos.mpr (trace_two_nonneg P)

theorem trace_square_approx (P : Place K) {x y : K} (hx : P.valuation K x ≤ 1)
    (hy : P.valuation K y ≤ 1) (h : P.valuation K (x-y) < P.valuation K 2) (n : ℕ) :
    P.valuation K (x^(2^n : ℕ) - y^(2^n : ℕ)) < P.valuation K 2 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, sq_sub_sq, map_mul]
    apply lt_of_le_of_lt _ ih
    apply mul_le_of_le_one_left zero_le
    apply Valuation.map_add_le
    · rw [map_pow]; exact pow_le_one₀ zero_le hx
    · rw [map_pow]; exact pow_le_one₀ zero_le hy

theorem trace_integer_lift (P : Place K) {x : K} {n : ℕ}
    (h : P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2) :
    ∃ y : 𝓞 K, P.intValuation (y^(2^n : ℕ)+1) < P.valuation K 2 := by
  let v := P.valuation K
  have hx : v x ≤ 1 := by
    have hl : v (x^(2^n : ℕ)) ≤ 1 := by
      rw [show x^(2^n : ℕ) = x^(2^n : ℕ)+1 + -1 by ring]
      exact v.map_add_le (h.le.trans (trace_two_le_one P)) (by simp)
    rw [map_pow] at hl
    exact le_of_not_gt fun ht => hl.not_gt (one_lt_pow₀ ht (by positivity))
  have h2 : v 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  obtain ⟨y,hy⟩ := P.exists_valuation_sub_lt_of_integer hx (Units.mk0 _ h2)
  let a := algebraMap (𝓞 K) K y
  change v (a-x) < v 2 at hy
  have ha : v a ≤ 1 := by
    rw [show a = a-x+x by ring]
    exact v.map_add_le (hy.le.trans (trace_two_le_one P)) hx
  have hs := trace_square_approx P ha hx hy n
  refine ⟨y,?_⟩
  rw [← P.valuation_of_algebraMap (K := K)]
  change v (algebraMap (𝓞 K) K (y^(2^n : ℕ)+1)) < v 2
  rw [map_add, map_pow, map_one]
  change v (a^(2^n : ℕ)+1) < v 2
  rw [show a^(2^n : ℕ)+1 = (a^(2^n : ℕ)-x^(2^n : ℕ))+(x^(2^n : ℕ)+1) by ring]
  exact (v.map_add _ _).trans_lt (max_lt hs h)

end FormalDerivative.Szpiro.FieldProfile.Line
