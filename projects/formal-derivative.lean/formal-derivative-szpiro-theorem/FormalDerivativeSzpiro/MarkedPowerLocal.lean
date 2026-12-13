import FormalDerivativeSzpiro.MarkedTraceFourthCriterion

/-! Count precisely the places introduced by a power map, including at primes of its degree. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def powerSum (x : K) (n : ℕ) : K := ∑ i ∈ range n, x^i

theorem powerSum_factor (x : K) (n : ℕ) :
    1 - x^n = (1-x) * powerSum x n := by
  unfold powerSum
  linear_combination mul_geom_sum x n

theorem powerSum_ne_zero {x : K} {n : ℕ} (hn : x^n ≠ 1) : powerSum x n ≠ 0 := by
  intro he
  exact hn (sub_eq_zero.mp (by rw [powerSum_factor,he,mul_zero] : 1 - x^n = 0)).symm

theorem powerSum_integral (P : Place K) {x : K} (hu : P.valuation K x = 1) (n : ℕ) :
    P.valuation K (powerSum x n) ≤ 1 := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    rw [powerSum, sum_range_succ]
    exact (P.valuation K).map_add_le ih (by rw [map_pow, hu, one_pow])

noncomputable def powerNewFee (P : Place K) (x : K) (n : ℕ) : ℝ :=
  if P.valuation K x = 1 ∧ P.valuation K (1-x) = 1 then
    firstLayer P (powerSum x n)⁻¹ else 0

theorem markedFee_power (P : Place K) {x : K} {n : ℕ} (hn : 0 < n) (h1 : x^n ≠ 1) :
    markedFee P (x^n) = markedFee P x + powerNewFee P x n := by
  let v := P.valuation K
  by_cases hu : v x = 1
  · have hx : v (x^n) = 1 := by rw [map_pow,hu,one_pow]
    have hg : v (powerSum x n) ≤ 1 := powerSum_integral P hu n
    have hv : v (1-x^n) = v (1-x) * v (powerSum x n) := by rw [powerSum_factor,map_mul]
    by_cases ht : v (1-x) = 1
    · have hp := zero_lt_iff.mpr (v.ne_zero_iff.mpr (powerSum_ne_zero h1))
      rw [ht,one_mul] at hv
      change (if v (x^n) = 1 ∧ v (1-x^n) = 1 then 0 else weight P) = _
      rw [markedFee, powerNewFee, ite_eq_left (show v x = 1 ∧ v (1-x) = 1 from ⟨hu,ht⟩),
        ite_eq_left (show v x = 1 ∧ v (1-x) = 1 from ⟨hu,ht⟩),zero_add,firstLayer]
      change _ = if 1 < v (powerSum x n)⁻¹ then weight P else 0
      simp only [hx,hv,true_and,map_inv₀,one_lt_inv₀ hp]
      rcases hg.eq_or_lt with he|he
      · simp [he]
      · simp [he,he.ne]
    · have hlt : v (1-x) < 1 := lt_of_le_of_ne (by
        rw [sub_eq_add_neg]
        exact v.map_add_le (map_one _).le (by rw [Valuation.map_neg,hu])) ht
      have hb : v (1-x^n) < 1 := hv.trans_lt
        ((mul_le_of_le_one_right zero_le hg).trans_lt hlt)
      simp only [markedFee,powerNewFee,show P.valuation K (1-x) ≠ 1 from ht,
        show P.valuation K (1-x^n) ≠ 1 from hb.ne,and_false,ite_false,add_zero]
  · have hpow : v (x^n) ≠ 1 := by
      rw [map_pow]
      rcases lt_or_gt_of_ne hu with h|h
      · exact (pow_lt_one₀ zero_le h hn.ne').ne
      · exact (one_lt_pow₀ h hn.ne').ne'
    simp only [markedFee,powerNewFee,show P.valuation K x ≠ 1 from hu,
      show P.valuation K (x^n) ≠ 1 from hpow,false_and,ite_false,add_zero]

end FormalDerivative.Szpiro.FieldProfile.Line
