import FormalDerivativeSzpiro.MarkedPowerOverlap

/-! A zero of the geometric sum is old precisely over a divisor of the
degree at a place where x already reduces to one. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

private theorem one_sub_value (P : Place K) {y : K} (h : P.valuation K y ≠ 1) :
    P.valuation K (1-y) = max 1 (P.valuation K y) := by
  let v := P.valuation K
  rw [sub_eq_add_neg]
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [v.map_add_eq_of_lt_left (by rw [Valuation.map_neg,map_one]; exact hl),
      map_one,max_eq_left hl.le]
  · rw [add_comm,v.map_add_eq_of_lt_left (by rw [Valuation.map_neg,map_one]; exact hl),
      Valuation.map_neg,max_eq_right hl.le]

theorem powerSum_zero_unit (P : Place K) {x : K} {n : ℕ} (hn : 0 < n)
    (hz : P.valuation K (powerSum x n) < 1) : P.valuation K x = 1 := by
  let v := P.valuation K
  by_contra hu
  have hh : v (x^n) ≠ 1 ∧ max 1 (v x) ≤ max 1 (v (x^n)) := by
    rw [map_pow]
    rcases lt_or_gt_of_ne hu with hl|hl
    · exact ⟨(pow_lt_one₀ zero_le hl hn.ne').ne,by rw [max_eq_left hl.le]; exact le_max_left _ _⟩
    · exact ⟨(one_lt_pow₀ hl hn.ne').ne',max_le_max le_rfl (le_self_pow₀ hl.le hn.ne')⟩
  have hle : v (1-x) ≤ v (1-x^n) := by
    rw [one_sub_value P hu,one_sub_value P hh.1]
    exact hh.2
  have hp : 0 < v (1-x) := by
    rw [one_sub_value P hu]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [powerSum_factor x n,map_mul] at hle
  exact ((mul_lt_mul_of_pos_left hz hp).trans_eq (mul_one _)).not_ge hle

theorem powerSum_reduces_to_degree (P : Place K) {x : K}
    (hu : P.valuation K x = 1) (ht : P.valuation K (1-x) < 1) (n : ℕ) :
    P.valuation K (powerSum x n - (n:K)) < 1 := by
  let v := P.valuation K
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    have he : v (x^n - 1) < 1 := by
      rw [show x^n - 1 = -(1-x^n) by ring,Valuation.map_neg]
      have h := contact_dvd_le P hu (one_dvd n)
      rw [pow_one] at h
      exact h.trans_lt ht
    rw [powerSum,sum_range_succ,Nat.cast_succ,add_sub_add_comm]
    exact (v.map_add_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ih he)

noncomputable def powerOldFee (P : Place K) (x : K) (n : ℕ) : ℝ :=
  if P.valuation K (1-x) < 1 then firstLayer P (n:K)⁻¹ else 0

theorem powerSum_first_split (P : Place K) {x : K} {n : ℕ} (hn : 0 < n) (h1 : x^n ≠ 1) :
    firstLayer P (powerSum x n)⁻¹ = powerNewFee P x n + powerOldFee P x n := by
  let v := P.valuation K
  have hg := zero_lt_iff.mpr (v.ne_zero_iff.mpr (powerSum_ne_zero h1))
  have hp := zero_lt_iff.mpr (v.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hn.ne' : (n:K) ≠ 0))
  by_cases ht : v (1-x) < 1
  · have hu : v x = 1 := by
      by_contra he
      rw [one_sub_value P he] at ht
      exact ht.not_ge (le_max_left _ _)
    have hd := powerSum_reduces_to_degree P hu ht n
    have iff₀ : v (powerSum x n) < 1 ↔ v (n:K) < 1 := by
      constructor
      · intro h
        rw [show (n:K) = powerSum x n + -(powerSum x n - (n:K)) by ring]
        have ha : v (-(powerSum x n - (n:K))) < 1 := by rw [Valuation.map_neg]; exact hd
        exact (v.map_add_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h ha)
      · intro h
        rw [show powerSum x n = powerSum x n - (n:K) + (n:K) by ring]
        exact (v.map_add_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hd h)
    dsimp only [v] at hg hp iff₀
    simp only [powerOldFee,powerNewFee,firstLayer,show P.valuation K (1-x) < 1 from ht,
      show P.valuation K (1-x) ≠ 1 from ht.ne,and_false,ite_false,ite_true,zero_add,map_inv₀,
      one_lt_inv₀ hg,one_lt_inv₀ hp,iff₀]
  · have ht' : ¬ P.valuation K (1-x) < 1 := ht
    rw [powerOldFee,ite_eq_right ht',add_zero,powerNewFee]
    split
    · rfl
    · rename_i hbad
      have h : ¬ v (powerSum x n) < 1 := by
        intro he
        have hu := powerSum_zero_unit P hn he
        apply hbad
        refine ⟨hu, le_antisymm ?_ (le_of_not_gt ht)⟩
        rw [sub_eq_add_neg]
        exact v.map_add_le (map_one _).le (by rw [Valuation.map_neg,hu])
      apply ite_eq_right
      rw [map_inv₀,one_lt_inv₀ hg]
      exact h

end FormalDerivative.Szpiro.FieldProfile.Line
