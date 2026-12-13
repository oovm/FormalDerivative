import FormalDerivativeSzpiro.MarkedPowerContact

/-! The overlap of two sets of new places is exactly the new set for the gcd.
There may be additional places at the lcm, so the union gives only a lower bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem powerNewFee_nonneg (P : Place K) (x : K) (n : ℕ) :
    0 ≤ powerNewFee P x n := by
  unfold powerNewFee firstLayer
  split_ifs <;> first | exact le_rfl | exact weight_nonneg P

private theorem newFee_at_unit (P : Place K) {x : K}
    (hu : P.valuation K x = 1) (ht : P.valuation K (1-x) = 1)
    {n : ℕ} (hn : 0 < n) (h1 : x^n ≠ 1) :
    powerNewFee P x n = if P.valuation K (1-x^n) = 1 then 0 else weight P := by
  have h := markedFee_power P hn h1
  simp only [markedFee, map_pow, hu, one_pow, ht, true_and, ite_true, zero_add] at h
  exact h.symm

theorem powerNewFee_gcd (P : Place K) {x : K} (hh : 0 < logHeight₁ x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    powerNewFee P x (m.gcd n) = min (powerNewFee P x m) (powerNewFee P x n) := by
  by_cases h : P.valuation K x = 1 ∧ P.valuation K (1-x) = 1
  · obtain ⟨hu,ht⟩ := h
    have hg := Nat.gcd_pos_of_pos_left n hm
    have f (k : ℕ) (hk : 0 < k) := newFee_at_unit P hu ht hk (positive_height_power_ne_one hh hk)
    have he (i : ℕ) : P.valuation K (1-x^i) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (P.valuation K).map_add_le (map_one _).le (by rw [Valuation.map_neg,map_pow,hu,one_pow])
    rw [f _ hg, f _ hm, f _ hn, contact_gcd P hu]
    rcases (he m).eq_or_lt with em|em <;> rcases (he n).eq_or_lt with en|en
    · simp [em,en]
    · simp [em,en.ne,max_eq_left en.le,min_eq_left (weight_nonneg P)]
    · simp [en,em.ne,max_eq_right em.le,min_eq_right (weight_nonneg P)]
    · simp [em.ne,en.ne,(max_lt em en).ne]
  · simp [powerNewFee,h]

theorem powerNewFee_dvd (P : Place K) {x : K} (hh : 0 < logHeight₁ x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) :
    powerNewFee P x m ≤ powerNewFee P x n := by
  have h := powerNewFee_gcd P hh hm hn
  rw [Nat.gcd_eq_left hd] at h
  exact h.trans_le (min_le_right _ _)

theorem powerNewFee_coprime (P : Place K) {x : K} (hh : 0 < logHeight₁ x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    min (powerNewFee P x m) (powerNewFee P x n) = 0 := by
  rw [← powerNewFee_gcd P hh hm hn,hc.gcd_eq_one]
  simp [powerNewFee,firstLayer,powerSum]

theorem powerNewSupport_union (x : K) (hh : 0 < logHeight₁ x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    powerNewSupport x m + powerNewSupport x n ≤
      powerNewSupport x (m.gcd n) + powerNewSupport x (m.lcm n) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  have hl := Nat.lcm_pos hm hn
  have hf (k : ℕ) (hk : 0 < k) := powerNewFee_terms (positive_height_power_ne_one hh hk)
  unfold powerNewSupport
  rw [← finsum_add_distrib (hf _ hm) (hf _ hn), ← finsum_add_distrib (hf _ hg) (hf _ hl)]
  apply finsum_le_finsum ((hf _ hm).add (hf _ hn)) ((hf _ hg).add (hf _ hl))
  intro P
  change powerNewFee P x m + powerNewFee P x n ≤
    powerNewFee P x (m.gcd n) + powerNewFee P x (m.lcm n)
  rw [powerNewFee_gcd P hh hm hn,← min_add_max (powerNewFee P x m) (powerNewFee P x n)]
  exact add_le_add le_rfl (max_le
    (powerNewFee_dvd P hh hm hl (Nat.dvd_lcm_left m n))
    (powerNewFee_dvd P hh hn hl (Nat.dvd_lcm_right m n)))

end FormalDerivative.Szpiro.FieldProfile.Line
