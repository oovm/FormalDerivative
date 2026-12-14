import FormalDerivativeCollatz.PairComplement

/-! 平移距离与互补长度可以同时增长。只在一列无界长度上应用整除界，
无需预先挑选有共同整数起点的前缀，也不要求换序稀少。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter

variable {a : ℕ → ℕ}

/-- 每次允许重新选择间隔 d，但初值必须相同。 -/
theorem complementary_windows_bounded {n : ℕ}
    (ha : ∀ i, 0 < a i) (hp : ∀ j, a (2*j) + a (2*j+1) = 3)
    (hn : CommonStart a n) {b : ℕ} (hb : 9 ^ b < 8 ^ (b+1)) :
    ∀ᶠ r : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ b*r →
      ∃ j < r, a (2*j) = a (2*(d+j)) := by
  obtain ⟨x,hx,h,_⟩ := (commonStart_iff_orbit ha n).mp hn
  have hb' : (9/8 : ℝ)^b < 8 := by
    rw [div_pow, div_lt_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast hb
  have ht := tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div (by positivity : (0:ℝ) < (9/8 : ℝ)^b)).mpr hb')
  filter_upwards [ht.eventually (eventually_gt_atTop (2 * ((n:ℝ)+7)))] with r hr
  intro d hd hbr
  by_contra! hc
  have hh := complementary_prefix_height h ha hp hd hc
  rw [hx] at hh
  have hh' : (8:ℝ)^d * 8^r ≤ 9^d * (2 * ((n:ℝ)+7)) := by exact_mod_cast hh
  have hu : (8:ℝ)^r ≤ (9/8 : ℝ)^d * (2 * ((n:ℝ)+7)) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hh'
  have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hbr
  rw [pow_mul] at hm
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hr
  exact hr.not_ge (hu.trans (mul_le_mul_of_nonneg_right hm (by positivity)))

/-- 即使换序频繁，足够长的互补前缀也会与同一正整数初值冲突。 -/
theorem complementary_pair_contrast
    (ha : ∀ i, 0 < a i) (hp : ∀ j, a (2*j) + a (2*j+1) = 3)
    (hc : ∃ᶠ r : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ d ≤ 17*r ∧
      ∀ j < r, a (2*j) ≠ a (2*(d+j))) :
    Summable (fun i => (prefixSlope a i)⁻¹) ∧
    (∀ r, ∃ n : ℕ, Odd n ∧ Realizes (branchBlock a 0 r) n) ∧
    (∀ n : ℕ, ∃ r, ¬ Realizes (branchBlock a 0 r) n) := by
  refine ⟨pair_inverse_summable ha hp,positive_prefix_realized ha,fun n => ?_⟩
  by_contra! hn
  have hu := complementary_windows_bounded ha hp
    ((commonStart_iff_every_prefix ha n).mpr hn) (b := 17) (by decide)
  obtain ⟨r,⟨d,hd,hb,hw⟩,he⟩ := (hc.and_eventually hu).exists
  obtain ⟨j,hj,hj'⟩ := he d hd hb
  exact hw j hj hj'

end FormalDerivativeCollatz
