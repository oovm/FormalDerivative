import FormalDerivativeCollatz.DyadicDivergence

/-! 实处级数收敛本身只控制倒数总和。若还有同一个正整数起点，
任意有限时刻集内偏导小于指定高度的次数须满足更强的幂次界。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem small_slope_count {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (hi : Injective x)
    (s : Finset ℕ) (p : ℕ)
    (hs : ∀ i ∈ s, x 0 * Real.exp 992 * prefixSlope a i < (32 : ℝ)^p) :
    s.card ≤ 3 * 31 ^ p := by
  have ht : s.image x ⊆ range (32 ^ p) := by
    intro n hn
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hn
    have hb := (div_le_iff₀ (prefixSlope_pos a i)).mp (normalized_uniform h ho hi i)
    exact mem_range.mpr (by exact_mod_cast (hb.trans_lt (hs i hm)))
  have hc := shortcut_visit_bound _ p ht (odd_visits_separated h ho hi s _)
  rwa [card_image_of_injective _ hi] at hc

theorem commonStart_large_slopes {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 0 < a i) (hd : CommonStart a n)
    (hs : Summable (fun r => (prefixSlope a r)⁻¹))
    (p : ℕ) (s : Finset ℕ) (hsize : 3 * 31 ^ p < s.card) :
    ∃ i ∈ s, (32 : ℝ) ^ p ≤ n * Real.exp 992 * prefixSlope a i := by
  obtain ⟨x,rfl,h,ho⟩ := (commonStart_iff_orbit ha n).mp hd
  have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
  by_contra! hb
  exact hsize.not_ge (small_slope_count h ho hi s p hb)

end FormalDerivativeCollatz
