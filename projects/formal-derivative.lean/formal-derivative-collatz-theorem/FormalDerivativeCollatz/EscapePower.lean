import FormalDerivativeCollatz.SlopeFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! 若一条真实奇数轨道逃逸，则对任意 31^b < 32 的非负指数 b，
偏导不可能是 O((i+1)^b)。这里允许 b 严格大于一。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem escape_power_excess {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 0 < a i) (hn : 0 < n) (hd : CommonStart a n)
    (hs : Summable (fun r => (prefixSlope a r)⁻¹))
    {b : ℝ} (hb : 0 ≤ b) (hq : (31:ℝ) ^ b < 32) (C : ℝ) (hc : 0 < C) :
    ∃ i : ℕ, C * ((i : ℝ) + 1) ^ b < prefixSlope a i := by
  have hq' : 1 < (32:ℝ) / 31 ^ b := (one_lt_div (by positivity)).mpr hq
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (n * Real.exp 992 * (C * 4 ^ b)) hq'
  obtain ⟨i,hi,hD⟩ := commonStart_large_slopes ha hd hs p
    (range (3 * 31 ^ p + 1)) (by simp)
  have hi' : (i : ℝ) + 1 ≤ 4 * (31:ℝ) ^ p := by
    have := mem_range.mp hi
    have h : 0 < (31:ℕ)^p := by positivity
    exact_mod_cast (show i + 1 ≤ 4 * 31 ^ p by omega)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hp
  refine ⟨i,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) * Real.exp 992 by positivity)
  calc
    _ ≤ n * Real.exp 992 * (C * (4 * (31:ℝ) ^ p) ^ b) := by
      gcongr
    _ = n * Real.exp 992 * (C * 4 ^ b) * ((31:ℝ) ^ b) ^ p := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num),mul_comm (p : ℝ),Real.rpow_mul_natCast (by norm_num)]
      ring
    _ < _ := hp.trans_le hD

theorem no_slow_summable_start {a : ℕ → ℕ} (ha : ∀ i, 0 < a i)
    (hs : Summable (fun r => (prefixSlope a r)⁻¹))
    {b C : ℝ} (hb : 0 ≤ b) (hq : (31:ℝ) ^ b < 32) (hc : 0 < C)
    (hu : ∀ i : ℕ, prefixSlope a i ≤ C * ((i : ℝ) + 1) ^ b) :
    ∀ n : ℕ, 0 < n → ¬ CommonStart a n := by
  intro n hn hd
  obtain ⟨i,hi⟩ := escape_power_excess ha hn hd hs hb hq C hc
  exact hi.not_ge (hu i)

end FormalDerivativeCollatz
