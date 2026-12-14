import FormalDerivativeCollatz.ShiftDefects
import FormalDerivativeCollatz.EscapeCriterion

/-! 对固定间隔 d，若 B > (log₂ 3)^m，任何真实逃逸轨道在长度 B^k
的前缀上最终都必须有超过 mk+c 次平移错位。只要在任意晚的尺度违反
这一条件，就不存在实现全部前缀的共同正整数起点。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter

theorem shift_defects_eventually {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 0 < a i) (hc : CommonStart a n)
    (hs : Summable (fun r => (prefixSlope a r)⁻¹))
    {d B m : ℕ} (hd : 0 < d) (hb : runRatio ^ m < (B : ℝ)) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, m*k+c < shiftDefects a d (B^k) := by
  obtain ⟨x,hx,h,ho⟩ := (commonStart_iff_orbit ha n).mp hc
  have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
  have hp : 0 < runRatio := lt_trans zero_lt_one runRatio_gt_one
  have hg := sub_pos.mpr (Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  have hn : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by simp)
  have hv : 0 ≤ runPotential n d := by unfold runPotential; positivity
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by positivity : 0 < runRatio^m)).mpr hb)
  filter_upwards [ht.eventually (eventually_gt_atTop
    (runRatio^(c+1) * runPotential n d / (Real.log 3 - Real.log 2)))] with k hk
  by_contra! hsmall
  have he := shift_defect_bound h ho hi hd (B^k)
  rw [hx] at he
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ runRatio_gt_one.le (Nat.succ_le_succ hsmall)) hv)
  rw [Nat.succ_eq_add_one, Nat.add_assoc (m*k) c 1, pow_add runRatio, pow_mul] at hu
  rw [div_pow,div_lt_div_iff₀ hg (by positivity)] at hk
  have hl : (B : ℝ)^k * (Real.log 3 - Real.log 2) ≤ runPotential n (d+B^k+1) := by
    unfold runPotential
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hg.le) hn
    exact_mod_cast (show B^k ≤ d+B^k+1 by omega)
  linarith only [hl.trans hu,hk]

theorem sparse_shift_no_common_start {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i) (hs : Summable (fun r => (prefixSlope a r)⁻¹))
    {d B m c : ℕ} (hd : 0 < d) (hb : runRatio ^ m < (B : ℝ))
    (hsparse : ∃ᶠ k : ℕ in atTop, shiftDefects a d (B^k) ≤ m*k+c) (n : ℕ) :
    ¬ CommonStart a n := by
  intro hc
  obtain ⟨_,hle,hlt⟩ := (hsparse.and_eventually (shift_defects_eventually ha hc hs hd hb c)).exists
  exact hlt.not_ge hle

end FormalDerivativeCollatz
