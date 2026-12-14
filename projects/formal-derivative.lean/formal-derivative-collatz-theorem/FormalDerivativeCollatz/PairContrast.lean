import FormalDerivativeCollatz.SparseShift
import FormalDerivativeCollatz.PowerContrast

/-! 每对指数取 12 或 21。偶数时刻的形式偏导完全看不见顺序。
若翻转顺序的次数太少，二步平移检验仍能排除共同的正整数起点。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter

variable {a : ℕ → ℕ}

/-- 每一整对的加一项不同，输入乘子却都是 9/8。 -/
theorem pair_prefix_slope (hp : ∀ i, a (2*i) + a (2*i+1) = 3) (r : ℕ) :
    prefixSlope a (2*r) = (9/8 : ℝ)^r := by
  induction r with
  | zero => simp [prefixSlope]
  | succ r ih =>
    rw [show 2*r.succ = 2*r+1+1 by omega, prefixSlope_succ, prefixSlope_succ,
      ih, pow_succ (9/8 : ℝ)]
    have ht : (2 : ℝ)^a (2*r) * 2^a (2*r+1) = 8 := by
      rw [← pow_add,hp]; norm_num
    field_simp
    linear_combination -9 * ht

theorem pair_inverse_summable (ha : ∀ i, 0 < a i)
    (hp : ∀ i, a (2*i) + a (2*i+1) = 3) :
    Summable (fun i => (prefixSlope a i)⁻¹) := by
  have hgeom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num)
  have he : Summable (fun i => (prefixSlope a (2*i))⁻¹) := by
    simp_rw [pair_prefix_slope hp, ← inv_pow, inv_div]
    exact hgeom
  refine Summable.even_add_odd he ?_
  refine Summable.of_nonneg_of_le (fun i => (inv_pos.mpr (prefixSlope_pos _ _)).le)
    (fun i => ?_) (he.mul_left 2)
  have he' : (2:ℝ)^a (2*i) ≤ 4 := by
    have h' := hp i
    have hh := ha (2*i+1)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show a (2*i) ≤ 2 by omega)).trans (by norm_num)
  rw [prefixSlope_succ]
  have := prefixSlope_pos a (2*i)
  field_simp
  linarith

/-- d=2 的每次换序恰好造成两处错位。 -/
theorem pair_shift_defects (hp : ∀ i, a (2*i) + a (2*i+1) = 3) (r : ℕ) :
    shiftDefects a 2 (2*r) = 2 * shiftDefects (fun j => a (2*j)) 1 r := by
  unfold shiftDefects
  dsimp only
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*r.succ = 2*r+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => if a (2*j) = a (2*(1+j)) then 0 else 1)]
    have h0 := hp r
    have h1 := hp (1+r)
    rw [show 2+2*r=2*(1+r) by omega,show 2+(2*r+1)=2*(1+r)+1 by omega]
    split_ifs <;> omega

theorem sparse_pair_contrast (ha : ∀ i, 0 < a i)
    (hp : ∀ i, a (2*i) + a (2*i+1) = 3)
    {c : ℕ} (ht : ∃ᶠ k : ℕ in atTop, shiftDefects (fun j => a (2*j)) 1 (4^k) ≤ k+c) :
    Summable (fun i => (prefixSlope a i)⁻¹) ∧
    (∀ r, ∃ n : ℕ, Odd n ∧ Realizes (branchBlock a 0 r) n) ∧
    (∀ n : ℕ, ∃ r, ¬ Realizes (branchBlock a 0 r) n) := by
  have hs := pair_inverse_summable ha hp
  have hlt : runRatio < 2 := by
    unfold runRatio
    rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hb : runRatio^2 < ((4:ℕ) : ℝ) := by
    norm_num
    nlinarith [runRatio_gt_one]
  have hu : ∃ᶠ k : ℕ in atTop, shiftDefects a 2 (4^k) ≤ 2*k+2*c := by
    apply ht.mono
    intro k hk
    have hm : shiftDefects a 2 (4^k) ≤ shiftDefects a 2 (2*4^k) := by
      exact sum_le_sum_of_subset (range_mono (by omega : 4^k ≤ 2*4^k))
    rw [pair_shift_defects hp] at hm
    omega
  refine ⟨hs,positive_prefix_realized ha,fun n => ?_⟩
  exact not_forall.mp fun h => sparse_shift_no_common_start ha hs (by decide : 0 < 2)
    hb hu n ((commonStart_iff_every_prefix ha n).mpr h)

end FormalDerivativeCollatz
