import FormalDerivativeRiemann.DedekindInverseBilinear

/-!
# 短和小于平方根尺度；右侧零点强迫带符号双重和越界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem inversePartial_short (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖2 * inversePartial K n.sqrt‖ ≤ ε * Real.sqrt n := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*b)] with n hn using Nat.le_sqrt.mpr hn
  have h := ((inversePartial_mean K).comp hs).norm
  rw [norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hε)),hs.eventually (eventually_ge_atTop 1)]
    with n hn hn'
  change ‖inversePartial K n.sqrt / (n.sqrt:ℂ)‖ < ε/2 at hn
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (by exact_mod_cast (show 0 < n.sqrt from hn'))] at hn
  rw [norm_mul,Complex.norm_ofNat]
  exact le_trans (by linarith : (2:ℝ) * ‖inversePartial K n.sqrt‖ ≤ ε * (n.sqrt:ℝ))
    (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt hε.le)

theorem inverseBilinear_exceeds {a : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1)
    {ρ : ℂ} (hr : a < ρ.re) (hn : ρ ≠ 1) (hz : continuedZeta K ρ = 0)
    (C : ℝ) (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ C * (n:ℝ)^a < ‖inverseBilinear K n‖ := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (inversePartial_short K 1 one_pos)
  obtain ⟨n,hn',hb⟩ := inversePartial_exceeds K (by linarith : 0 ≤ a) ha' hr hn hz
    (C+1) (max N (max m 1))
  obtain ⟨hN,hm',h₁⟩ := (max_le_iff.mp hn').imp_right max_le_iff.mp
  refine ⟨n,hN,?_⟩
  have ht := hm n hm'
  rw [one_mul,Real.sqrt_eq_rpow] at ht
  have hs := ht.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁ : 1 ≤ (n:ℝ)) ha)
  rw [inversePartial_sqrt] at hb
  linarith [norm_sub_le (2 * inversePartial K n.sqrt) (inverseBilinear K n)]

theorem inverseBilinear_three_quarters {ρ : ℂ} (hr : ρ.re = 3/4)
    (hz : continuedZeta K ρ = 0) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, C * (n:ℝ)^(5/8:ℝ) < ‖inverseBilinear K n‖ := by
  have hn : ρ ≠ 1 := by rintro rfl; norm_num at hr
  exact frequently_atTop.mpr (inverseBilinear_exceeds K (by norm_num) (by norm_num)
    (by linarith) hn hz C)

end FormalDerivativeRiemann.Dedekind
