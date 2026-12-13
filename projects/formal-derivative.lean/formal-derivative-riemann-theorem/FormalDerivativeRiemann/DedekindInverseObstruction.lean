import FormalDerivativeRiemann.DedekindInverseMellin

/-!
# 任意数域的 Mertens 型充分条件与离线零点障碍
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem inversePartial_zero_exclusion {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (h : inversePartial K =O[atTop] fun n => (n:ℝ)^a)
    {ρ : ℂ} (hr : a < ρ.re) (hn : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  intro hz
  have he := inversePartial_regular_product K ha ha' h hr
  rw [(regularZeta_near K hn).eq_of_nhds,hz,mul_zero,mul_zero] at he
  exact sub_ne_zero.mpr hn he.symm

theorem inversePartial_exceeds {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {ρ : ℂ} (hr : a < ρ.re) (hn : ρ ≠ 1) (hz : continuedZeta K ρ = 0)
    (C : ℝ) (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ C * (n:ℝ)^a < ‖inversePartial K n‖ := by
  by_contra! h
  refine inversePartial_zero_exclusion K ha ha' ?_ hr hn hz
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hN
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^a)]
  exact h n hN

theorem inversePartial_three_quarters {ρ : ℂ} (hr : ρ.re = 3/4)
    (hz : continuedZeta K ρ = 0) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n:ℝ)^(5/8:ℝ) < ‖inversePartial K n‖ := by
  have hn : ρ ≠ 1 := by rintro rfl; norm_num at hr
  exact inversePartial_exceeds K (by norm_num) (by norm_num) (by linarith) hn hz C N

theorem inversePartial_right_half_exclusion
    (h : ∀ a : ℝ, 1/2 < a → a < 1 → inversePartial K =O[atTop] fun n => (n:ℝ)^a)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hn : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  obtain ⟨a,ha,h₁⟩ := exists_between (lt_min hr (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨hρ,ha'⟩ := lt_min_iff.mp h₁
  exact inversePartial_zero_exclusion K (by linarith : 0 ≤ a) ha' (h a ha ha') hρ hn

end FormalDerivativeRiemann.Dedekind
