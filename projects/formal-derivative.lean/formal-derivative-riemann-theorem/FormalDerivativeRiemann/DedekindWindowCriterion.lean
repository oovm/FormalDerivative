import FormalDerivativeRiemann.DedekindWindowDeficit

/-!
# 每个阶数仅检验有限区间的一条不等式，阈值固定为 1
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem windowDeficit_zero_obstruction {a : ℝ} (ha : 0 ≤ a) {ρ : ℂ} (hρ : a < ρ.re)
    (hne : ρ ≠ 1) (hz : continuedZeta K ρ = 0) :
    ∀ᶠ c : ℕ in atTop, ∀ B : ℝ, ∃ᶠ n in atTop, B < windowDeficit K c (c-a) n := by
  filter_upwards [momentDeficit_zero_obstruction K ha hρ hne hz,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 4 a))] with c h hc
  obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc
  intro B
  exact (h B).mono fun n hn =>
    hn.trans_le (sub_nonneg.mp (windowDeficit_gap K hc₁ (sub_pos.mpr hc₂) n).1)

theorem right_half_iff_window_lower :
    (∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
    ∀ a : ℝ, 1/2 < a → ∃ᶠ c : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1:ℝ)^(n+1) - n.factorial/(c-a)^(n+1) ≤
        windowMoment K c n := by
  constructor
  · intro h a ha
    apply Eventually.frequently
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (max 4 a))] with c hc
    obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc
    filter_upwards [windowDeficit_small_of_zero_free K h ha hc₁ hc₂ zero_lt_one] with n hn
    have hp := sub_pos.mpr hc₂
    rw [windowDeficit, div_lt_iff₀ (by positivity), one_mul] at hn
    linarith
  · intro h ρ hr hn hz
    obtain ⟨a,ha,hρ⟩ := exists_between hr
    have ho := windowDeficit_zero_obstruction K (by linarith : 0 ≤ a) hρ hn hz
    obtain ⟨c,hc,hb,hca⟩ := ((h a ha).and_eventually
      (ho.and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a)))).exists
    obtain ⟨n,hl,hu⟩ := ((hb 1).and_eventually hc).exists
    have hp := sub_pos.mpr hca
    rw [windowDeficit, lt_div_iff₀ (by positivity), one_mul] at hl
    linarith

end FormalDerivativeRiemann.Dedekind
