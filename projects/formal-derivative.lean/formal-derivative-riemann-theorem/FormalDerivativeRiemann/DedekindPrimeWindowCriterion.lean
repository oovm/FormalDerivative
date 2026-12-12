import FormalDerivativeRiemann.DedekindPrimeWindow

/-!
# 右半平面无零点等价于有限区间内有理素数范数的单侧读数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeWindow_lower_of_zero_free
    (h : ∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0)
    {a c : ℝ} (ha : 1/2 < a) (hc : 4 < c) (hac : a < c) :
    ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-a)^(n+1) ≤
      primeWindowMoment K c n := by
  have h₁ := windowDeficit_small_of_zero_free K h ha hc hac (by norm_num : (0:ℝ) < 1/2)
  have h₂ := (primeWindowMoment_gap_tendsto K ha hac).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h₁,h₂] with n hn he
  have hp := sub_pos.mpr hac
  have hd : 0 < (n.factorial:ℝ)/(c-a)^(n+1) := by positivity
  rw [windowDeficit,div_lt_iff₀ hd] at hn
  have he' := (div_lt_iff₀ hd).mp he
  linarith

theorem right_half_iff_prime_window :
    (∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
    ∀ a : ℝ, 1/2 < a → ∃ᶠ c : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1:ℝ)^(n+1) - n.factorial/(c-a)^(n+1) ≤
        primeWindowMoment K c n := by
  constructor
  · intro h a ha
    apply Eventually.frequently
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (max 4 a))] with c hc
    obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc
    exact primeWindow_lower_of_zero_free K h ha hc₁ hc₂
  · intro h
    apply (right_half_iff_window_lower K).mpr
    intro a ha
    exact (h a ha).mono fun c hc => hc.mono fun n hn => hn.trans (primeWindowMoment_le K c n)

end FormalDerivativeRiemann.Dedekind
