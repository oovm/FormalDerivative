import FormalDerivativeCollatz.CoupledGainDigit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j L d : ℕ}

/-- A strict gain over any reference row forces an actual low integer
    within the winning window, including its first but not its last input. -/
theorem gain_low_visit (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (hw : gainDigit x i d < gainDigit x j d) :
    ∃ t < d, x (j+t) ≤ d*(3^d+1) := by
  have hd : 0 < d := by
    by_contra! hn
    have he : d = 0 := by omega
    simp [he,gainDigit,lagLevel] at hw
  let z := gainDigit x j d
  have hz : lagLevel x i d < (z:ℝ) := Int.floor_lt.mp hw
  have hz' : (z:ℝ) ≤ lagLevel x j d := Int.floor_le _
  have ha : (d:ℝ)*binaryAngle < z := by
    rw [lag_tail_level] at hz
    linarith only [hz,lag_tail_decreases hp (show i < i+d by omega)]
  have hg := prefix_integer_gap hd z
  rw [abs_of_pos (sub_pos.mpr ha)] at hg
  have hu : (1:ℝ) / (3^d+1) ≤ ∑ t ∈ range d, lagError (x (j+t)) := by
    unfold lagLevel at hz'
    linarith only [hg,hz']
  by_contra! hn
  have hs : (∑ t ∈ range d, lagError (x (j+t))) <
      ∑ _t ∈ range d, 1 / ((d:ℝ)*(3^d+1)) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne')
    intro t ht
    rw [lag_error_step (hp _) (h (j+t))]
    apply lt_of_le_of_lt (odd_phase_step (hp _) (hp _) (h (j+t))).2
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hn t (mem_range.mp ht))
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (d:ℝ) * (1 / (d*(3^d+1))) = 1/(3^d+1) := by
    field_simp
  rw [he] at hs
  exact hs.not_ge hu

/-- Move the low value to a single common offset for all winning rows. -/
theorem gain_common_endpoint (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) {c : ℕ} (hc : c ≤ d)
    (hw : gainDigit x i c < gainDigit x j c) :
    x (j+d) ≤ 2^d*(d*(3^d+1)) := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  obtain ⟨t,ht,hl⟩ := gain_low_visit h hp hw
  exact (prefix_shift_height h ho (show j+t ≤ j+d by omega)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (hl.trans (Nat.mul_le_mul hc (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide : 0 < 3) hc) 1))))

/-- The first win fixes the offset. A subsequent row cannot win by
    postponing its first change to an even later coordinate. -/
theorem gain_inherit {k : ℕ} (hl : L ≤ d) (hw : gainDigit x i d < gainDigit x j d)
    (he : ∀ c, L ≤ c → c < d → gainDigit x i c ≤ gainDigit x j c)
    (hk : GainWin x L j k) :
    ∃ c ≤ d, gainDigit x i c < gainDigit x k c := by
  obtain ⟨u,hu,ha,hb⟩ := hk
  rcases lt_trichotomy u d with h|h|h
  · exact ⟨u,h.le,(he u hu h).trans_lt ha⟩
  · subst u
    exact ⟨d,le_rfl,hw.trans ha⟩
  exact ⟨d,le_rfl,hw.trans_le (hb d hl h)⟩

end FormalDerivativeCollatz.Coupling
