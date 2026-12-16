import FormalDerivativeCollatz.CoupledThirdBand
import FormalDerivativeCollatz.CoupledLateError

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

noncomputable def segmentDefect (x t k : ℕ) : ℝ :=
  ((t:ℝ)-k) - oddSteps t x * binaryAngle

/-- Separating the restored unit from the binary truncation gives the
    same sign for the two errors, without any limit assumption. -/
theorem segment_defect_split {x : ℕ} (hx : 0 < x) (t k : ℕ) :
    segmentDefect x t k = pathError x t / log 2 +
      (binaryPhase x - binaryPhase (shortcut^[t] x) - k) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold segmentDefect pathError binaryAngle binaryPhase
  field_simp
  ring

/-- No requirement on endpoint parity or on the parity of the start. -/
theorem segment_prefix_window {x t k p : ℕ} (hx : 0 < x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t))
    (hl : ∀ j ≤ t, 32^p ≤ shortcut^[j] x)
    (he : x / 2^k = shortcut^[t] x) :
    0 ≤ segmentDefect x t k ∧
    segmentDefect x t k < joinError p / log 2 + 2/(32:ℝ)^p := by
  rw [segment_defect_split hx]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hf := pathError_tail (p := p) hx hi (fun j hj => hl j hj.le)
  have hw := lag_prefix_width (shortcut_pos_iterate hx t) he
  have hs := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)
    (show (0:ℝ) < 32^p by positivity)
    (show (32:ℝ)^p ≤ shortcut^[t] x by exact_mod_cast hl t le_rfl)
  exact ⟨add_nonneg (div_nonneg (pathError_between hx t).1 h2.le) hw.1,
    add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right hf h2.le) (hw.2.trans_le hs)⟩

/-- Uniform in both lengths and both truncations. -/
theorem segment_defect_gap {x y t u k l g : ℕ} {ε : ℝ}
    (hg : oddSteps u y = oddSteps t x + g)
    (hc : ∀ z : ℤ, ε ≤ |z - g*binaryAngle|)
    (ha : 0 ≤ segmentDefect x t k) (hb : 0 ≤ segmentDefect y u l)
    (hf : segmentDefect x t k < ε) (hh : segmentDefect y u l < ε) : False := by
  apply (not_lt_of_ge (hc ((u:ℤ)-l-((t:ℤ)-k))))
  unfold segmentDefect at ha hb hf hh
  rw [hg] at hb hh
  push_cast at hb hh ⊢
  rw [abs_lt]
  constructor <;> linarith

end FormalDerivativeCollatz.Coupling
