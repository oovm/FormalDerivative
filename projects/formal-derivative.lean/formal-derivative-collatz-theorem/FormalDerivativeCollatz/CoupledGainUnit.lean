import FormalDerivativeCollatz.CoupledGainChain

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i r d L : ℕ}

/-- One is the unique odd state whose restored logarithmic multiplier
    reaches two. All other steps are strictly below that value. -/
theorem gain_step_cap {y : ℕ} (hy : 0 < y) :
    binaryAngle + lagError y ≤ 2 ∧
    (binaryAngle + lagError y = 2 ↔ y = 1) := by
  have he : binaryAngle + lagError y = binaryPhase (3*y+1) - binaryPhase y := by
    unfold lagError
    ring
  have hf : binaryPhase (2^2*y) = 2 + binaryPhase y := by
    rw [lag_binary_scaled hy]
    norm_num
  rw [he]
  by_cases h : y = 1
  · subst y
    rw [show 3*1+1 = (2:ℕ)^2*1 by decide,hf]
    constructor
    · linarith
    exact iff_of_true (by linarith) rfl
  have hh := (lag_binary_lt (by positivity : 0 < 3*y+1) (by positivity : 0 < 2^2*y)).mpr
    (by norm_num; omega)
  exact ⟨by linarith,iff_of_false (by linarith) h⟩

theorem gain_level_sum (x : ℕ → ℕ) (i d : ℕ) :
    lagLevel x i d = ∑ t ∈ range d, (binaryAngle + lagError (x (i+t))) := by
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,lagLevel]

theorem gain_unit_wins (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hx : 1 < x i) (hr : x r = 1) (hd : 0 < d) :
    gainDigit x i d < gainDigit x r d := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hu : lagLevel x r d = ((2*d : ℕ):ℝ) := by
    rw [gain_level_sum]
    calc
      _ = ∑ _t ∈ range d, (2:ℝ) := by
        exact sum_congr rfl fun t _ => (gain_step_cap (hp _)).2.mpr (odd_hit_persists h ho hr t)
      _ = _ := by simp; ring
  have hi : lagLevel x i d < ((2*d : ℕ):ℝ) := by
    rw [gain_level_sum]
    calc
      _ < ∑ _t ∈ range d, (2:ℝ) := by
        apply sum_lt_sum (fun t _ => (gain_step_cap (hp _)).1)
        refine ⟨0,mem_range.mpr hd,?_⟩
        rw [add_zero]
        exact (gain_step_cap (hp i)).1.lt_of_ne (fun he =>
          (ne_of_gt hx) ((gain_step_cap (hp i)).2.mp he))
      _ = _ := by simp; ring
  have hi' : ⌊lagLevel x i d⌋ < ((2*d:ℕ):ℤ) := Int.floor_lt.mpr (by simpa using hi)
  exact hi'.trans_le (Int.le_floor.mpr (by simpa using hu.ge : (((2*d:ℕ):ℤ):ℝ) ≤ lagLevel x r d))

end FormalDerivativeCollatz.Coupling
