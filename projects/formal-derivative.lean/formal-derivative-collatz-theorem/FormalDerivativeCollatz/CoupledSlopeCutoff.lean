import FormalDerivativeCollatz.CoupledSlopeHeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- This bound works on finite injective prefixes. It needs neither
global optimality nor an infinite escape. -/
theorem competitive_height {x t v s p R : ℕ} {c : ℝ} (hx : 0 < x) (hv : 0 < v)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t))
    (hf : ∀ j < t, 32^p ≤ shortcut^[j] x)
    (hm : shortcut^[t] x = shortcut^[s] v) (hc : c ≤ gain v s - gain x t)
    (hr : s ≤ oddSteps s v + R) :
    shortcut^[t] x + 1 ≤ (⌈exp (log x + joinError p - c)⌉₊ + 1)^(2^(R+1)) := by
  have hb : (v : ℝ) ≤ exp (log x + joinError p - c) := by
    apply (log_le_iff_le_exp (by positivity : (0:ℝ) < v)).mp
    rw [← clockForm_eq_gain, meet_error_balance hm] at hc
    linarith [pathError_tail hx hi hf, (pathError_between hv s).1]
  have hl : v ≤ ⌈exp (log x + joinError p - c)⌉₊ := by exact_mod_cast hb.trans (Nat.le_ceil _)
  rw [hm]
  exact (sparse_even_height hr).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _)

/-- The four-step detour has only three even inputs regardless of depth.
Its shifted source is paid for by the same finite prefix estimate. -/
theorem competitive_root_height {x t E w p : ℕ} {c : ℝ} (hx : 0 < x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t))
    (hf : ∀ j < t, 32^p ≤ shortcut^[j] x) (he : 4 ≤ E)
    (hw : 64*shortcut^[t] x - 11 = 3^(E+3)*w)
    (hc : c ≤ (E+3 : ℝ) * log 3 - (E+6 : ℝ) * log 2 - gain x t) :
    2^E * w ≤ ⌈exp (log x + joinError p - c)⌉₊ + 1 ∧
    64*shortcut^[t] x ≤ 27*(⌈exp (log x + joinError p - c)⌉₊ + 1)^2 + 11 := by
  obtain ⟨hv, ha, hm, ho, _⟩ := target_root_minimum (shortcut_pos_iterate hx t) he hw
  have hg : c ≤ gain (2^E*w-1) (E+6) - gain x t := by
    unfold gain
    rw [ho]
    push_cast
    exact hc
  have hb : (↑(2^E*w-1 : ℕ) : ℝ) ≤ exp (log x + joinError p - c) := by
    apply (log_le_iff_le_exp (by exact_mod_cast hv : (0:ℝ) < ↑(2^E*w-1 : ℕ))).mp
    rw [← clockForm_eq_gain, meet_error_balance hm.symm] at hg
    linarith [pathError_tail hx hi hf, (pathError_between hv (E+6)).1]
  have hl : 2^E*w-1 ≤ ⌈exp (log x + joinError p - c)⌉₊ := by exact_mod_cast hb.trans (Nat.le_ceil _)
  have hg' : 2^E*w ≤ ⌈exp (log x + joinError p - c)⌉₊ + 1 := by omega
  refine ⟨hg', ?_⟩
  have hp : 0 < w := by by_contra! h; rw [show w = 0 by omega, mul_zero] at ha; omega
  have hu : 3^E*w ≤ (⌈exp (log x + joinError p - c)⌉₊ + 1)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left hg' 2)
    rw [mul_pow, ← pow_mul, mul_comm E, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) E)
      (by rw [sq]; exact Nat.le_mul_of_pos_left _ hp)
  rw [pow_add, mul_right_comm, show (3:ℕ)^3 = 27 by decide] at hw
  omega

end FormalDerivativeCollatz.Coupling
