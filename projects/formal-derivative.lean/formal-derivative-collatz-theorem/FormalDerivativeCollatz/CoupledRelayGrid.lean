import FormalDerivativeCollatz.CoupledRelayLabel

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Shifting back by the binary length of 3^q puts all the cuts at one scale. -/
def gridTime (R q : ℕ) := 7*R + Nat.log 2 (3^q)

theorem gridTime_bounds {q R : ℕ} (hq : q ≤ R) :
    7*R ≤ gridTime R q ∧ gridTime R q ≤ 9*R := by
  have h : 3^q ≤ (2:ℕ)^(2*q) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) q
  have hi := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at hi
  unfold gridTime
  omega

theorem gridTime_step (R q d : ℕ) :
    gridTime R q + d ≤ gridTime R (q+d) := by
  have h : (2:ℕ)^(Nat.log 2 (3^q)+d) ≤ 3^(q+d) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity))
      (Nat.pow_le_pow_left (by decide) d)
  unfold gridTime
  rw [add_assoc]
  exact Nat.add_le_add_left (Nat.le_log_of_pow_le (by decide) h) _

theorem grid_interval {n R q u : ℕ} (h : PhaseCut n q (gridTime R q) u) :
    2^(7*R)*n < 2*u ∧ u+1 ≤ 2^(7*R)*(n+2) := by
  have ha := Nat.pow_log_le_self 2 (by positivity : (3:ℕ)^q ≠ 0)
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (3^q)
  rw [pow_succ] at hb
  have hl := h.lower
  have hu := h.upper
  unfold gridTime at hl hu
  rw [pow_add,mul_comm (2^(7*R)),mul_assoc] at hl hu
  constructor
  · apply Nat.lt_of_mul_lt_mul_left
    exact hl.trans_le (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb.le)
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^q)
    exact hu.trans (Nat.mul_le_mul_right _ ha)

theorem grid_cuts {x M : ℕ} (hx : x%2 = 1) (hr : Octave HitsOne x)
    (hm : x ≤ M) (R : ℕ) :
    ∃ n, 6*M < n ∧ n ≤ 3600000*M ∧ ∃ u : ℕ → ℕ, ∀ q ≤ R,
      PhaseCut n q (gridTime R q) (u q) := by
  obtain ⟨n,hl,hu,h⟩ := octave_cut_all hx hr hm
  choose u hs using fun q => h q (gridTime R q - 7*q)
  refine ⟨n,hl,hu,u,?_⟩
  intro q hq
  have he := hs q
  rw [Nat.add_sub_of_le (by have := (gridTime_bounds hq).1; omega)] at he
  exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2⟩

end FormalDerivativeCollatz.Coupling
