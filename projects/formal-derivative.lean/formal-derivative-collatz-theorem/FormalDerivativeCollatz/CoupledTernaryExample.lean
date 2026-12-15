import FormalDerivativeCollatz.CoupledTernaryDelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- All possible values at least 27 reached from below 27 by this path shape. -/
def smallRunTargets : Finset ℕ := {29,32,35,38,40,44,53,80}

theorem small_run_targets {y a b w : ℕ} (hy : 27 ≤ y) (hs : 2^a*w ≤ 27)
    (he : 3^a*w = 2^b*y+1) : y ∈ smallRunTargets := by
  have hw : 0 < w := by
    by_contra! hn
    rw [show w = 0 by omega,mul_zero] at he
    omega
  have ha : a ≤ 4 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ a by omega)
    have := Nat.le_mul_of_pos_right (2^a) hw
    omega
  have hz : 3^a*w ≤ 81 := by interval_cases a <;> norm_num at * <;> omega
  have hb : b ≤ 1 := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b by omega)
    have := Nat.mul_le_mul ht hy
    omega
  simp only [smallRunTargets,mem_insert,mem_singleton]
  interval_cases a <;> interval_cases b <;> norm_num at he hs <;> omega

set_option maxRecDepth 12000 in
theorem no_run_before_descent_27 :
    shortcut^[59] 27 = 23 ∧ ∀ t < 59, 27 ≤ shortcut^[t] 27 ∧
      ∀ a b w : ℕ, 3^a*w = 2^b*shortcut^[t] 27+1 → 28 ≤ 2^a*w := by
  have hc : ∀ i : Fin 59, 27 ≤ shortcut^[i.val] 27 ∧ shortcut^[i.val] 27 ∉ smallRunTargets := by
    decide +kernel
  refine ⟨by decide +kernel,?_⟩
  intro t ht
  obtain ⟨hl,hn⟩ := hc ⟨t,ht⟩
  exact ⟨hl,fun a b w he => by_contra fun h => hn (small_run_targets hl (by omega) he)⟩

end FormalDerivativeCollatz.Coupling
