import FormalDerivativeCollatz.CoupledShadowMinimum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A one-step lag with exactly one more odd input, retained at every later meeting. -/
theorem shadow_one_extra (d : ℕ) (t : ℕ) (ht : 6 ≤ t) :
    39+128*d < 59+192*d ∧
    shortcut^[t+1] (39+128*d) = shortcut^[t] (59+192*d) ∧
    oddSteps (t+1) (39+128*d) = oddSteps t (59+192*d)+1 := by
  refine ⟨by omega,?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    have h₁ : shortcut^[7] 39 = 76 ∧ oddSteps 7 39 = 5 := by decide
    have h₂ : shortcut^[6] 59 = 76 ∧ oddSteps 6 59 = 4 := by decide
    have h := shortcut_lift 7 39 d
    have g := shortcut_lift 6 59 (3*d)
    rw [h₁.1,h₁.2] at h
    rw [h₂.1,h₂.2] at g
    rw [show (2:ℕ)^7 = 128 by decide] at h
    rw [show 2^6*(3*d) = 192*d by ring] at g
    rw [show 6+1 = (7:ℕ) by decide,h.1,h.2,g.1,g.2]
    exact ⟨by ring,rfl⟩
  | succ t _ ih =>
    obtain ⟨he,ho⟩ := ih
    constructor
    · rw [iterate_succ_apply' shortcut (t+1),he,iterate_succ_apply' shortcut t]
    · rw [oddSteps_succ,ho,he,oddSteps_succ t]
      omega

/-- Every prescribed duration admits a pair of positive starts on which the
odd cost of a smaller source is exactly one more, simultaneously from step six. -/
theorem shadow_exact_family (k : ℕ) :
    ∃ n v : ℕ, 0 < v ∧ v < n ∧ 8^(k+2) ∣ n+5 ∧
      ∀ t : ℕ, 6 ≤ t → t ≤ 3*(k+2) →
        n ≤ shortcut^[t] n ∧ shortcut^[t+1] v = shortcut^[t] n ∧
        oddSteps (t+1) v = oddSteps t n+1 ∧
        ∀ u s : ℕ, u < n → shortcut^[s] u = shortcut^[t] n → oddSteps t n < oddSteps s u := by
  have hp : 8^k%3 ≠ 0 := by
    have h : Nat.Coprime 3 (8^k) := (by decide : Nat.Coprime 3 8).pow_right _
    intro hz
    have := h.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero hz)
    omega
  obtain ⟨w,d,hd⟩ : ∃ w d : ℕ, 8^k*w = 1+3*d := by
    by_cases h : 8^k%3 = 1
    · exact ⟨1,8^k/3,by omega⟩
    · exact ⟨2,(2*8^k)/3,by omega⟩
  have hh : 8^(k+2) ∣ 59+192*d+5 := by
    refine ⟨w,?_⟩
    rw [pow_add,mul_right_comm,hd]
    ring
  refine ⟨59+192*d,39+128*d,by omega,by omega,hh,?_⟩
  intro t ht ht'
  obtain ⟨hf,hm⟩ := shadow_prefix_minimum hh ht'
  obtain ⟨_,he,ho⟩ := shadow_one_extra d t ht
  exact ⟨hf,he,ho,hm⟩

end FormalDerivativeCollatz.Coupling
