import FormalDerivativeCollatz.CoupledRootCut

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A root divisible by three forces an extra ternary condition on the
negative companion, because the cut ends on an odd input. -/
theorem root_phase {j d t w n : ℕ} (hn : 3 ∣ n) (hw : w%3 = 2)
    (hq : w+d = 2^j*(n+5)) (hd : 5 ≤ d) (hu : d ≤ 5*2^j)
    (he : shadowNext^[t+j] d = shadowNext^[t] 5)
    (hj : j ≤ 2) : j = 2 ∧ d = 18 := by
  have h₀ (a : ℕ) (ha : t+j ≤ a) : InFive (shadowNext^[a] d) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [add_comm,iterate_add_apply,he]
    exact five_iterate (five_iterate (Or.inl rfl) t) l
  have hf (a : ℕ) : 5 ≤ shadowNext^[a] d := by
    by_cases h : t+j ≤ a
    · have hh := h₀ a h; unfold InFive at hh; omega
    · apply five_floor (t := t+j-a)
      rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)]
      exact h₀ _ le_rfl
  interval_cases j
  · norm_num at hq hu; omega
  · norm_num at hq hu
    have hh : d = 5 ∨ d = 8 := by omega
    rcases hh with rfl|rfl
    · rw [iterate_add_apply] at he
      have := five_cancel (five_iterate (Or.inl rfl) 1) (Or.inl rfl) he
      exact absurd this (by decide)
    · exact absurd (hf 1) (by decide)
  · norm_num at hq hu
    have hh : d = 6 ∨ d = 9 ∨ d = 12 ∨ d = 15 ∨ d = 18 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · exact absurd (hf 1) (by decide)
    · have ha := congrArg (fun x => shadowNext^[5] x) he
      change shadowNext^[5] (shadowNext^[t+2] 9) = shadowNext^[5] (shadowNext^[t] 5) at ha
      rw [← iterate_add_apply,← iterate_add_apply,show 5+(t+2) = t+7 by omega,
        add_comm 5 t,iterate_add_apply,iterate_add_apply] at ha
      have h₁ : InFive (shadowNext^[7] 9) := Or.inl (by decide)
      exact absurd (five_cancel h₁ (five_iterate (Or.inl rfl) 5) ha) (by decide)
    · exact absurd (hf 2) (by decide)
    · exact absurd (hf 5) (by decide)
    · exact ⟨rfl,rfl⟩

end FormalDerivativeCollatz.Coupling
