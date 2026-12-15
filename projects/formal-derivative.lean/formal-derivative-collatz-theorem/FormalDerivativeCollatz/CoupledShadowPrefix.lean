import FormalDerivativeCollatz.CoupledShadowSharp

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem shadow_triple {n t : ℕ} (h : ShadowSharp n t 5) (hd : 8 ∣ shortcut^[t] n+5) :
    shortcut^[t] n % 2 = 1 ∧ shortcut^[t+1] n % 2 = 1 ∧ shortcut^[t+2] n % 2 = 0 ∧
    ShadowSharp n (t+1) 7 ∧ ShadowSharp n (t+2) 10 ∧ ShadowSharp n (t+3) 5 ∧
    8*(shortcut^[t+3] n+5) = 9*(shortcut^[t] n+5) ∧
    oddSteps (t+3) n = oddSteps t n + 2 := by
  have step (j : ℕ) : shortcut^[j+1] n = shortcut (shortcut^[j] n) := iterate_succ_apply' _ _ _
  have h₁ : shortcut^[t] n % 2 = 1 := by omega
  have e₁ : 2*shortcut^[t+1] n = 3*shortcut^[t] n+1 := by
    rw [step,twice_shortcut,h₁,pow_one]
  have h₂ : shortcut^[t+1] n % 2 = 1 := by omega
  have e₂ : 2*shortcut^[t+2] n = 3*shortcut^[t+1] n+1 := by
    rw [step,twice_shortcut,h₂,pow_one]
  have h₃ : shortcut^[t+2] n % 2 = 0 := by omega
  have e₃ : 2*shortcut^[t+3] n = shortcut^[t+2] n := by
    rw [step,twice_shortcut,h₃,pow_zero,one_mul,add_zero]
  have ha : ShadowSharp n (t+1) 7 := h.odd (by decide) (by decide) (by decide) h₁
  have hb : ShadowSharp n (t+2) 10 := ha.odd (by decide) (by decide) (by decide) h₂
  refine ⟨h₁,h₂,h₃,ha,hb,hb.even h₃,by omega,?_⟩
  rw [oddSteps_succ,oddSteps_succ,oddSteps_succ,h₃,h₂,h₁]

theorem shadow_turns {n k : ℕ} (h : 8^k ∣ n+5) (j : ℕ) (hj : j ≤ k) :
    ShadowSharp n (3*j) 5 ∧ 8^(k-j) ∣ shortcut^[3*j] n+5 ∧
    8^j*(shortcut^[3*j] n+5) = 9^j*(n+5) ∧ oddSteps (3*j) n = 2*j := by
  induction j with
  | zero => simpa [oddSteps] using And.intro (ShadowSharp.start n) h
  | succ j ih =>
    obtain ⟨hs,hd,he,hr⟩ := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega,pow_succ'] at hd
    obtain ⟨_,_,_,_,_,hs',he',hr'⟩ := shadow_triple hs ((dvd_mul_right _ _).trans hd)
    rw [Nat.mul_succ]
    refine ⟨hs',?_,?_,by omega⟩
    · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8)
      rw [he']
      exact dvd_mul_of_dvd_right hd _
    · rw [pow_succ 8,mul_assoc,he',mul_left_comm,he,pow_succ' 9,mul_assoc]

theorem shadow_prefix {n k t : ℕ} (h : 8^k ∣ n+5) (ht : t ≤ 3*k) :
    ∃ c : ℕ, (c = 5 ∨ c = 7 ∨ c = 10) ∧ ShadowSharp n t c := by
  let j := t/3
  obtain ⟨hs,hd,_,_⟩ := shadow_turns h j (by unfold j; omega)
  by_cases he : t = 3*j
  · exact ⟨5,Or.inl rfl,he.symm ▸ hs⟩
  have hh : 8 ∣ 8^(k-j) := dvd_pow_self _ (by unfold j at *; omega)
  obtain ⟨_,_,_,ha,hb,_⟩ := shadow_triple hs (hh.trans hd)
  rcases (show t = 3*j+1 ∨ t = 3*j+2 by unfold j at *; omega) with he'|he'
  · exact ⟨7,Or.inr (Or.inl rfl),he'.symm ▸ ha⟩
  · exact ⟨10,Or.inr (Or.inr rfl),he'.symm ▸ hb⟩

end FormalDerivativeCollatz.Coupling
