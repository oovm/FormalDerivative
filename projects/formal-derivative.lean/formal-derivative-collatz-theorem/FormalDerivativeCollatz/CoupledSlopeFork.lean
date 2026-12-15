import FormalDerivativeCollatz.CoupledSlopeBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- At every sufficiently late visit, a competing path at a fixed
relative slope must use the very same final edge. This includes the
exclusion of the empty arrival. -/
theorem competitive_last_edge {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (c : ℝ) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ v s : ℕ, 0 < v →
      shortcut^[s] v = shortcut^[t+1] x → c ≤ gain v s - gain x (t+1) →
      ∃ j : ℕ, s = j+1 ∧ shortcut^[j] v = shortcut^[t] x := by
  obtain ⟨K, hk⟩ := competitive_common_suffix hx hi c
  refine ⟨K, fun t ht v s hv hm hc => ?_⟩
  obtain ⟨i, hi', j, _, d, ha, hb, he⟩ := hk v (t+1) s hv hm.symm hc
  cases d with
  | zero => omega
  | succ d =>
    refine ⟨d+j, by omega, ?_⟩
    rw [show t = d+i by omega, iterate_add_apply, iterate_add_apply, he]

/-- Every odd edge has an even alternative predecessor, namely 3u+1.
On an escape, even its largest possible incoming derivative becomes
negligible compared with that of the original prefix. -/
theorem odd_fork_gap {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (C : ℝ) :
    ∃ K : ℕ, ∀ t ≥ K, shortcut^[t] x % 2 = 1 →
      bestGain (3*shortcut^[t] x+1) + C < gain x t := by
  obtain ⟨K, hk⟩ := competitive_last_edge hx hi (-C - Real.log 3)
  refine ⟨K, fun t ht ho => ?_⟩
  let u := shortcut^[t] x
  let w := 3*u+1
  have hw : 0 < w := by unfold w; omega
  have h₀ : w % 2 = 0 := by change u%2 = 1 at ho; unfold w; omega
  have hh : shortcut w = shortcut u := by
    change u%2 = 1 at ho
    simp [shortcut, h₀, ho, show w = 3*u+1 from rfl] <;> omega
  obtain ⟨v, hv, he, hg⟩ := (bestGain_spec hw).1
  let s := (bestClocks w).1
  have hm : shortcut^[s+1] v = shortcut^[t+1] x := by
    rw [iterate_succ_apply', he, hh, iterate_succ_apply']
  by_contra! hn
  have hc : -C - Real.log 3 ≤ gain v (s+1) - gain x (t+1) := by
    rw [gain_add, gain_add x t, he, hg]
    have h₁ : gain w 1 = -Real.log 2 := by simp [gain, oddSteps, h₀]
    have h₂ : gain (shortcut^[t] x) 1 = Real.log 3 - Real.log 2 := by simp [gain, oddSteps, ho]
    rw [h₁, h₂]
    change gain x t ≤ bestGain w + C at hn
    linarith
  obtain ⟨j, hj, h⟩ := hk t ht v _ hv hm hc
  have hq : shortcut^[t] x = w := h.symm.trans (by rw [← Nat.succ.inj hj]; exact he)
  rw [hq, h₀] at ho
  contradiction

end FormalDerivativeCollatz.Coupling
