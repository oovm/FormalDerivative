import FormalDerivativeCollatz.CoupledSlopeSuffix

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A finite prefix containing any prescribed number of even inputs
exists for every natural number. An all-odd tail would force its shifted
initial value to be divisible by arbitrarily high powers of two. -/
theorem even_inputs_unbounded (x R : ℕ) :
    ∃ t : ℕ, oddSteps t x + R ≤ t := by
  induction R with
  | zero => exact ⟨0, by simp [oddSteps]⟩
  | succ R ih =>
    obtain ⟨t, ht⟩ := ih
    let u := shortcut^[t] x
    have he : ∃ j : ℕ, shortcut^[j] u % 2 = 0 := by
      by_contra! hn
      have hd : 2^(u+1) ∣ u+1 := prefix_odd_divisor fun i _ => by
        have := hn i
        omega
      exact (Nat.lt_two_pow_self (n := u+1)).not_ge (Nat.le_of_dvd (by omega) hd)
    obtain ⟨j, hj⟩ := he
    have hb (l : ℕ) : oddSteps l u ≤ l := by
      induction l with
      | zero => simp [oddSteps]
      | succ l ih => rw [oddSteps_succ]; omega
    refine ⟨t+(j+1), ?_⟩
    rw [oddSteps_concat, oddSteps_succ]
    change oddSteps t x + (oddSteps j u + shortcut^[j] u % 2) + _ ≤ _
    have := hb j
    omega

/-- A fixed derivative ratio forces the competing path to contain as
many even inputs as requested, uniformly over all sufficiently late visits. -/
theorem competitive_even_inputs {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (c : ℝ) (R : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ v s : ℕ, 0 < v → shortcut^[t] x = shortcut^[s] v →
      c ≤ gain v s - gain x t → oddSteps s v + R ≤ s := by
  obtain ⟨K, hk⟩ := competitive_common_suffix hx hi c
  obtain ⟨N, hn⟩ := even_inputs_unbounded x (K+R)
  have hb (l u : ℕ) : oddSteps l u ≤ l := by
    induction l with
    | zero => simp [oddSteps]
    | succ l ih => rw [oddSteps_succ]; omega
  refine ⟨N, fun t ht v s hv hm hc => ?_⟩
  obtain ⟨i, hi', j, _, d, ha, ha', he⟩ := hk v t s hv hm hc
  have hl : oddSteps t x + (K+R) ≤ t := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [oddSteps_concat]
    have := hb b (shortcut^[N] x)
    omega
  rw [ha, oddSteps_concat, he] at hl
  rw [ha', oddSteps_concat]
  have := hb j v
  omega

end FormalDerivativeCollatz.Coupling
