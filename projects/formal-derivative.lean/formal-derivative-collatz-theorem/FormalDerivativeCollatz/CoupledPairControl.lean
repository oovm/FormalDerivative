import FormalDerivativeCollatz.CoupledPairCorridor

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ}

/-- Swapping the final valuations (2,1) to (1,2) keeps the total
    input derivative and prevents every win through j. The same proof
    allows a final valuation of one. -/
theorem pair_no_win_corridor (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {j : ℕ} (hj : 0 < j)
    (hd : ∀ k, 0 < k → k ≤ j → 4*2^(∑ t ∈ range k, a t) < 3*3^k)
    (hv : a j = 1) (hw : a (j+1) ≤ 2) :
    (∀ k, 0 < k → k ≤ j+2 → x 0 < x k) ∧
    ∀ i, 0 < i → i ≤ j → ¬ lagLevel x 0 2 < lagLevel x i 2 := by
  have hn : 0 < x 0 := by have := Nat.odd_iff.mp (ho 0); omega
  have hr (k : ℕ) (hk : 0 < k) (hkj : k ≤ j) :=
    pair_prefix_clear h hn (hd k hk hkj)
  have ha := pair_rise_one h ho (i := 0)
    (by change x 0 < x 1; have := hr 1 (by decide) hj; omega)
  have hy := hr j hj le_rfl
  have h₁ := h j
  have h₂ := h (j+1)
  rw [hv,pow_one] at h₁
  change 2^a (j+1)*x (j+2) = 3*x (j+1)+1 at h₂
  have hh := Nat.mul_le_mul_right (x (j+2))
    (show 2^a (j+1) ≤ 4 from Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  rw [h₂] at hh
  constructor
  · intro k hk hk'
    by_cases hb : k ≤ j
    · have := hr k hk hb
      omega
    have : k = j+1 ∨ k = j+2 := by omega
    rcases this with rfl|rfl <;> omega
  intro i hi hij hg
  rcases hij.eq_or_lt with heq|hlt
  · subst i
    rw [pair_gain_test h ho,ha,hv] at hg
    omega
  have hs := hr i hi hij
  have ht := hr (i+1) (by omega) hlt
  have hr' := ((pair_gain_return h ho (j := i) ha (by omega) (by omega)).mp hg).2
  omega

end FormalDerivativeCollatz.Coupling
