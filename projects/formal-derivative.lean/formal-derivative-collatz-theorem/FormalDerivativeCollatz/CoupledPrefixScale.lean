import FormalDerivativeCollatz.CoupledPrefixValley

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {d : ℕ} {ε : ℝ}

/-- A freely chosen intermediate time separates two possible low
    visits. The first alternative concerns the terminal integer itself. -/
theorem prefix_two_scales (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hd : 0 < d)
    (hg : ∀ z : ℤ, 0 < z-d*binaryAngle → ε ≤ z-d*binaryAngle)
    (hr : PrefixLag x d) (b : ℕ) :
    (∃ n ≥ d, x n < 2^b*x 0) ∨ ∃ j > b, ε*x j < d+2 := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  obtain ⟨i,k,hk,he⟩ := hr
  by_cases hb : x (i+d) < 2^b*x 0
  · exact Or.inl ⟨i+d,by omega,hb⟩
  have hi : b < i := by
    by_contra! hle
    have ht := (window_input_height h ho i).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    exact hb ((lag_prefix_smaller (hp _) hk he).trans_le ht)
  obtain ⟨j,hj,_,hw⟩ := prefix_valley h hp hd hg hk he
  exact Or.inr ⟨j,hi.trans hj,hw⟩

/-- Eventual bounds suffice; nothing is imposed on the early values
    of the envelope, which could even lie below the initial value. -/
theorem prefix_exclusion (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) {f : ℕ → ℕ} {g : ℕ → ℝ}
    (hf : ∀ᶠ t : ℕ in atTop, ∀ n ≥ t, 2^(f t)*x 0 ≤ x n)
    (ht : Tendsto f atTop atTop)
    (hg : ∀ᶠ d : ℕ in atTop, ∀ z : ℤ, 0 < z-d*binaryAngle → g d ≤ z-d*binaryAngle)
    (hw : ∀ᶠ d : ℕ in atTop, (d:ℝ)+2 ≤ g d * ((2:ℝ)^(f (f d)) * x 0)) :
    ∀ᶠ d : ℕ in atTop, ¬ PrefixLag x d := by
  filter_upwards [hf,ht.eventually hf,hg,hw,eventually_gt_atTop 0] with d h₁ h₂ h₃ h₄ hd
  intro hr
  have hp : 0 < g d := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity : (0:ℝ) < d+2) h₄) (by positivity)
  rcases prefix_two_scales h ho hd h₃ hr (f d) with ⟨n,hn,hu⟩|⟨j,hj,hu⟩
  · exact hu.not_ge (h₁ n hn)
  have hh : (2:ℝ)^(f (f d)) * x 0 ≤ x j := by exact_mod_cast h₂ j hj.le
  exact hu.not_ge (h₄.trans (mul_le_mul_of_nonneg_left hh hp.le))

end FormalDerivativeCollatz.Coupling
