import FormalDerivativeCollatz.CoupledPairSpectrum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {j : ℕ}

/-- A bound on the pure input derivative separates the next input
    from the entire interval of two-step returns. -/
theorem pair_prefix_clear (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (hn : 0 < x 0) {k : ℕ}
    (hd : 4*2^(∑ t ∈ range k, a t) < 3*3^k) :
    4*x 0 < 3*x k := by
  have hu := Nat.mul_lt_mul_of_pos_right hd hn
  have hv := Nat.mul_le_mul_left 3 (prefix_input_bound h k)
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(∑ t ∈ range k, a t))
  linarith only [hu,hv]

/-- A sufficient cylinder condition for a first strict win. Every
    proper prefix is tested on the same orbit, with no condition on
    the order of the valuations beyond the derivative inequalities. -/
theorem pair_first_corridor (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hj : 0 < j)
    (hd : ∀ k, 0 < k → k ≤ j → 4*2^(∑ t ∈ range k, a t) < 3*3^k)
    (hu : 5*3^j < 7*2^(∑ t ∈ range j, a t))
    (hx : 5*3^j*2^(∑ t ∈ range j, a t) < x 0)
    (hv : a j = 2) (hw : a (j+1) = 1) :
    (∀ k, 0 < k → k ≤ j+2 → x 0 < x k) ∧
    lagLevel x 0 2 < lagLevel x j 2 ∧
    ∀ i, 0 < i → i < j → ¬ lagLevel x 0 2 < lagLevel x i 2 := by
  have hn : 0 < x 0 := by omega
  have hr (k : ℕ) (hk : 0 < k) (hkj : k ≤ j) :=
    pair_prefix_clear h hn (hd k hk hkj)
  have ha := pair_rise_one h ho (i := 0) (by change x 0 < x 1; have := hr 1 (by decide) hj; omega)
  refine ⟨?_,?_,?_⟩
  · have hy := hr j hj le_rfl
    have h₁ := h j
    have h₂ := h (j+1)
    rw [hv,show (2:ℕ)^2 = 4 by decide] at h₁
    rw [hw,pow_one] at h₂
    change 2*x (j+2) = 3*x (j+1)+1 at h₂
    intro k hk hk'
    by_cases hb : k ≤ j
    · have := hr k hk hb
      omega
    have : k = j+1 ∨ k = j+2 := by omega
    rcases this with rfl|rfl <;> omega
  · rw [pair_gain_test h ho,ha,hv]
    change 5*x j < 7*x 0
    let P := 2^(∑ t ∈ range j, a t)
    have hc := pair_prefix_cap h j P le_rfl
    have hq := Nat.mul_le_mul_right (x 0) (show 5*3^j+1 ≤ 7*P from hu)
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    change 5*3^j*P < x 0 at hx
    change P*x j+P ≤ 3^j*(x 0+P) at hc
    linarith only [hc,hx,hq,Nat.zero_le P]
  intro i hi hij hg
  have hs := hr i hi hij.le
  have ht := hr (i+1) (by omega) hij
  have hr' := ((pair_gain_return h ho (j := i) ha (by omega) (by omega)).mp hg).2
  omega

end FormalDerivativeCollatz.Coupling
