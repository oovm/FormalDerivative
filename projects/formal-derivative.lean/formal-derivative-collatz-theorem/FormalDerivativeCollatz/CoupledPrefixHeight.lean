import FormalDerivativeCollatz.CoupledPrefixInteger

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d e k l : ℕ}

theorem prefix_shift_height (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) {s t : ℕ} (hst : s ≤ t) : x t ≤ 2^(t-s)*x s := by
  have hs (j : ℕ) : 2^a (s+j)*x (s+(j+1)) = 3*x (s+j)+1 := by rw [← add_assoc,h]
  have ht := window_input_height (x := fun j => x (s+j)) (a := fun j => a (s+j))
    hs (fun j => ho _) (t-s)
  simpa only [Nat.add_sub_of_le hst,Nat.add_zero] using ht

/-- The depth of the second prefix is paid by the elapsed time since
    the first, in either order of their bit lengths. -/
theorem shared_prefix_height {v : ℕ} (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hd : d < e)
    (hu : v / 2^k = x (i+d)) (hv : v / 2^l = x (i+e)) :
    Nat.log 2 (x (i+e)) + 1 ≤ 7*(e-d) := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  have hg : 0 < e-d := by omega
  obtain ⟨j,hj,ht,hh⟩ := shared_prefix_valley h hp hd (prefix_integer_gap hg) hu hv
  have hsmall : x j < (e-d+4)*(3^(e-d)+1) := by
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity)] at hh
    exact_mod_cast hh
  have he := hsmall.trans_le (prefix_valley_scale (e-d) hg)
  have hc := (prefix_shift_height h ho ht).trans_lt
    (Nat.mul_lt_mul_of_pos_left he (by positivity : 0 < 2^(i+e-j)))
  rw [← pow_add] at hc
  have := Nat.log_lt_of_lt_pow (hp (i+e)).ne' hc
  omega

/-- All lengths in a chain of prefixes are different once the
    visited integers are distinct. -/
theorem shared_prefix_distinct {v u w : ℕ} (hu : v / 2^k = u) (hw : v / 2^l = w)
    (hp : 0 < u) (hq : 0 < w) (he : Nat.log 2 u = Nat.log 2 w) : u = w := by
  have depth {n r : ℕ} (ha : v / 2^r = n) (hn : 0 < n) :
      Nat.log 2 v = r + Nat.log 2 n := by
    have hv := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^r)).mp ha.ge
    have ht := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^r)).mp
      (show v / 2^r < n+1 by omega)
    rw [mul_comm] at hv ht
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')).trans hv
    · rw [add_assoc,pow_add]
      exact ht.trans_le (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  have h₁ := depth hu hp
  have h₂ := depth hw hq
  have : k = l := by omega
  subst l
  exact hu.symm.trans hw

end FormalDerivativeCollatz.Coupling
