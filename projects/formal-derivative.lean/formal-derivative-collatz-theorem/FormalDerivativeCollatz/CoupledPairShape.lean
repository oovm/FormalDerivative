import FormalDerivativeCollatz.CoupledPairBand

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Arbitrarily large odd starts realizing a prescribed nonempty
    positive valuation word, on one actual infinite orbit each. -/
theorem pair_word_start {w : List ℕ} (hn : w ≠ []) (hw : ∀ b ∈ w, 0 < b) (B : ℕ) :
    ∃ x a : ℕ → ℕ, B < x 0 ∧ (∀ t, 2^a t*x (t+1) = 3*x t+1) ∧
      (∀ t, Odd (x t)) ∧ branchBlock a 0 w.length = w := by
  obtain ⟨c,_,hc,hr⟩ := realizes_class hn hw
  let n := c+2^(w.sum+1)*(B+1)
  have he : n ≡ c [MOD 2^(w.sum+1)] := Nat.add_mul_mod_self_left _ _ _
  have ho : Odd n := odd_of_modEq_odd (dvd_pow_self _ (by omega)) hc he
  obtain ⟨x,a,hx,h,ho'⟩ := odd_orbit_exists ho
  have hl : B < n := by
    have hh := Nat.le_mul_of_pos_left (B+1) (Nat.two_pow_pos (w.sum+1))
    unfold n
    omega
  refine ⟨x,a,hx.symm ▸ hl,h,ho',?_⟩
  apply realizes_word_unique_of_odd _ _ _ (ho' 0) (realizes_branchBlock x a h ho' 0 _)
  · rw [hx]
    exact (hr n).mpr he
  exact branchBlock_length _ _ _

/-- A run of ones, a freely chosen compensating exponent, and the
    final exponents two and one. The last one keeps the whole window
    above its starting point once the close return is above it. -/
theorem pair_shaped_start (m b B : ℕ) (hb : 0 < b) :
    ∃ x a : ℕ → ℕ, B < x 0 ∧ (∀ t, 2^a t*x (t+1) = 3*x t+1) ∧
      (∀ t, Odd (x t)) ∧ (∀ i, 0 < i → i ≤ m → x 0 < x i) ∧
      (∑ t ∈ range (m+1), a t) = m+b ∧ a (m+1) = 2 ∧ a (m+2) = 1 := by
  let w := ((List.replicate m 1 ++ [b]) ++ [2]) ++ [1]
  have hw : ∀ i ∈ w, 0 < i := by
    intro i hi
    simp [w] at hi
    omega
  obtain ⟨x,a,hx,h,ho,he⟩ := pair_word_start (by simp [w]) hw B
  rw [show w.length = m+3 by simp [w],branchBlock_snoc,zero_add] at he
  unfold w at he
  have split {u v : List ℕ} {r s : ℕ} (e : u++[r] = v++[s]) : u = v ∧ r = s := by
    have hr := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,List.cons.injEq] at hr
    exact ⟨List.reverse_injective hr.2,hr.1⟩
  obtain ⟨he',hu⟩ := split he
  rw [branchBlock_snoc,zero_add] at he'
  obtain ⟨he'',hv⟩ := split he'
  refine ⟨x,a,hx,h,ho,?_,?_,hv,hu⟩
  · have aux (i k : ℕ) (hk : branchBlock a i (k+1) = List.replicate k 1 ++ [b]) :
        ∀ r, 0 < r → r ≤ k → x i < x (i+r) := by
      induction k generalizing i with
      | zero => intro r h₁ h₂; omega
      | succ k ih =>
        rw [branchBlock,List.replicate_succ,List.cons_append,List.cons.injEq] at hk
        have hs := h i
        rw [hk.1,pow_one] at hs
        intro r hr hkr
        by_cases heq : r = 1
        · subst r; omega
        have ht := ih (i+1) hk.2 (r-1) (by omega) (by omega)
        rw [show i+1+(r-1) = i+r by omega] at ht
        omega
    simpa only [zero_add] using aux 0 m he''
  rw [← branchBlock_sum_zero,he'']
  simp [List.sum_replicate]

end FormalDerivativeCollatz.Coupling
