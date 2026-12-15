import FormalDerivativeCollatz.CoupledTernaryVisits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 真实正整数的有限对照。任给长度、深度和下界，归一轨道也能让每个时刻
在每一层都处于同一个余类，即负一所在的余类。 -/
theorem fastVisits_finite_control (L R B : ℕ) :
    ∃ x > B, HitsOne x ∧ ∀ t ≤ L, ∀ r ≤ R, 0 < r →
      shortcut^[t] x % 3^(5*r) = 3^(5*r)-1 ∧ 3^(5*r)-1 ∈ fastResidues r := by
  classical
  let k := L+1
  let m := k+5*R
  have hc : (3^m-1)%3 ≠ 0 := by
    rw [show m = L+5*R+1 by unfold m k; omega, pow_succ']
    have : 0 < 3^(L+5*R) := by positivity
    omega
  obtain ⟨a,d,hd,he⟩ := hit_ternary_target (by decide : 1%3 ≠ 0) hc m (B+1)
  rw [mul_one] at he
  have hu : 0 < 3^m := by positivity
  let x := 2^k*(3^(5*R)*(d+1))-1
  have hl : d+1 ≤ 2^k*(d+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hz : 2^k*(d+1) ≤ 2^k*(3^(5*R)*(d+1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  have hx : x+1 = 2^k*(3^(5*R)*(d+1)) := by unfold x; omega
  refine ⟨x, by omega, ?_, ?_⟩
  · have hm := (shifted_odd_run k hx).1
    rw [← mul_assoc, ← pow_add, show k+5*R = m from rfl, Nat.mul_succ] at hm
    have hs : shortcut^[k] x = 2^a*1 := by rw [mul_one]; omega
    rw [hits_shortcut x k, hs, hits_shortcut _ a, shortcut_even_run]
    exact ⟨0, rfl⟩
  · intro t ht r hr hp
    have ht' : t ≤ k := by unfold k; omega
    have he' : x+1 = 2^t*(2^(k-t)*(3^(5*R)*(d+1))) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht', hx]
    have hv := (shifted_odd_run t he').1
    have h3 : 3^(5*r) ∣ shortcut^[t] x+1 := by
      rw [hv]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 5*r ≤ 5*R)) _) _) _
    have hh : 0 < 3^(5*r) := by positivity
    have hw : 1 < 3^(5*r) := one_lt_pow₀ (by decide) (by omega)
    constructor
    · obtain ⟨w, hw'⟩ := h3
      cases w with
      | zero => simp at hw'
      | succ w =>
        rw [Nat.mul_succ] at hw'
        rw [show shortcut^[t] x = 3^(5*r)-1+3^(5*r)*w by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ?_⟩
      rintro (_|b) hb hb'
      · omega
      obtain ⟨v,hv,ho,he⟩ := (all_odd_source_iff b (3^(5*r)-1)).mpr
        (by rw [Nat.sub_add_cancel hh]; exact pow_dvd_pow 3 hb)
      exact ⟨b+1, by omega, v, hv, he, ho⟩

end FormalDerivativeCollatz.Coupling
