import FormalDerivativeCollatz.CoupledRunClass

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem prefix_shifted_bound (p n : ℕ) : shortcut^[p] n+1 ≤ 2^p*(n+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    unfold shortcut
    split <;> omega

/-- The suffix lengths are chosen before the prefix word. The gain compares
with the original input; the floor compares with the entry to the suffix. -/
theorem gain_after_any_prefix (p H : ℕ) :
    ∃ m b a : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ m ∧ b = 2*3^(a-1) ∧
      ∀ w : Fin p → Fin 2, ∃ r : Fin (2^(p+m+b)), ∀ n : ℕ, 0 < n →
        n % 2^(p+m+b) = r.val →
        inputWord p n = w ∧ 2^m ∣ shortcut^[p] n+1 ∧
        2^b ∣ shortcut^[m] (shortcut^[p] n) ∧
        (∀ i ≤ m+b, shortcut^[p] n ≤ shortcut^[i] (shortcut^[p] n)) ∧
        ∃ v : ℕ, 0 < v ∧ oddSteps a v = a ∧ shortcut^[a] v = shortcut^[p+m+b] n ∧
          H*(v+1) < n+1 := by
  obtain ⟨m,b,a,ha,hab,hbm,hb,hg⟩ := balanced_gain (2^p*H)
  refine ⟨m,b,a,ha,hab,hbm,hb,?_⟩
  intro w
  obtain ⟨r,hr⟩ := prescribed_run_class w m b
  refine ⟨r,?_⟩
  intro n hn hmod
  obtain ⟨hw,hd,z,he⟩ := hr n hmod
  obtain ⟨hf,v,hv,ho,hz,hsmall⟩ := hg _ z (shortcut_pos_iterate hn p) hd he
  refine ⟨hw,hd,⟨z,he⟩,hf,v,hv,ho,?_,?_⟩
  · rw [hz,show p+m+b = b+(m+p) by omega,iterate_add_apply,iterate_add_apply,he,shortcut_even_run]
  · rw [mul_assoc] at hsmall
    exact Nat.lt_of_mul_lt_mul_left (hsmall.trans_le (prefix_shifted_bound p n))

/-- In every binary cylinder, a whole subcylinder is forbidden below a
prescribed height on the same least missed orbit, at every visit. -/
theorem low_visit_exclusion (p H : ℕ) :
    ∃ L : ℕ, p < L ∧ ∀ w : Fin p → Fin 2, ∃ r : Fin (2^L),
      ∀ y : ℕ, 0 < y → y % 2^L = r.val → inputWord p y = w ∧
        ∀ x : ℕ, LeastMiss x → ∀ t : ℕ, shortcut^[t] x = y → H*(x+1) < y+1 := by
  obtain ⟨m,b,a,ha,hab,hbm,_,hg⟩ := gain_after_any_prefix p H
  refine ⟨p+m+b,by omega,?_⟩
  intro w
  obtain ⟨r,hr⟩ := hg w
  refine ⟨r,?_⟩
  intro y hy hmod
  obtain ⟨hw,_,_,_,v,hv,_,he,hl⟩ := hr y hy hmod
  refine ⟨hw,?_⟩
  intro x hx t ht
  have hm : shortcut^[a] v = shortcut^[p+m+b+t] x := by rw [iterate_add_apply,ht,he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hx.common_floor hv hm))) hl

end FormalDerivativeCollatz.Coupling
