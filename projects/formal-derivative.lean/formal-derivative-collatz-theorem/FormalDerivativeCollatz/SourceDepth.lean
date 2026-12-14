import FormalDerivativeCollatz.SourceBlock

/-! The first comparison within a fixed budget of reverse steps can
precede the first ordinary drop by an arbitrarily long growing run. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem source_before_block {n s t z r : ℕ} (hd : 2^s ∣ n+1)
    (he : shortcut^[s] n = 2^t*z) (hl : 3^r*(n+1) < 2^r*(z+1)) :
    ∀ i < s+t, ∀ j ≤ i, j ≤ r+1 → ∀ v, shortcut^[j] v = shortcut^[i] n → n ≤ v := by
  intro i hi j hj hr v hv
  by_cases his : i ≤ s
  · exact exclude_shallow_source (odd_shift_prefix hd his).symm.le hj hv
  have hz : n ≤ z := exclude_shallow_source hl.le (Nat.zero_le r)
    (show shortcut^[0] z = z from rfl)
  have hzp : 1 ≤ z := by
    by_contra! hn
    simp [show z = 0 by omega,show n = 0 by omega] at hl
    exact hl.not_ge (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)
  obtain ⟨l,hl'⟩ := Nat.exists_eq_add_of_le (show s ≤ i by omega)
  have hlt : l < t := by omega
  have hi' : shortcut^[i] n = 2^(t-l)*z := by
    have hp : 2^t*z = 2^l*(2^(t-l)*z) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le]
    rw [hl',add_comm,iterate_add_apply,he,hp,shortcut_even_run]
  have h2 : 2 ≤ 2^(t-l) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ t-l)
  have hh := Nat.mul_le_mul_right z h2
  rw [← hi'] at hh
  have hh' := Nat.mul_le_mul_left (2^r) (show 3*(z+1) ≤ 2*(shortcut^[i] n+1) by omega)
  refine exclude_shallow_source ?_ hr hv
  rw [pow_succ' 3,mul_assoc,pow_succ 2,mul_assoc]
  exact (Nat.mul_le_mul_left 3 hl.le).trans (by rw [mul_left_comm 3]; exact hh')

theorem source_after_block {n z r l h : ℕ} (hd : 2^h ∣ z+1)
    (hl : 3^r*(n+1) < 2^r*(z+1)) (hi : l ≤ h) :
    ∀ j ≤ r+l, ∀ v, shortcut^[j] v = shortcut^[l] z → n ≤ v := by
  intro j hj v hv
  refine exclude_shallow_source ?_ hj hv
  rw [pow_add,pow_add,mul_assoc (2^r),odd_shift_prefix hd hi]
  calc
    _ = 3^l*(3^r*(n+1)) := by ac_rfl
    _ ≤ 3^l*(2^r*(z+1)) := Nat.mul_le_mul_left _ hl.le
    _ = _ := by ac_rfl

theorem prescribed_source_depth (r h B : ℕ) :
    ∃ n I v : ℕ, B < n ∧ 2 < n ∧ ¬ 3 ∣ n+1 ∧ 0 < v ∧ v < n ∧ r+1 < I ∧
      (∀ i < I, ∀ j ≤ i, j ≤ r+1 → ∀ w, shortcut^[j] w = shortcut^[i] n → n ≤ w) ∧
      (∀ l ≤ h, shortcut^[r+1+l] v = shortcut^[I+l] n ∧
        ∀ j ≤ r+l, ∀ w, shortcut^[j] w = shortcut^[I+l] n → n ≤ w) ∧
      (∀ i ≤ I+h, n ≤ shortcut^[i] n) := by
  obtain ⟨n,s,t,z,hB,hn,hs,ht,hm,hd,he,hz,h2,hl,hu⟩ := source_block_exists r h B
  obtain ⟨v,hv,hvn,hvz⟩ := odd_source_of_height (by omega : 0 < r+1) hz hu
  have hpre := source_before_block hd he hl
  have hpost (l : ℕ) (hh : l ≤ h) :
      shortcut^[r+1+l] v = shortcut^[s+t+l] n ∧
        ∀ j ≤ r+l, ∀ w, shortcut^[j] w = shortcut^[s+t+l] n → n ≤ w := by
    have hi : shortcut^[s+t] n = z := by rw [add_comm,iterate_add_apply,he,shortcut_even_run]
    rw [add_comm (s+t) l,iterate_add_apply shortcut l (s+t),hi,
      add_comm (r+1) l,iterate_add_apply shortcut l (r+1),hvz]
    exact ⟨rfl,source_after_block h2 hl hh⟩
  refine ⟨n,s+t,v,hB,hn,hm,hv,hvn,by omega,hpre,hpost,?_⟩
  intro i hi
  by_cases h : i < s+t
  · exact hpre i h 0 (by omega) (by omega) _ rfl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  exact (hpost l (by omega)).2 0 (by omega) _ rfl

end FormalDerivativeCollatz
