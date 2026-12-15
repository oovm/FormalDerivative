import FormalDerivativeCollatz.CoupledMixedBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem mixed_source_cost {n t v s M : ℕ} (h₃ : 3^M ∣ n) (h₂ : 2^t ∣ n+1)
    (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n) :
    t+M < oddSteps s v ∧ t+M < s := by
  have ho := odd_shift_prefix h₂ (le_refl t)
  have hts : t < s := by
    by_contra! h
    exact hv.not_ge (exclude_shallow_source ho.symm.le h he)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hts.le
  have ht : t+M < oddSteps (t+k) v := by
    by_contra! hr
    have hd : 3^oddSteps (t+k) v ∣ 3^t*n := by
      refine (pow_dvd_pow 3 hr).trans ?_
      rw [pow_add]
      exact mul_dvd_mul (dvd_refl _) h₃
    obtain ⟨c,hc⟩ := hd
    exact mixed_block_rigid hv ho he hc
  have hh (j : ℕ) : oddSteps j v ≤ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [oddSteps_succ]; omega
  exact ⟨ht,ht.trans_le (hh _)⟩

theorem mixed_source_family (L M : ℕ) (hl : 0 < L) :
    ∃ n : ℕ, 0 < n ∧ n < 2^L*3^M ∧ 2^L ∣ n+1 ∧ 3^M ∣ n ∧
      ∀ t ≤ L, ∀ v < n, ∀ s : ℕ, shortcut^[s] v = shortcut^[t] n →
        t+M < oddSteps s v ∧ t+M < s := by
  have hc := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right M
  let n := (Nat.chineseRemainder hc (2^L-1) 0).val
  have h₁ : n ≡ 2^L-1 [MOD 2^L] := (Nat.chineseRemainder hc _ _).prop.1
  have h₂ : n ≡ 0 [MOD 3^M] := (Nat.chineseRemainder hc _ _).prop.2
  have h₃ : n < 2^L*3^M := Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity)
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
  rw [pow_zero] at hp
  have hd : 2^L ∣ n+1 := by
    have ha := h₁.add_right 1
    rw [Nat.sub_add_cancel (by omega),Nat.ModEq,Nat.mod_self] at ha
    exact Nat.dvd_of_mod_eq_zero ha
  have hn : 0 < n := by have := Nat.le_of_dvd (by omega : 0 < n+1) hd; omega
  have hM : 3^M ∣ n := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h₂)
  exact ⟨n,hn,h₃,hd,hM,fun _ ht _ hv _ he =>
    mixed_source_cost hM ((pow_dvd_pow 2 ht).trans hd) hv he⟩

end FormalDerivativeCollatz.Coupling
