import FormalDerivativeCollatz.CoupledBandUnit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- If a positive closed orbit stays in a single factor-three interval,
    its minimum is one. The return time need not be primitive. -/
theorem band_return_hits {x b n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (he : shortcut^[n] x = x)
    (hh : ∀ i < n, b ≤ shortcut^[i] x ∧ shortcut^[i] x ≤ 3*b) :
    ∃ i < n, shortcut^[i] x = 1 := by
  let F := (range n).image (fun i => shortcut^[i] x)
  have mem (z : ℕ) : z ∈ F ↔ ∃ i < n, shortcut^[i] x = z := by
    simp [F]
  have hf : F.Nonempty := ⟨x,(mem x).mpr ⟨0,hn,rfl⟩⟩
  have hm := F.min'_mem hf
  have hM := F.max'_mem hf
  obtain ⟨u,hu,eu⟩ := (mem _).mp hm
  obtain ⟨v,hv,ev⟩ := (mem _).mp hM
  have hp : 0 < F.min' hf := eu ▸ shortcut_pos_iterate hx u
  have hnarrow : F.max' hf ≤ 3*F.min' hf := by
    rw [← ev,← eu]
    exact (hh v hv).2.trans (Nat.mul_le_mul_left _ (hh u hu).1)
  have hb : TernaryBand (fun z => z ∈ F) (F.min' hf) (F.max' hf) := by
    refine ⟨hp,hm,hM,fun z hz => ⟨F.min'_le z hz,F.le_max' z hz⟩,hnarrow,?_,?_⟩
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := (mem _).mp hz
      rw [← iterate_succ_apply' shortcut]
      by_cases hj' : j+1 < n
      · exact (mem _).mpr ⟨j+1,hj',rfl⟩
      rw [show j.succ = n by omega,he]
      exact (mem _).mpr ⟨0,hn,rfl⟩
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := (mem _).mp hz
      cases j with
      | zero =>
        refine ⟨shortcut^[n-1] x,(mem _).mpr ⟨n-1,by omega,rfl⟩,?_⟩
        rw [← iterate_succ_apply' shortcut,show (n-1).succ = n by omega,he,iterate_zero_apply]
      | succ j =>
        exact ⟨shortcut^[j] x,(mem _).mpr ⟨j,by omega,rfl⟩,(iterate_succ_apply' _ _ _).symm⟩
  exact ⟨u,hu,eu.trans (band_unit hb).1⟩

/-- At a positive integer the first ternary digit predicts parity
    correctly exactly when the next value has the same ternary length. -/
theorem band_lead_correct {x b : ℕ} (hlo : b ≤ x) (hhi : x < 3*b) :
    (x%2 = if x < 2*b then 1 else 0) ↔ b ≤ shortcut x ∧ shortcut x < 3*b := by
  have ht := twice_shortcut x
  rcases Nat.mod_two_eq_zero_or_one x with he|he <;>
    rw [he] at ht <;> norm_num at ht <;> split <;> omega

/-- The signed up/down imbalance is one step of an exact height
    coboundary. -/
theorem band_lead_balance {x : ℕ} (hx : 0 < x) :
    Nat.log 3 (shortcut x) + (if x < 2*3^Nat.log 3 x then 1 else 0) =
      Nat.log 3 x + x%2 := by
  have lo := Nat.pow_log_le_self 3 hx.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) x
  have hy := shortcut_pos hx
  have ly := Nat.pow_log_le_self 3 hy.ne'
  have uy := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (shortcut x)
  rw [pow_succ] at hi uy
  have ht := twice_shortcut x
  have hlog (i j : ℕ) (heq : 3^i < (3:ℕ)^j*3) : i ≤ j := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show j+1 ≤ i by omega)
    rw [pow_succ] at hh
    omega
  split
  · rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [h] at ht ⊢
      norm_num at ht
      have h₁ := hlog (Nat.log 3 (shortcut x)+1) (Nat.log 3 x) (by rw [pow_succ]; omega)
      have h₂ := hlog (Nat.log 3 x) (Nat.log 3 (shortcut x)+1) (by rw [pow_succ]; omega)
      omega
    · rw [h] at ht ⊢
      norm_num at ht
      have h₁ := hlog (Nat.log 3 (shortcut x)) (Nat.log 3 x) (by omega)
      have h₂ := hlog (Nat.log 3 x) (Nat.log 3 (shortcut x)) (by omega)
      omega
  · rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [h] at ht ⊢
      norm_num at ht
      have h₁ := hlog (Nat.log 3 (shortcut x)) (Nat.log 3 x) (by omega)
      have h₂ := hlog (Nat.log 3 x) (Nat.log 3 (shortcut x)) (by omega)
      omega
    · rw [h] at ht ⊢
      norm_num at ht
      have h₁ := hlog (Nat.log 3 (shortcut x)) (Nat.log 3 x+1) (by rw [pow_succ]; omega)
      have h₂ := hlog (Nat.log 3 x+1) (Nat.log 3 (shortcut x)) (by rw [pow_succ]; omega)
      omega

end FormalDerivativeCollatz.Coupling
