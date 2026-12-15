import FormalDerivativeCollatz.CoupledTwoEven

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem consecutive_failure (d : ℕ) :
    let n := 15+2^6*d
    let v := 13+2^1*(27*d)
    0 < v ∧ v < n ∧ (∀ j ≤ 6, n ≤ shortcut^[j] n) ∧
      oddSteps 6 n = 4 ∧ oddSteps 1 v = 1 ∧ shortcut^[6] n = shortcut^[1] v := by
  intro n v
  have h : ∀ j : Fin 7, 15 ≤ shortcut^[j.val] 15 ∧ 2^j.val ≤ 3^oddSteps j.val 15 := by
    decide +kernel
  refine ⟨by unfold v; positivity,by unfold n v; norm_num; omega,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨ha,hb⟩ := h ⟨j,by omega⟩
    unfold n
    rw [(row_prefix_shift 15 d 6 j hj).2]
    apply Nat.add_le_add ha
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2^j ≤ 3^oddSteps j 15 from hb))
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj]
  · unfold n; rw [(shortcut_lift _ _ _).1]; rfl
  · unfold v; rw [(shortcut_lift _ _ _).1]; rfl
  · unfold n v
    rw [(shortcut_lift _ _ _).2,(shortcut_lift _ _ _).2]
    change 20+3^4*d = 20+3^1*(27*d)
    ring

theorem separated_arbitrary_order (M B : ℕ) :
    ∃ n v : ℕ, B < n ∧ 3^M ∣ n ∧ 0 < v ∧ v < n ∧ 4*v = n+1 ∧ separatedPrefix n 37 ∧
      oddSteps 37 n = 24 ∧ oddSteps 35 v = 24 ∧ shortcut^[37] n = shortcut^[35] v := by
  have hc := ((by decide : Nat.Coprime 2 3).pow_left 37).pow_right M
  let z := (Nat.chineseRemainder hc 76570065915 0).val
  have hz : z ≡ 76570065915 [MOD 2^37] := (Nat.chineseRemainder hc _ _).prop.1
  have ht : z ≡ 0 [MOD 3^M] := (Nat.chineseRemainder hc _ _).prop.2
  let n := z+2^37*3^M*(B+1)
  have ha : n ≡ 76570065915 [MOD 2^37] := by
    unfold n
    rw [mul_assoc,Nat.ModEq,Nat.add_mul_mod_self_left]
    exact hz
  have h₁ : B < n := by
    have := Nat.le_mul_of_pos_left (B+1) (by positivity : 0 < 2^37*3^M)
    unfold n
    omega
  have h₂ : 3^M ∣ n := dvd_add (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using ht))
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h₃ : 76570065915 ≤ n := by
    have := Nat.mod_le n (2^37)
    rw [show n % 2^37 = 76570065915 from ha.trans (by decide : 76570065915 ≡ 76570065915 [MOD 2^37])] at this
    exact this
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' h₃).mp ha.symm
  have he : n = separatedMain d := by unfold separatedMain; omega
  refine ⟨n,separatedSource d,h₁,h₂,?_⟩
  rw [he]
  exact separated_family d

end FormalDerivativeCollatz.Coupling
