import FormalDerivativeCollatz.CoupledPeakMixed

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Strip the A initial divisions by two before reading the integer offset. -/
theorem WordPoint.offset {A h q m u : ℕ} {f : Fin m → Fin 2}
    (hu : WordPoint A h q m f u) :
    ∃ w e : ℕ, 0 < w ∧ u+1 = 2^A*w ∧ inputWord m (3^A*w-1) = f ∧
      fineOffset (A+7*q+h) (u+1) = 2^A*e ∧
      3^q*w+e = 2^(7*q+h) ∧ e ≤ 2^(7*q) := by
  obtain ⟨w,hw,_,hp,hl,_,_⟩ := hu.branch
  let e := 2^(7*q+h)-3^q*w
  have hf := fine_affine (A+7*q+h) (u+1)
  rw [hu.first.1,hu.odds,mul_one] at hf
  have ha : 2^A*2^(7*q+h) = 2^A*(3^q*w)+fineOffset (A+7*q+h) (u+1) := by
    rw [← pow_add,← add_assoc,hf,hw,mul_left_comm (3^q)]
  have hb : 3^q*w ≤ 2^(7*q+h) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos A)
    omega
  have he : 3^q*w+e = 2^(7*q+h) := Nat.add_sub_of_le hb
  refine ⟨w,e,hp,hw,?_,?_,he,?_⟩
  · rw [← (shifted_odd_run A hw).1,Nat.add_sub_cancel,hu.word]
  · rw [← he,mul_add] at ha
    exact (Nat.add_left_cancel ha).symm
  · rw [pow_add] at he
    rw [Nat.mul_sub,Nat.mul_one] at hl
    have hc := Nat.sub_le_iff_le_add.mp (hl.trans (Nat.mul_le_mul_left _ (Nat.sub_le w 1)))
    exact Nat.le_of_add_le_add_left (he.le.trans hc)

theorem offset_residue_iff {m t q x y e g : ℕ}
    (hx : 3^q*x+e = 2^t) (hy : 3^q*y+g = 2^t) :
    e ≡ g [MOD 2^m] ↔ x ≡ y [MOD 2^m] := by
  have he : 3^q*x+e ≡ 3^q*y+g [MOD 2^m] := by rw [hx,hy]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left m).pow_right q)
      (Nat.ModEq.add_right_cancel' _ (he.trans (h.symm.add_left _)))
  · intro h
    exact Nat.ModEq.add_left_cancel' _ (he.trans ((h.mul_left _).symm.add_right _))

theorem WordPoint.offset_iff {A h q m u v : ℕ} {f g : Fin m → Fin 2}
    (hu : WordPoint A h q m f u) (hv : WordPoint A h q m g v) :
    fineOffset (A+7*q+h) (u+1) / 2^A ≡ fineOffset (A+7*q+h) (v+1) / 2^A [MOD 2^m] ↔
      f = g := by
  obtain ⟨x,e,hx,_,hf,he,ha,_⟩ := hu.offset
  obtain ⟨y,b,hy,_,hg,hb,hc,_⟩ := hv.offset
  rw [he,hb,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),offset_residue_iff ha hc,
    ← inputWord_eq_iff,← word_prefix_iff hx hy A,hf,hg]

end FormalDerivativeCollatz.Coupling
