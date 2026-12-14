import FormalDerivativeCollatz.RationalSpectrum

/-! Compare two real orbit words on the same clock. Clearing both
input derivatives gives a nonzero integer at every step before merger. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

def crossDistance (j n m : ℕ) : ℕ :=
  Nat.dist (3^oddSteps j m * shortcut^[j] n) (3^oddSteps j n * shortcut^[j] m)

theorem crossDistance_pos {j n m : ℕ} (h : shortcut^[j] n ≠ shortcut^[j] m) :
    0 < crossDistance j n m := by
  apply Nat.dist_pos_of_ne
  intro he
  by_cases hn : 0 < oddSteps j n
  · exact h (triadic_zero_discrepancy (shortcut_unit_of_odd_step hn) he).1.symm
  by_cases hm : 0 < oddSteps j m
  · exact h (triadic_zero_discrepancy (shortcut_unit_of_odd_step hm) he.symm).1
  simp only [show oddSteps j n = 0 by omega,show oddSteps j m = 0 by omega,
    pow_zero,one_mul] at he
  exact h he

private theorem compare_cross {a b u v d : ℕ}
    (hd : 0 < Nat.dist u v) (ha : a ≤ d) (hb : b ≤ d)
    (w : ℕ) (hw : w ≤ d) :
    Nat.dist (w*u+a) (w*v+b) ≤ 3*d*Nat.dist u v := by
  have h₁ := Nat.dist.triangle_inequality (w*u+a) (w*u) (w*v+b)
  have h₂ := Nat.dist.triangle_inequality (w*u) (w*v) (w*v+b)
  have h₃ := Nat.mul_le_mul_right (Nat.dist u v) hw
  have h₄ := Nat.le_mul_of_pos_right d hd
  rw [Nat.dist_mul_left] at h₂
  rw [mul_assoc]
  unfold Nat.dist at *
  omega

theorem crossDistance_step {j n m : ℕ} (h : shortcut^[j] n ≠ shortcut^[j] m) :
    let R := oddSteps j n + oddSteps j m
    let S := oddSteps (j+1) n + oddSteps (j+1) m
    2 * crossDistance (j+1) n m ≤ 3^(S*(S+1)-R*(R+1)) * crossDistance j n m := by
  let u := shortcut^[j] n
  let v := shortcut^[j] m
  let s := oddSteps j n
  let t := oddSteps j m
  let R := s+t
  let S := s+u%2+(t+v%2)
  have he : 2*crossDistance (j+1) n m =
      Nat.dist (3^(u%2+v%2)*(3^t*u)+3^(t+v%2)*(u%2))
        (3^(u%2+v%2)*(3^s*v)+3^(s+u%2)*(v%2)) := by
    rw [crossDistance,← Nat.dist_mul_left,oddSteps_succ,oddSteps_succ,
      iterate_succ_apply',iterate_succ_apply',mul_left_comm 2 _ (shortcut _),mul_left_comm 2 _ (shortcut _),
      twice_shortcut,twice_shortcut]
    unfold u v s t
    simp only [pow_add]
    congr 1 <;> ring
  change 2*crossDistance (j+1) n m ≤ 3^(S*(S+1)-R*(R+1))*crossDistance j n m
  rw [he]
  by_cases hh : u%2+v%2 = 0
  · have hr : S = R := by unfold S R; omega
    rw [hr,Nat.sub_self,hh,show u%2 = 0 by omega,show v%2 = 0 by omega]
    simp [crossDistance,s,t,u,v]
  have hr : R+1 ≤ S := by unfold S R; omega
  have h₁ : 3^(t+v%2)*(u%2) ≤ 3^S :=
    (mul_le_of_le_one_right (by positivity) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by unfold S; omega))
  have h₂ : 3^(s+u%2)*(v%2) ≤ 3^S :=
    (mul_le_of_le_one_right (by positivity) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by unfold S; omega))
  have hw : 3^(u%2+v%2) ≤ 3^S := Nat.pow_le_pow_right (by decide) (by unfold S; omega)
  have hle : S+1 ≤ S*(S+1)-R*(R+1) := by
    have hm := Nat.mul_le_mul (show R+1 ≤ S by omega) (show R+1 ≤ S by omega)
    have hp : R*(R+1)+(S+1) ≤ S*(S+1) := by nlinarith
    omega
  refine (compare_cross (crossDistance_pos h) h₁ h₂ _ hw).trans ?_
  rw [← pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)

theorem crossDistance_bound {j n m : ℕ} (h : shortcut^[j] n ≠ shortcut^[j] m) :
    let R := oddSteps j n + oddSteps j m
    2^j * crossDistance j n m ≤ 3^(R*(R+1)) * Nat.dist n m := by
  induction j with
  | zero => simp [crossDistance,oddSteps]
  | succ j ih =>
    have hn : shortcut^[j] n ≠ shortcut^[j] m := by
      intro he
      apply h
      rw [iterate_succ_apply',iterate_succ_apply',he]
    let R := oddSteps j n + oddSteps j m
    let S := oddSteps (j+1) n + oddSteps (j+1) m
    have hrs : R ≤ S := by unfold R S; rw [oddSteps_succ,oddSteps_succ]; omega
    have hl := Nat.mul_le_mul hrs (Nat.succ_le_succ hrs)
    calc
      _ = 2^j*(2*crossDistance (j+1) n m) := by rw [pow_succ,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (crossDistance_step hn)
      _ = 3^(S*(S+1)-R*(R+1)) * (2^j*crossDistance j n m) := mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hn)
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hl]

theorem distinct_endpoints_cost {j n m : ℕ} (h : shortcut^[j] n ≠ shortcut^[j] m) :
    let R := oddSteps j n + oddSteps j m
    2^j ≤ 3^(R*(R+1)) * Nat.dist n m :=
  (Nat.le_mul_of_pos_right _ (crossDistance_pos h)).trans (crossDistance_bound h)

theorem adjacent_merge_of_few_odd {j n : ℕ}
    (h : let R := oddSteps j n + oddSteps j (n+1)
         3^(R*(R+1)) < 2^j) : shortcut^[j] n = shortcut^[j] (n+1) := by
  by_contra hn
  have ht := distinct_endpoints_cost hn
  dsimp only at ht h
  rw [show Nat.dist n (n+1) = 1 by unfold Nat.dist; omega,mul_one] at ht
  exact h.not_ge ht

end FormalDerivativeCollatz
