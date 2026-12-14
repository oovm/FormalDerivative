import FormalDerivativeCollatz.TreeThreshold

/-! In the coordinate x+1 a run of q unit exponents is multiplication by
(3/2)^q. Solving one congruence for the unused bits then forces a drop.
The leading bits remain available for placing a whole inverse tree. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem short_inverse (a : ℕ) (ha : Odd a) (k : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ≤ 2^k ∧ ∃ u : ℕ, a*v = 1 + 2^k*u := by
  induction k with
  | zero =>
    have := Nat.odd_iff.mp ha
    exact ⟨1,by decide,by decide,a-1,by simp; omega⟩
  | succ k ih =>
    obtain ⟨v,hv,hb,u,he⟩ := ih
    rw [pow_succ]
    by_cases hu : u%2 = 0
    · exact ⟨v,hv,by omega,u/2,by rw [he,mul_assoc,show 2*(u/2) = u by omega]⟩
    · have := Nat.odd_iff.mp ha
      refine ⟨v+2^k,by omega,by omega,(u+a)/2,?_⟩
      rw [mul_add,he,mul_assoc,show 2*((u+a)/2) = u+a by omega]
      ring

private theorem quarter_room {q : ℕ} (hq : 256 ≤ q) : q ≤ 2^(q/4) := by
  have aux (k : ℕ) (hk : 6 ≤ k) : 4*k+3 ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  exact le_trans (by omega : q ≤ 4*(q/4)+3) (aux _ (by omega))

theorem delayed_tree_seed {q r : ℕ} (hq : 256 ≤ q) (hr : 0 < r) :
    ∃ y u w : ℕ, y%3 ≠ 0 ∧ 3^r*2^(3*q) < y ∧
      q*(y+1) ≤ (q+1)*(3^r*2^(3*q)) ∧
      y+1 = 2^(q+1)*u ∧ 3^(q+1)*u = 1 + 2^(2*q-q/4-1)*w := by
  let L := 2*q-q/4-1
  obtain ⟨v,hv,hb,t,he⟩ := short_inverse (3^(q+1)*3) ((show Odd (3:ℕ) by decide).pow.mul (by decide)) L
  let A := 3^r*2^(3*q)
  let D := 2^(q+1)*(3*v)
  have hd : 2 ≤ D := by
    unfold D
    exact (show 2 ≤ 2^(q+1) by rw [pow_succ]; have := Nat.two_pow_pos q; omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hA : 3 ∣ A := dvd_mul_of_dvd_left (dvd_pow_self _ hr.ne') _
  have hD : 3 ∣ D := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hs : q*D ≤ A := calc
    _ = 3*(2^(q+1)*(q*v)) := by unfold D; ring
    _ ≤ 3^r*(2^(q+1)*(2^(q/4)*2^L)) := Nat.mul_le_mul
      (by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hr)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (quarter_room hq) hb))
    _ = A := by rw [← pow_add,← pow_add,show q+1+(q/4+L) = 3*q by unfold L; omega]
  have hsum : A+D-1+1 = A+D := by omega
  refine ⟨A+D-1,3^r*2^(2*q-1)+3*v,3^(q+1)*3^r*2^(q/4)+t,by omega,by omega,?_,?_,?_⟩
  · rw [hsum,mul_add,add_mul,one_mul]
    exact Nat.add_le_add_left hs _
  · rw [hsum,mul_add]
    congr 1
    unfold A
    rw [mul_left_comm,← pow_add,show q+1+(2*q-1) = 3*q by omega]
  · change _ = 1 + 2^L * _
    rw [mul_add,← mul_assoc (3^(q+1)) 3 v,he,mul_add (2^L)]
    have hh : 2^(2*q-1) = 2^L*2^(q/4) := by
      rw [← pow_add,show L+q/4 = 2*q-1 by unfold L; omega]
    rw [hh]
    ring

theorem delayed_tree_run {q y u w : ℕ}
    (hy : y+1 = 2^(q+1)*u) (hw : 3^(q+1)*u = 1 + 2^(2*q-q/4-1)*w) :
    (∀ j ≤ 2*q, y ≤ ordinary^[j] y) ∧
    (∀ i < q, Odd (ordinary^[2*i] y) ∧ ordinary^[2*i] y < ordinary^[2*(i+1)] y) ∧
    ordinary^[2*q+1+(2*q-q/4-1+1)] y = w := by
  have run (i : ℕ) (hi : i ≤ q) :
      ordinary^[2*i] y + 1 = 2^(q-i+1)*(3^i*u) ∧
      y ≤ ordinary^[2*i] y ∧ Odd (ordinary^[2*i] y) := by
    induction i with
    | zero =>
      have h2 := hy
      rw [pow_succ',mul_assoc] at h2
      exact ⟨by simpa using hy,by simp,by simp only [mul_zero,iterate_zero_apply,Nat.odd_iff]; omega⟩
    | succ i ih =>
      obtain ⟨he,hl,ho⟩ := ih (by omega)
      have hf : ordinary^[2*(i+1)] y = (3*ordinary^[2*i] y+1)/2 := by
        rw [show 2*(i+1) = 2*i+1+1 by omega,iterate_succ_apply',iterate_succ_apply',
          show ordinary (ordinary^[2*i] y) = 3*ordinary^[2*i] y+1 by simp [ordinary,Nat.odd_iff.mp ho]]
        simp only [ordinary,ite_eq_left (show (3*ordinary^[2*i] y+1)%2 = 0 by
          have := Nat.odd_iff.mp ho; omega)]
      have hp : ordinary^[2*(i+1)] y + 1 = 2^(q-(i+1)+1)*(3^(i+1)*u) := by
        rw [pow_succ',mul_assoc] at he
        rw [show q-(i+1)+1 = q-i by omega,pow_succ' 3,mul_assoc 3,mul_left_comm _ 3]
        have := Nat.odd_iff.mp ho
        omega
      refine ⟨hp,by omega,?_⟩
      rw [pow_succ',mul_assoc] at hp
      exact Nat.odd_iff.mpr (by omega)
  have mid (i : ℕ) (hi : i ≤ q) :
      ordinary^[2*i+1] y = 3*ordinary^[2*i] y+1 := by
    rw [iterate_succ_apply']
    simp [ordinary,Nat.odd_iff.mp (run i hi).2.2]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hl := (run (j/2) (by omega)).2.1
    rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with h|h
    · exact h.symm ▸ hl
    · exact le_trans (by omega : y ≤ 3*ordinary^[2*(j/2)] y+1) ((mid _ (by omega)).symm.trans
        (congrArg (fun i => ordinary^[i] y) h.symm)).le
  · intro i hi
    obtain ⟨he,_,ho⟩ := run i hi.le
    have hh := (run (i+1) hi).1
    rw [pow_succ',mul_assoc] at he
    rw [show q-(i+1)+1 = q-i by omega,pow_succ' 3,mul_assoc 3,mul_left_comm _ 3] at hh
    exact ⟨ho,by omega⟩
  · have he := (run q le_rfl).1
    rw [Nat.sub_self,zero_add,pow_one] at he
    rw [pow_succ',mul_assoc] at hw
    rw [add_comm,iterate_add_apply,mid q le_rfl,
      show 3*ordinary^[2*q] y+1 = 2^(2*q-q/4-1+1)*w by rw [pow_succ',mul_assoc]; omega,
      ordinary_even_run]

end FormalDerivativeCollatz
