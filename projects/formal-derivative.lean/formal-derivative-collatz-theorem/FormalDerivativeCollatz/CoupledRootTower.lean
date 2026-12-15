import FormalDerivativeCollatz.CoupledRootTarget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- All lower eligible budgets at a single target inherit the sharp
formula. The minimizers themselves form one odd chain. -/
theorem root_tower {z E w : ℕ} (hz : 0 < z) (he : 4 ≤ E)
    (hw : 64*z-11 = 3^(E+3)*w) {a : ℕ} (ha : 4 ≤ a) (ha' : a ≤ E) :
    let v := 2^E*w-1
    let u := 2^a*(3^(E-a)*w)-1
    shortcut^[E-a] v = u ∧ oddSteps (E-a) v = E-a ∧
    shortcut^[a+6] u = z ∧ oddSteps (a+6) u = a+3 ∧
      ∀ b s : ℕ, shortcut^[s] b = z → oddSteps s b ≤ a+3 → u ≤ b := by
  have hh : 64*z-11 = 3^(a+3)*(3^(E-a)*w) := by
    rw [← mul_assoc,← pow_add,show a+3+(E-a) = E+3 by omega,hw]
  obtain ⟨_,hp,_,_⟩ := target_root_minimum hz he hw
  obtain ⟨_,hu,hm,hr,hb,_⟩ := target_root_minimum hz ha hh
  have hx : 2^E*w-1+1 = 2^(E-a)*(2^a*w) := by
    rw [hp,← mul_assoc,← pow_add,Nat.sub_add_cancel ha']
  obtain ⟨ht,ho⟩ := shifted_odd_run (E-a) hx
  rw [mul_left_comm,← hu] at ht
  exact ⟨Nat.add_right_cancel ht,ho,hm,hr,fun _ _ h h' => (hb _ _ h h').1⟩

theorem root_target_arbitrarily_large (E B : ℕ) :
    ∃ z w : ℕ, B < z ∧ 64*z-11 = 3^(E+3)*w := by
  obtain ⟨q,hq,_,d,hd⟩ := source_congruence (E+3) 6 11 (64*B)
  rw [show (2:ℕ)^6 = 64 by decide] at hd
  have hh := Nat.le_mul_of_pos_left q (by positivity : 0 < 3^(E+3))
  exact ⟨d,q,by omega,by omega⟩

end FormalDerivativeCollatz.Coupling
