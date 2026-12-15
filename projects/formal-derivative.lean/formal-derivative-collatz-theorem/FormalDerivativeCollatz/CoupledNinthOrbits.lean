import FormalDerivativeCollatz.CoupledNinthBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def ninthLeft (j : ℕ) := 2^(2*j-1)*3-1

theorem ninth_orbits {j : ℕ} (hj : 0 < j) :
    let A := 2*j-1
    let u := ninthLeft j
    u+1 = 2^A*3 ∧ shortcut^[A] (u+1) = 3 ∧ shortcut^[A] u = 8*ninthSum j ∧
    shortcut^[A+3] u = ninthSum j ∧ FineFirst (u+1) (A+5) ∧ oddSteps (A+5) (u+1) = 2 := by
  intro A u
  have hu : u+1 = 2^A*3 := Nat.sub_add_cancel (show 0 < (2:ℕ)^A*3 by positivity)
  have ht : shortcut^[A] u = 8*ninthSum j := by
    have he := (shifted_odd_run A hu).1
    rw [← pow_succ,show A+1 = 2*j by unfold A; omega,pow_mul,
      show (3:ℕ)^2 = 9 by decide,← ninthSum_eq] at he
    omega
  have hr : shortcut^[A] (u+1) = 3 := by rw [hu,shortcut_even_run]
  have he : ordinary^[A+4] (u+1) = 2^3 := by
    rw [hu,add_comm,iterate_add_apply,ordinary_even_run]
    rfl
  have ho : ordinaryOdds (A+4) (u+1) = 2 := by
    rw [hu,ordinaryOdds_concat,ordinary_even_run,even_run_count,zero_add]
    decide +kernel
  have hh := first_via_power (by decide : 3 ≤ 3) (by omega : 2 ≤ A+4) he ho
  rw [show A+4+3-2 = A+5 by omega] at hh
  refine ⟨hu,hr,ht,?_,hh⟩
  rw [add_comm,iterate_add_apply,ht]
  exact shortcut_even_run 3 _

theorem ninth_block_orbits {b : ℕ} (hb : 0 < b) (m : ℕ) :
    Bijective (fun i : Fin (2^m) =>
      inputWord m (shortcut^[2*(b+i.val)-1+3] (ninthLeft (b+i.val)))) := by
  have he (i : Fin (2^m)) := (ninth_orbits (show 0 < b+i.val by omega)).2.2.2.1
  simp_rw [he]
  exact ninth_word_block m b

end FormalDerivativeCollatz.Coupling
