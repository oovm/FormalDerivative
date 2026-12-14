import FormalDerivativeCollatz.PositiveError

/-! Across an adjacent pair, two consecutive levels can have a fixed
left endpoint and the same explicit evolving right endpoint. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem paired_prefix_endpoints {y : ℕ} (hy : y%3 ≠ 0) (r : ℕ) :
    ∃ K w H : ℕ, 0 < w ∧ ∀ l : ℕ, ∀ i ≤ 1,
      let m := H+2*3^r*l
      let j := m+K+(r+i)
      let n := dyadicPrefix ((y:ℝ)/↑(3^(r+1):ℕ)) j
      shortcut^[j] n = y ∧ oddSteps j n = r+1 ∧
      shortcut^[j] (n+1) = shortcut^[m] w + 3^oddSteps m w*y ∧
      oddSteps j (n+1) = r+1+oddSteps m w := by
  obtain ⟨K,w,hw,h⟩ := positive_error_orbit (r+1) (by decide : 0 < 1)
  obtain ⟨A,hA,hdiv⟩ := ternary_return_progression hy r
  let p := 2*3^r
  let H := A+p*K-K
  have hk : K ≤ p*K := Nat.le_mul_of_pos_left _ (by unfold p; positivity)
  refine ⟨K,w,H,hw,fun l i hi => ?_⟩
  let m := H+p*l
  let j := m+K+(r+i)
  let n := dyadicPrefix ((y:ℝ)/↑(3^(r+1):ℕ)) j
  have he : m+K = A+2*3^r*(K+l) := by
    change H+p*l+K = A+p*(K+l)
    rw [mul_add]
    unfold H
    omega
  obtain ⟨t,ht⟩ := hdiv (K+l)
  rw [← he] at ht
  have hb : 2^(r+i) ≤ 3^(r+1) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r+i ≤ r+1)).trans
      (Nat.pow_le_pow_left (by decide) _)
  have hf : 2^j*y+2^(r+i) = 3^(r+1)*(2^(r+i)*t) := by
    unfold j
    rw [pow_add 2 (m+K),mul_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,ht]
    ring
  have hn : n+1 = 2^(r+i)*t := by
    unfold n
    rw [prefix_nat_fraction]
    have hd : 0 < 3^(r+1) := by positivity
    have hl := Nat.mod_lt (2^j*y) hd
    have hs := Nat.mod_add_div (2^j*y) (3^(r+1))
    have hu : 0 < 2^(r+i) := by positivity
    have hm : 2^(r+i)*t < 2^j*y/3^(r+1)+2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 3^(r+1))
      rw [mul_add]
      omega
    have hp : 2^j*y/3^(r+1) < 2^(r+i)*t := by
      apply Nat.lt_of_mul_lt_mul_left (a := 3^(r+1))
      omega
    omega
  have hj : r+2 ≤ j := by unfold j; omega
  have ht' : shortcut^[j] n = y ∧ oddSteps j n = r+1 := by
    apply exact_shortcut_of_complement hj
    rw [hn]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact Or.inr hf
    · exact Or.inl hf
  refine ⟨ht'.1,ht'.2,?_⟩
  change shortcut^[m+K+(r+i)] (n+1) = shortcut^[m] w + 3^oddSteps m w*y ∧
    oddSteps (m+K+(r+i)) (n+1) = r+1+oddSteps m w
  rw [hn,iterate_add_apply,shortcut_even_run,add_comm (m+K),oddSteps_concat _ (r+i) (m+K),
    oddSteps_even_run,zero_add,shortcut_even_run]
  exact h m y t ht.symm

end FormalDerivativeCollatz
