import FormalDerivativeCollatz.UnitRelay
import FormalDerivativeCollatz.FirstMissingLevel

/-! The target may be even. Two inverse choices have the same clock, so
the endpoint separates the children of different targets at every depth. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem relay_of_exponent {y x a : ℕ} (ho : x%2 = 1) (hu : x%3 ≠ 0)
    (ha : 2 ≤ a) (hb : a ≤ 7) (he : 2^a*y = 3*x+1) :
    UnitRelay 7 1 y (2^(7-a)*x) := by
  have hsum : 7-a+a = 7 := by omega
  have hw : 2^7*y = 3*(2^(7-a)*x)+2^(7-a) := by
    calc
      _ = 2^(7-a)*(2^a*y) := by rw [← mul_assoc,← pow_add,hsum]
      _ = _ := by rw [he]; ring
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7-a ≤ 5 by omega)
  have he' : ordinary x = 2^a*y := by simp [ordinary,ho,he]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hu (Nat.mod_eq_zero_of_dvd h)
  · rw [mul_one,pow_one,Nat.mul_sub,Nat.mul_one]
    omega
  · rw [mul_one,pow_one,hw]
    exact Nat.le_add_right _ _
  · rw [show (7+1)*1 = a+1+(7-a) by omega,iterate_add_apply,ordinary_even_run,
      iterate_succ_apply,he',ordinary_even_run]
  · rw [show (7+1)*1 = 7-a+(1+a) by omega,ordinaryOdds_concat,even_run_count,
      ordinary_even_run,ordinaryOdds_concat,iterate_one,he',even_run_count]
    simp [ordinaryOdds,ho]

theorem two_unit_relays {y : ℕ} (hu : y%3 ≠ 0) :
    ∃ z w : ℕ, UnitRelay 7 1 y z ∧ UnitRelay 7 1 y w ∧ z ≠ w := by
  have hm : y%9 = 1 ∨ y%9 = 2 ∨ y%9 = 4 ∨ y%9 = 5 ∨ y%9 = 7 ∨ y%9 = 8 := by omega
  have aux {x z a b : ℕ} (hx : x%2 = 1) (hx' : x%3 ≠ 0)
      (ha : 2 ≤ a) (ha' : a ≤ 7) (ex : 2^a*y = 3*x+1)
      (hz : z%2 = 1) (hz' : z%3 ≠ 0) (hb : 2 ≤ b) (hb' : b ≤ 7)
      (ez : 2^b*y = 3*z+1) (hne : x ≠ z) :
      ∃ z w : ℕ, UnitRelay 7 1 y z ∧ UnitRelay 7 1 y w ∧ z ≠ w :=
    ⟨_,_,relay_of_exponent hx hx' ha ha' ex,relay_of_exponent hz hz' hb hb' ez,
      fun h => hne (odd_successor_unique (Nat.odd_iff.mpr hx) (Nat.odd_iff.mpr hz) h)⟩
  rcases hm with hm|hm|hm|hm|hm|hm
  · apply aux (x := (4*y-1)/3) (z := (16*y-1)/3) (a := 2) (b := 4) <;> omega
  · apply aux (x := (8*y-1)/3) (z := (128*y-1)/3) (a := 3) (b := 7) <;> omega
  · apply aux (x := (4*y-1)/3) (z := (64*y-1)/3) (a := 2) (b := 6) <;> omega
  · apply aux (x := (8*y-1)/3) (z := (32*y-1)/3) (a := 3) (b := 5) <;> omega
  · apply aux (x := (16*y-1)/3) (z := (64*y-1)/3) (a := 4) (b := 6) <;> omega
  · apply aux (x := (32*y-1)/3) (z := (128*y-1)/3) (a := 5) (b := 7) <;> omega

theorem UnitRelay.next_seven {t y z w : ℕ} (h : UnitRelay 7 t y z)
    (g : UnitRelay 7 1 z w) : UnitRelay 7 (t+1) y w := by
  have hl := g.lower
  have hu := g.upper
  simp only [mul_one,pow_one] at hl hu
  refine ⟨g.unit,?_,?_,?_,?_⟩
  · calc
      _ = 2^7*(2^(7*t)*(y-1)) := by rw [Nat.mul_succ,add_comm (7*t),pow_add,mul_assoc]
      _ ≤ 2^7*(3^t*(z-1)) := Nat.mul_le_mul_left _ h.lower
      _ = 3^t*(2^7*(z-1)) := by ac_rfl
      _ ≤ 3^t*(3*(w-1)) := Nat.mul_le_mul_left _ hl
      _ = _ := by rw [pow_succ,mul_assoc]
  · calc
      _ = 3^t*(3*w) := by rw [pow_succ,mul_assoc]
      _ ≤ 3^t*(2^7*z) := Nat.mul_le_mul_left _ hu
      _ = 2^7*(3^t*z) := by ac_rfl
      _ ≤ 2^7*(2^(7*t)*y) := Nat.mul_le_mul_left _ h.upper
      _ = _ := by rw [Nat.mul_succ,add_comm (7*t),pow_add,mul_assoc]
  · rw [mul_add,iterate_add_apply,g.endpoint,h.endpoint]
  · rw [mul_add,add_comm,ordinaryOdds_concat,g.endpoint,g.count,h.count,add_comm]

theorem binary_unit_relays {y : ℕ} (hu : y%3 ≠ 0) (t : ℕ) :
    ∃ s : Finset ℕ, s.card = 2^t ∧ ∀ z ∈ s, UnitRelay 7 t y z := by
  classical
  induction t with
  | zero =>
    refine ⟨{y},by simp,fun z hz => ?_⟩
    rw [mem_singleton.mp hz]
    exact ⟨hu,by simp,by simp,by simp,by simp [ordinaryOdds]⟩
  | succ t ih =>
    obtain ⟨s,hc,hs⟩ := ih
    have pairs (z : ℕ) (hz : z ∈ s) :
        ∃ v : Finset ℕ, v.card = 2 ∧ ∀ w ∈ v, UnitRelay 7 1 z w := by
      obtain ⟨x,w,hx,hw,hne⟩ := two_unit_relays (hs _ hz).unit
      refine ⟨{x,w},by simp [hne],?_⟩
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    choose! v hv hv' using pairs
    have hd : (s : Set ℕ).PairwiseDisjoint v := by
      intro x hx z hz hne
      apply disjoint_left.mpr
      intro w ha hb
      exact hne ((hv' x hx w ha).endpoint.symm.trans (hv' z hz w hb).endpoint)
    refine ⟨s.biUnion v,?_,?_⟩
    · rw [card_biUnion hd,sum_congr rfl hv,sum_const,smul_eq_mul,hc,pow_succ]
    · intro w hw
      obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
      exact (hs _ hz).next_seven (hv' z hz w hw)

end FormalDerivativeCollatz
