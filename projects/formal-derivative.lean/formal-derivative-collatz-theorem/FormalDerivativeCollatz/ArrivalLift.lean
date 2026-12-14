import FormalDerivativeCollatz.ArrivalFamily

/-! Changing the scale lifts the endpoint by exactly one binary digit.
Every previously selected digit and the shape of the arrival are kept. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem scale_power_odd (r : ℕ) :
    ∃ d : ℕ, Odd d ∧ 3^(10*2^r) = 1+8*2^r*d := by
  induction r with
  | zero => exact ⟨7381,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨d + 4*2^r*d^2,?_,?_⟩
    · obtain ⟨u,hu⟩ := hd
      exact ⟨u+2*2^r*d^2,by rw [hu]; ring⟩
    · rw [pow_succ 2,← mul_assoc,pow_mul (3:ℕ) (10*2^r),he]
      ring

private theorem initial_scale (m : ℕ) :
    ∃ v : ℕ, m ≤ v ∧ 23*3^(10*m)+1 = 8*v := by
  induction m with
  | zero => exact ⟨3,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨v,hv,he⟩ := ih
    have hp : 0 < 3^(10*m) := by positivity
    refine ⟨59049*v-7381,by omega,?_⟩
    rw [Nat.mul_succ,pow_add,show (3:ℕ)^10 = 59049 by decide]
    omega

theorem scale_digit_lift {c B : ℕ} (hc : c ≤ B) (r : ℕ) :
    ∃ m : ℕ, B < m ∧ m ≤ B + 2^r ∧ ∃ v : ℕ,
      23*3^(10*m)+1 = 8*c + 8*2^r*v := by
  induction r with
  | zero =>
    obtain ⟨v,hv,he⟩ := initial_scale (B+1)
    refine ⟨B+1,by omega,by simp,v-c,?_⟩
    rw [pow_zero]
    omega
  | succ r ih =>
    obtain ⟨m,hm,hb,v,he⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one v with hv|hv
    · refine ⟨m,hm,by rw [pow_succ]; omega,v/2,?_⟩
      rw [he,pow_succ,← mul_assoc 8,mul_assoc _ 2 (v/2),show 2*(v/2) = v by omega]
    · obtain ⟨d,hd,hpow⟩ := scale_power_odd r
      let t := 23*3^(10*m)*d
      have ht : Odd t := ((show Odd (23:ℕ) by decide).mul (show Odd (3:ℕ) by decide).pow).mul hd
      have hsum : 2*((v+t)/2) = v+t := by have := Nat.odd_iff.mp ht; omega
      refine ⟨m+2^r,by omega,by rw [pow_succ]; omega,(v+t)/2,?_⟩
      rw [mul_add 10,pow_add,hpow,pow_succ 2 r,← mul_assoc 8,
        mul_assoc _ 2 ((v+t)/2),hsum]
      calc
        _ = (23*3^(10*m)+1) + 8*2^r*t := by unfold t; ring
        _ = _ := by rw [he]; ring

theorem arrival_every_odd_class {c : ℕ} (hc : Odd c) (r B : ℕ) :
    ∃ p y : ℕ, B < p ∧ p ≤ 2*(max c B + 2^(r+1)) ∧
      8*y = 23*3^(5*p)+1 ∧ ExactArrival p y ∧ HistoryPeak y ∧
      y ≡ c [MOD 2^r] := by
  obtain ⟨m,hm,hu,v,he⟩ := scale_digit_lift (le_max_left c B) (r+1)
  let y := c + 2^(r+1)*v
  have hy : 8*y = 23*3^(5*(2*m))+1 := by
    rw [show 5*(2*m) = 10*m by omega,he]
    unfold y
    ring
  have hodd : Odd y := by
    obtain ⟨t,ht⟩ := hc
    exact ⟨t+2^r*v,by unfold y; rw [ht,pow_succ]; ring⟩
  obtain ⟨ha,hp⟩ := arrival_family (by omega : 0 < 2*m) hy hodd
  refine ⟨2*m,y,by omega,by omega,hy,ha,hp,?_⟩
  unfold y
  rw [pow_succ,mul_assoc]
  exact (Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr ⟨2*v,rfl⟩ |>.symm

end FormalDerivativeCollatz
