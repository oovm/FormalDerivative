import FormalDerivativeCollatz.SourceParameters

/-! The two strict inequalities place the meeting point between the
maximal reach of a shorter path and the reach of the chosen odd path. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem source_block_exists (r h B : ℕ) :
    ∃ n s t z : ℕ, B < n ∧ 2 < n ∧ r+1 ≤ s ∧ 0 < t ∧ ¬ 3 ∣ n+1 ∧
      2^s ∣ n+1 ∧ shortcut^[s] n = 2^t*z ∧ 3^(r+1) ∣ z+1 ∧ 2^h ∣ z+1 ∧
      3^r*(n+1) < 2^r*(z+1) ∧ 2^(r+1)*(z+1) < 3^(r+1)*(n+1) := by
  obtain ⟨t,a,ht,ha⟩ := source_halving_length r
  obtain ⟨m,hm,hm'⟩ := source_power_bracket ht
  obtain ⟨q,hq,hmod,c,hc⟩ := source_congruence m (t+h) a (B+a+3)
  let p := 2^h*c
  have hp : 3^m*q+a = 2^t*p := by rw [hc,pow_add,mul_assoc]
  have ha' : 0 < a := by
    have h2 : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    by_contra! hu
    rw [show a = 0 by omega,mul_zero] at ha
    omega
  have hpp : 0 < p := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hp; omega)
  have h₁ : p < 2^m*q := by
    have hh := Nat.mul_le_mul_right q (show 3^m+1 ≤ 2^(m+t) by omega)
    rw [add_mul,one_mul,pow_add,mul_comm (2^m),mul_assoc] at hh
    refine Nat.lt_of_mul_lt_mul_left (show 2^t * _ < 2^t * _ from ?_)
    omega
  have h₂ : 2*(2^m*q) < 3*p := by
    have hh := Nat.mul_le_mul_right q hm'
    rw [show m+1+t = t+(1+m) by omega,pow_add,pow_add 2 1,pow_one,pow_succ' 3,
      mul_assoc,mul_assoc,mul_assoc] at hh
    refine Nat.lt_of_mul_lt_mul_left (show 2^t * _ < 2^t * _ from ?_)
    rw [mul_left_comm (2^t) 3]
    omega
  let s := m+(r+1)
  let n := 2^s*q-1
  let z := 3^(r+1)*p-1
  have hn0 := Nat.le_mul_of_pos_left q (by positivity : 0 < 2^s)
  have hn : n+1 = 2^s*q := by unfold n; omega
  have hz : z+1 = 3^(r+1)*p := Nat.sub_add_cancel (show 0 < 3^(r+1)*p by positivity)
  refine ⟨n,s,t,z,by omega,by omega,by unfold s; omega,ht,?_,⟨q,hn⟩,?_,⟨p,hz⟩,?_,?_,?_⟩
  · rw [hn]
    intro hd
    have hd' := ((show Nat.Coprime 3 2 by decide).pow_right s).dvd_of_dvd_mul_left hd
    omega
  · have he : 2^t*(z+1) = 3^s*q+3^(r+1)*a := by
      rw [hz,mul_left_comm,← hp,show s = m+(r+1) from rfl,pow_add 3 m]
      ring
    rw [mul_add,mul_one] at he
    have := odd_shift_run hn
    omega
  · rw [hz]
    exact dvd_mul_of_dvd_right ⟨c,rfl⟩ _
  · rw [hn,hz,show s = m+(r+1) from rfl,pow_add 2 m,pow_succ 2,pow_succ 3]
    calc
      _ = 3^r*2^r*(2*(2^m*q)) := by ring
      _ < 3^r*2^r*(3*p) := Nat.mul_lt_mul_of_pos_left h₂ (by positivity)
      _ = _ := by ring
  · rw [hn,hz,show s = m+(r+1) from rfl,pow_add 2 m]
    calc
      _ = 3^(r+1)*2^(r+1)*p := by ring
      _ < 3^(r+1)*2^(r+1)*(2^m*q) := Nat.mul_lt_mul_of_pos_left h₁ (by positivity)
      _ = _ := by ring

end FormalDerivativeCollatz
