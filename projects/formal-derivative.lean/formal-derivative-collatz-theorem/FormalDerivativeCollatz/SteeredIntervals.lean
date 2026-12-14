import FormalDerivativeCollatz.UnitRelay
import FormalDerivativeCollatz.UniformIntervals

/-! Tune the inverse derivative with two counters. All inputs of each
interval use one clock, one odd count, and the same prescribed endpoint. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem steer_odd_intervals (m : ℕ) :
    ∃ k r S H₀ E : ℕ, ∀ q H : ℕ, H₀ ≤ H → ∀ y : ℕ, y%3 ≠ 0 →
      ∃ n : ℕ, Odd n ∧
        2^(k+H+S*q)*(y-1) ≤ 3^(r+q)*n ∧
        3^(r+q)*(n+m) ≤ 2^(k+H+S*q)*y + 3^(r+q)*E ∧
        ∀ i ≤ m, ordinary^[k+H+r+(S+1)*q] (n+i) = y ∧
          ordinaryOdds (k+H+r+(S+1)*q) (n+i) = r+q := by
  obtain ⟨S,hS⟩ := iterated_unit_relay
  obtain ⟨k,r,b,c,J,_,h⟩ := uniform_interval_formula (m+1)
  let H₀ := J+1+2^J+3*c
  refine ⟨k,r+1,S,H₀,b+1+m,fun q H hH y hy => ?_⟩
  have hj : J < H := (Nat.lt_succ_self J).trans_le
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hH)
  have hs : 2^J+3*c ≤ 2^H :=
    (show 2^J+3*c ≤ H by unfold H₀ at hH; omega).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  obtain ⟨z,hz⟩ := hS q y hy
  obtain ⟨t,j,hj',he,ht⟩ := h H hj hs z hz.unit
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj'
  have hl : 2^H*(z-1) ≤ 3^(r+1)*t := by
    rw [Nat.mul_sub,Nat.mul_one,pow_succ',mul_assoc]
    rw [mul_add] at he
    omega
  have hu : 3^(r+1)*t ≤ 2^H*z := by
    rw [pow_succ',mul_assoc,he,mul_add]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  let f := (b+2^k*t+1)%2
  have hf : f ≤ 1 := by unfold f; omega
  refine ⟨b+2^k*t+f,Nat.odd_iff.mpr (by unfold f; omega),?_,?_,?_⟩
  · calc
      _ = 2^(k+H)*(2^(S*q)*(y-1)) := by rw [pow_add 2 (k+H) (S*q),mul_assoc]
      _ ≤ 2^(k+H)*(3^q*(z-1)) := Nat.mul_le_mul_left _ hz.lower
      _ = 3^q*2^k*(2^H*(z-1)) := by rw [pow_add]; ac_rfl
      _ ≤ 3^q*2^k*(3^(r+1)*t) := Nat.mul_le_mul_left _ hl
      _ = 3^(r+1+q)*(2^k*t) := by rw [pow_add 3 (r+1) q]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · have hu' : 3^(r+1+q)*(2^k*t) ≤ 2^(k+H+S*q)*y := by
      calc
        _ = 3^q*2^k*(3^(r+1)*t) := by rw [pow_add 3 (r+1) q]; ac_rfl
        _ ≤ 3^q*2^k*(2^H*z) := Nat.mul_le_mul_left _ hu
        _ = 2^(k+H)*(3^q*z) := by rw [pow_add]; ac_rfl
        _ ≤ 2^(k+H)*(2^(S*q)*y) := Nat.mul_le_mul_left _ hz.upper
        _ = _ := by rw [pow_add 2 (k+H) (S*q),mul_assoc]
    apply le_trans _ (Nat.add_le_add_right hu' _)
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro i hi
    obtain ⟨he',hc⟩ := ht (f+i) (by omega)
    rw [add_assoc (b+2^k*t) f i,show k+H+(r+1) = k+r+(H+1) by omega,
      ordinaryOdds_concat,add_comm (k+r+(H+1)),iterate_add_apply,he',hc,hz.count,hz.endpoint]
    exact ⟨rfl,rfl⟩

end FormalDerivativeCollatz
