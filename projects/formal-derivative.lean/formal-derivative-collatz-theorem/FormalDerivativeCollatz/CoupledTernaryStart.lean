import FormalDerivativeCollatz.CoupledTernaryGain
import FormalDerivativeCollatz.OddSource

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ternary_start (L : ℕ) (hL : 0 < L) :
    ∃ n : ℕ, 0 < n ∧ 2^L ∣ n+1 ∧ 3^(6*L) ∣ n ∧ n < 2^(13*L) := by
  have hc := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right (6*L)
  let n := (Nat.chineseRemainder hc (2^L-1) 0).val
  have h₁ : n ≡ 2^L-1 [MOD 2^L] := (Nat.chineseRemainder hc _ _).prop.1
  have h₂ : n ≡ 0 [MOD 3^(6*L)] := (Nat.chineseRemainder hc _ _).prop.2
  have h₃ : n < 2^L*3^(6*L) := Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity)
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hL
  rw [pow_zero] at hp
  have hd : 2^L ∣ n+1 := by
    have ha := h₁.add_right 1
    rw [Nat.sub_add_cancel (by omega),Nat.ModEq,Nat.mod_self] at ha
    exact Nat.dvd_of_mod_eq_zero ha
  have hn : 0 < n := by have := Nat.le_of_dvd (by omega : 0 < n+1) hd; omega
  refine ⟨n,hn,hd,Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h₂),h₃.trans_le ?_⟩
  have h := Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) (6*L)
  rw [← pow_mul] at h
  exact (Nat.mul_le_mul_left (2^L) h).trans_eq (by rw [← pow_add]; congr 1; omega)

theorem ternary_run_cost {n y a b L : ℕ} (hp : 0 < n) (hy : n ≤ y)
    (hn : n < 2^(13*L)) (hd : 3^a ∣ 2^b*y+1)
    (hs : 2^a*(2^b*y+1) < 3^a*(n+1)) : 2^b < 3^(5*L) := by
  obtain ⟨w,hw⟩ := hd
  rw [hw,mul_left_comm] at hs
  have ht := Nat.lt_of_mul_lt_mul_left hs
  have hw' : 0 < w := by
    by_contra! he
    rw [show w = 0 by omega,mul_zero] at hw
    omega
  have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right (2^a) hw').trans_lt (by omega : 2^a*w < 2^(13*L)))
  have hb : 2^a*2^b < (3:ℕ)^a := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    calc
      _ ≤ 2^a*(2^b*y) := by rw [mul_assoc]; gcongr
      _ < 2^a*(2^b*y+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
      _ = 3^a*(2^a*w) := by rw [hw,mul_left_comm]
      _ ≤ 3^a*n := Nat.mul_le_mul_left _ (by omega)
  have he (k : ℕ) (hk : a ≤ k) : 2^k*2^b < (3:ℕ)^k := by
    induction k, hk using Nat.le_induction with
    | base => exact hb
    | succ k _ ih => rw [pow_succ' 2 k,pow_succ' 3 k,mul_assoc]; omega
  have hc : 3^(13*L) ≤ 2^(13*L)*3^(5*L) := by
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.lt_of_mul_lt_mul_left ((he _ ha.le).trans_le hc)

end FormalDerivativeCollatz.Coupling
