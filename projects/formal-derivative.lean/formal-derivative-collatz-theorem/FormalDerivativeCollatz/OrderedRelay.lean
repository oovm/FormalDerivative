import FormalDerivativeCollatz.ConeVariation
import FormalDerivativeCollatz.BinaryUnitRelay

/-! Each separated pair of targets has two ordered representatives
inside its own interval. The endpoints telescope for a whole block. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem bit_distance_le_variation {a b : ℕ} (hab : a ≤ b) :
    |orbitBit MissesOne a - orbitBit MissesOne b| ≤
      bitVariation MissesOne b - bitVariation MissesOne a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : bitVariation MissesOne (n+1) = bitVariation MissesOne n +
        |orbitBit MissesOne n - orbitBit MissesOne (n+1)| := by
      rw [bitVariation,sum_range_succ,abs_sub_comm (orbitBit MissesOne (n+1))]
      rfl
    rw [he]
    linarith [abs_sub_le (orbitBit MissesOne a) (orbitBit MissesOne n)
      (orbitBit MissesOne (n+1))]

def relayCut (q h n : ℕ) : ℕ := 2^(7*q) * (2^h*n) / 3^q

theorem relayCut_mono (q h : ℕ) : Monotone (relayCut q h) :=
  fun _ _ hab => Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hab))

theorem relay_representative (q h n : ℕ) (hu : (n+1)%3 ≠ 0) :
    ∃ z, relayCut q h n < z ∧ z ≤ relayCut q h (n+1) ∧
      orbitBit MissesOne z = orbitBit MissesOne (n+1) := by
  have hy : (2^h*(n+1))%3 ≠ 0 := by
    intro he
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero he) with hd|hd
    · have := Nat.prime_three.dvd_of_dvd_pow hd
      omega
    · exact hu (Nat.mod_eq_zero_of_dvd hd)
  obtain ⟨s,hc,hs⟩ := binary_unit_relays hy q
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by rw [hc]; positivity)
  have hw := hs z hz
  refine ⟨z,?_,?_,?_⟩
  · have hn : 2^h*n ≤ 2^h*(n+1)-1 := by
      rw [Nat.mul_succ]; have : 0 < 2^h := by positivity
      omega
    have he : relayCut q h n ≤ z-1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^q by positivity)
      exact (Nat.mul_div_le _ _).trans ((Nat.mul_le_mul_left _ hn).trans hw.lower)
    have := hw.unit
    omega
  · rw [relayCut,Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact hw.upper
  · apply orbitBit_eq_iff.mpr
    have ht := missesOne_invariant.iterates z ((7+1)*q)
    rw [hw.endpoint] at ht
    have ht' := missesOne_invariant.iterates (2^h*(n+1)) h
    rw [ordinary_even_run] at ht'
    exact ht.symm.trans ht'.symm

theorem pair_relay_bound (q h k : ℕ) :
    |pairJump MissesOne k| ≤ bitVariation MissesOne (relayCut q h (3*(k+1))) -
      bitVariation MissesOne (relayCut q h (3*k)) := by
  obtain ⟨x,hx,hx',ex⟩ := relay_representative q h (3*k) (by omega)
  obtain ⟨y,hy,hy',ey⟩ := relay_representative q h (3*k+1) (by omega)
  rw [pairJump,← ex,show 3*k+2 = 3*k+1+1 by omega,← ey]
  apply (bit_distance_le_variation (hx'.trans hy.le)).trans
  exact sub_le_sub (variation_mono (hy'.trans (relayCut_mono q h (by omega))))
    (variation_mono hx.le)

theorem relay_block_bound (q h : ℕ) {a b : ℕ} (hab : a ≤ b) :
    jumpMass MissesOne b - jumpMass MissesOne a ≤
      bitVariation MissesOne (relayCut q h (3*b)) -
      bitVariation MissesOne (relayCut q h (3*a)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have he : jumpMass MissesOne (n+1) = jumpMass MissesOne n + |pairJump MissesOne n| :=
      sum_range_succ _ _
    rw [he]
    linarith [pair_relay_bound q h n]

end FormalDerivativeCollatz
