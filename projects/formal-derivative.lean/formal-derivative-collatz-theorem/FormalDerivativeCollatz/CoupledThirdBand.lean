import FormalDerivativeCollatz.CoupledLagCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A multiplicative interval for a proper binary shift. Its upper
    endpoint is exactly four thirds of its lower endpoint. -/
def ThirdBand (v y k : ℕ) : Prop :=
  0 < k ∧ 2^k*y < v ∧ 3*v < 4*(2^k*y)

variable {v y u k l a : ℕ}

/-- Two consecutive odd endpoints force the same binary normalization.
    The earlier comparison value need not lie on their orbit. -/
theorem third_band_align (hy : 0 < y) (he : 2^a*u = 3*y+1)
    (hf : ThirdBand v y k) (hg : ThirdBand v u l) :
    k+a = l+2 := by
  obtain ⟨_,h₁,h₂⟩ := hf
  obtain ⟨_,h₃,h₄⟩ := hg
  have ht : 2^(k+a)*u = 3*(2^k*y) + 2^k := by
    rw [pow_add,mul_assoc,he,mul_add,mul_one,mul_left_comm (2^k) 3]
  have hw := Nat.le_mul_of_pos_right (2^k) hy
  by_cases hb : k+a ≤ l+1
  · have hx := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    rw [pow_succ,mul_right_comm] at hx
    exfalso
    linarith only [ht,hx,h₂,h₃,Nat.zero_le (2^k),Nat.zero_le v]
  by_cases hc : l+3 ≤ k+a
  · have hx := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
    rw [pow_add,mul_right_comm] at hx
    norm_num at hx
    exfalso
    linarith only [ht,hx,h₄,hw,h₁,Nat.zero_le v]
  omega

theorem third_band_scale (he : 2^a*u = 3*y+1) (ha : k+a = l+2) :
    4*(2^l*u) = 2^k*(3*y+1) := by
  calc
    _ = 2^(l+2)*u := by rw [pow_add]; ring
    _ = _ := by rw [← ha,pow_add,mul_assoc,he]

/-- Losing the strict dyadic threshold is equivalent to finding both
    consecutive odd endpoints in open bands with the same reference. -/
theorem third_band_iff_loss (hy : 0 < y) (ha : 0 < a) (he : 2^a*u = 3*y+1) :
    (∃ k l, ThirdBand v y k ∧ ThirdBand v u l) ↔ dyadLoss v y = 1 := by
  rw [lag_loss_nat hy]
  constructor
  · rintro ⟨k,l,hf,hg⟩
    have ht := third_band_scale he (third_band_align hy he hf hg)
    exact ⟨k,hf.1,hf.2.1,by rw [← ht]; exact hg.2.2⟩
  rintro ⟨k,hk,hl,hu⟩
  have hs := hu
  rw [mul_add,mul_one,mul_left_comm (2^k) 3] at hs
  have hh : 2 ≤ k := by
    by_contra! hb
    have : k = 1 := by omega
    rw [this,pow_one] at hl hs
    omega
  let l := k+a-2
  have ht := third_band_scale he (show k+a = l+2 by unfold l; omega)
  have hw := Nat.le_mul_of_pos_right (2^k) hy
  rw [mul_add,mul_one,mul_left_comm (2^k) 3] at ht
  refine ⟨k,l,⟨hk,hl,by omega⟩,⟨by unfold l; omega,by omega,by omega⟩⟩

/-- A narrower second band gives an actual small odd endpoint, with
    no assumption of injectivity, height control or bounded length. -/
theorem third_band_small {B : ℕ} (hy : 0 < y) (he : 2^a*u = 3*y+1)
    (hf : ThirdBand v y k) (hg : ThirdBand v u l)
    (hn : (3*B+1)*v ≤ 4*B*(2^l*u)) : y < B := by
  have ht := third_band_scale he (third_band_align hy he hf hg)
  have hw : 4*B*(2^l*u) = B*(2^k*(3*y+1)) := by rw [← ht]; ring
  rw [hw] at hn
  have hl := hf.2.1
  by_contra! hb
  have hx := Nat.mul_le_mul_left (2^k) hb
  have hz := Nat.mul_le_mul_left (3*B) hl.le
  nlinarith only [hn,hl,hx,hz]

end FormalDerivativeCollatz.Coupling
