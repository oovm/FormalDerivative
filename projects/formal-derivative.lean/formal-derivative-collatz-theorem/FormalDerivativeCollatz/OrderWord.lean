import FormalDerivativeCollatz.CompanionMismatch
import FormalDerivativeCollatz.PowerContrast
import FormalDerivativeCollatz.BlockCount

/-! The exceptional exponent is allowed only at multiples of eight.
A change of the binary order by one flips the exceptional bit. -/
namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

def orderWord (i : ℕ) : ℕ :=
  if (i+1)%8 = 0 then 1 + (i+1).factorization 2 % 2 else 1

theorem orderWord_pos (i : ℕ) : 0 < orderWord i := by
  unfold orderWord; split <;> omega

private theorem odd_order {m : ℕ} (hm : Odd m) (k : ℕ) :
    (2^k*m).factorization 2 = k := by
  have hh := Nat.odd_iff.mp hm
  rw [Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ m),add_zero]

private theorem next_odd_multiple (i b : ℕ) (hb : 0 < b) :
    ∃ t < 2*b, ∃ u, Odd u ∧ i+t+1 = b*u := by
  have h := Nat.mod_add_div i (2*b)
  have hl := Nat.mod_lt i (show 0 < 2*b by omega)
  let q := i / (2*b)
  have he : i % (2*b) + 2*b*q = i := h
  by_cases ht : i % (2*b) < b
  · refine ⟨b-i%(2*b)-1,by omega,2*q+1,⟨q,rfl⟩,?_⟩
    rw [show b*(2*q+1) = 2*b*q+b by ring]; omega
  · refine ⟨3*b-i%(2*b)-1,by omega,2*q+3,⟨q+1,by omega⟩,?_⟩
    rw [show b*(2*q+3) = 2*b*q+3*b by ring]; omega

theorem orderWord_mismatch (i r : ℕ) (hr : 4 ≤ r) :
    ∃ t < 4*r, orderWord (i+t) ≠ orderWord (i+r+t) := by
  by_cases h8 : 8 ∣ r
  · obtain ⟨z,hz⟩ := h8
    obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : z ≠ 0)
    have he' : r = 2^(k+3)*m := by rw [hz,he,pow_add]; ring
    obtain ⟨t,ht,u,hu,hes⟩ := next_odd_multiple i (2^(k+4)) (by positivity)
    have hmn := Nat.odd_iff.mp hm
    have hle := Nat.le_mul_of_pos_right (2^(k+3)) (by omega : 0 < m)
    have ht' : t < 4*r := by rw [he']; rw [pow_succ' 2 (k+3)] at ht; omega
    have heg : i+r+t+1 = 2^(k+3)*(2*u+m) := by
      rw [show i+r+t+1 = i+t+1+r by omega,hes,he',pow_succ' 2 (k+3)]; ring
    have h₁ : (i+t+1)%8 = 0 := by
      rw [hes,pow_add,mul_right_comm]; omega
    have h₂ : (i+r+t+1)%8 = 0 := by omega
    refine ⟨t,ht',?_⟩
    unfold orderWord
    rw [ite_eq_left h₁,ite_eq_left h₂,hes,heg,odd_order hu,
      odd_order (Nat.odd_iff.mpr (by omega : (2*u+m)%2 = 1))]
    omega
  · obtain ⟨t,ht,u,hu,he⟩ := next_odd_multiple i 8 (by decide)
    have h₁ : (i+t+1)%8 = 0 := by omega
    have h₂ : (i+r+t+1)%8 ≠ 0 := by omega
    refine ⟨t,by omega,?_⟩
    unfold orderWord
    rw [ite_eq_left h₁,ite_eq_right h₂,he]
    change 1 + (2^3 * u).factorization 2 % 2 ≠ 1
    rw [odd_order hu]
    decide

theorem orderWord_prefix_copy {k t : ℕ} (hk : 3 ≤ k) (ht : t+1 < 2^k) :
    orderWord t = orderWord (2^k+t) := by
  obtain ⟨l,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t+1 ≠ 0)
  have hmn := Nat.odd_iff.mp hm
  have hlt : l < k := by
    by_contra! h
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_mul_of_pos_right (2^l) (by omega : 0 < m))
    omega
  have hd : 8 ∣ 2^k := pow_dvd_pow 2 hk
  have h₂ : (2^k+t+1)%8 = (t+1)%8 := by omega
  have hu : Odd (2^(k-l)+m) := by
    have hh : 2 ∣ 2^(k-l) := dvd_pow_self 2 (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hs : 2^k+t+1 = 2^l*(2^(k-l)+m) := by
    rw [mul_add,← pow_add,Nat.add_sub_of_le hlt.le,← he,add_assoc]
  unfold orderWord
  rw [h₂]
  split
  · rw [hs,he,odd_order hu,odd_order hm]
  · rfl

end FormalDerivativeCollatz
