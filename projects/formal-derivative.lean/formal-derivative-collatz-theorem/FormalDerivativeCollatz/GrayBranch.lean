import FormalDerivativeCollatz.Shortcut

/-! An XOR reads the binary carry into the first equal pair of bits.
This recovers the branch exponent without making a statistical assumption. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false

theorem xor_add_one_dvd (k a b : ℕ) :
    2 ^ k ∣ a + b + 1 ↔ 2 ^ k ∣ (a ^^^ b) + 1 := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have hb := Nat.xor_mod_two_eq_one (a := a) (b := b)
    have hp : (a ^^^ b) % 2 = 1 ↔ (a + b) % 2 = 1 := by
      rw [hb]
      omega
    rw [pow_succ']
    by_cases h : (a+b) % 2 = 1
    · have he := hp.mpr h
      have hs : a+b+1 = 2 * (a/2 + b/2 + 1) := by omega
      have hx : (a ^^^ b) + 1 = 2 * ((a/2 ^^^ b/2) + 1) := by
        rw [← Nat.xor_div_two]
        omega
      rw [hs,hx,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      exact ih _ _
    · have he := mt hp.mp h
      constructor
      · intro hd
        have : 2 ∣ a+b+1 := dvd_trans (dvd_mul_right _ _) hd
        omega
      · intro hd
        have : 2 ∣ (a ^^^ b)+1 := dvd_trans (dvd_mul_right _ _) hd
        omega

def binaryGray (x : ℕ) : ℕ := x ^^^ (x / 2)

theorem gray_branch_dvd {x : ℕ} (hx : Odd x) (k : ℕ) :
    2 ^ (k+1) ∣ 3*x+1 ↔ 2 ^ k ∣ binaryGray x + 1 := by
  have ho := Nat.odd_iff.mp hx
  rw [show 3*x+1 = 2 * (x + x/2 + 1) by omega,pow_succ',
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  exact xor_add_one_dvd k x (x/2)

theorem gray_odd_successor {x y k : ℕ} (hx : Odd x) (hy : Odd y)
    (hs : 2 ^ (k+1) * y = 3*x+1) :
    2 ^ k ∣ binaryGray x + 1 ∧ ¬ 2 ^ (k+1) ∣ binaryGray x + 1 ∧
    (x/2 + x + 1) / 2 ^ k = y := by
  have ho := Nat.odd_iff.mp hx
  have he : x/2 + x + 1 = 2 ^ k * y := by
    rw [pow_succ',mul_assoc] at hs
    omega
  refine ⟨(gray_branch_dvd hx k).mp ⟨y,hs.symm⟩,?_,?_⟩
  · intro hd
    have h := (gray_branch_dvd hx (k+1)).mpr hd
    rw [← hs,pow_succ 2 (k+1),Nat.mul_dvd_mul_iff_left (by positivity)] at h
    have := Nat.odd_iff.mp hy
    omega
  · rw [he,Nat.mul_div_cancel_left _ (by positivity)]

end FormalDerivativeCollatz
