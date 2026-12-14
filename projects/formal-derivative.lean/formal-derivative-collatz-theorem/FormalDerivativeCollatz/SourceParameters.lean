import FormalDerivativeCollatz.OddSource

/-! Choose a block of halvings and a shifted integer in two residue classes.
The extra free multiple lets the seed exceed any prescribed cutoff. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem source_halving_length (r : ℕ) :
    ∃ t a : ℕ, 0 < t ∧ 2^t = 1+3^(r+1)*a := by
  induction r with
  | zero => exact ⟨2,1,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨t,a,ht,ha⟩ := ih
    refine ⟨t*3,a + 3^(r+1)*a^2 + 3^(2*r+1)*a^3,by omega,?_⟩
    rw [pow_mul,ha,show 2*r+1 = r+r+1 by omega]
    simp only [pow_add, pow_succ]
    ring

theorem source_power_bracket {t : ℕ} (ht : 0 < t) :
    ∃ m : ℕ, 3^m < 2^(m+t) ∧ 2^(m+1+t) ≤ 3^(m+1) := by
  have hh : ∃ j : ℕ, 2^(j+t) ≤ 3^j := by
    refine ⟨2*t,?_⟩
    rw [show 2*t+t = 3*t by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) _
  have hmin := Nat.find_spec hh
  have hpos : 0 < Nat.find hh := by
    by_contra! h
    rw [show Nat.find hh = 0 by omega,zero_add,pow_zero] at hmin
    have h2 : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    omega
  refine ⟨Nat.find hh - 1,lt_of_not_ge (Nat.find_min hh (by omega)),?_⟩
  rwa [Nat.sub_add_cancel hpos]

theorem source_congruence (m l a B : ℕ) :
    ∃ q : ℕ, B < q ∧ q%3 = 1 ∧ 2^l ∣ 3^m*q+a := by
  let cop := ((show Nat.Coprime 2 3 by decide).pow_left l).pow_right (m+1)
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder cop 0 (a+3^m)
  let y := x + 3^(m+1)*(2^l*(a+3^m))
  have hy₁ : a+3^m ≤ y := by
    have h := Nat.le_mul_of_pos_left (a+3^m) (by positivity : 0 < 2^l)
    exact (h.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^(m+1)))).trans
      (Nat.le_add_left _ _)
  have hy₂ : y ≡ a+3^m [MOD 3^(m+1)] := Nat.add_modulus_mul_modEq_iff.mpr hy
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_exists_eq_add hy₁).mp hy₂.symm
  have hy₃ : 2^l ∣ y := dvd_add (Nat.modEq_zero_iff_dvd.mp hx)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  refine ⟨1+3*d+3*(2^l*B),?_,by omega,?_⟩
  · have := Nat.le_mul_of_pos_left B (by positivity : 0 < 2^l)
    omega
  · rw [show 3^m*(1+3*d+3*(2^l*B))+a = y + 2^l*(3^(m+1)*B) by
          rw [hd,pow_succ]; ring]
    exact dvd_add hy₃ (dvd_mul_right _ _)

end FormalDerivativeCollatz
