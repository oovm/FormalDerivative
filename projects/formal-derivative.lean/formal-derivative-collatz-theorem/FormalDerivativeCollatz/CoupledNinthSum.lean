import FormalDerivativeCollatz.CoupledPeakTable

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The left neighbor after the initial odd run and the next three halvings. -/
def ninthSum (j : ℕ) := (9^j-1)/8

theorem ninthSum_eq (j : ℕ) : 8*ninthSum j+1 = 9^j := by
  have h : 9^j % 8 = 1 := by rw [Nat.pow_mod]; simp
  have hp : 0 < (9:ℕ)^j := by positivity
  have hd := Nat.mod_add_div (9^j-1) 8
  have hz : (9^j-1)%8 = 0 := by omega
  unfold ninthSum
  omega

theorem ninthSum_add (a b : ℕ) :
    ninthSum (a+b) = ninthSum a + 9^a*ninthSum b := by
  have h := ninthSum_eq (a+b)
  rw [pow_add,← ninthSum_eq b,mul_add,mul_one] at h
  nlinarith only [h,ninthSum_eq a]

theorem ninthSum_parity (a : ℕ) : ninthSum a % 2 = a % 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [add_comm,ninthSum_add,show ninthSum 1 = 1 by rfl,pow_one]
    omega

theorem ninthSum_double (a : ℕ) : ninthSum (2*a) = 2*((4*ninthSum a+1)*ninthSum a) := by
  rw [two_mul,ninthSum_add,← ninthSum_eq a]
  ring

theorem ninthSum_dvd (m a : ℕ) : 2^m ∣ ninthSum a ↔ 2^m ∣ a := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    by_cases h : 2 ∣ a
    · obtain ⟨b,rfl⟩ := h
      rw [ninthSum_double,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0),
        mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)]
      have hc : Nat.Coprime (2^m) (4*ninthSum b+1) :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left m
      exact ⟨fun hd => (ih b).mp (hc.dvd_of_dvd_mul_left hd),
        fun hd => dvd_mul_of_dvd_right ((ih b).mpr hd) _⟩
    · have ht := ninthSum_parity a
      have hd := dvd_pow_self (2:ℕ) (by omega : m+1 ≠ 0)
      exact iff_of_false (fun hh => by have := hd.trans hh; omega) (fun hh => h (hd.trans hh))

end FormalDerivativeCollatz.Coupling
