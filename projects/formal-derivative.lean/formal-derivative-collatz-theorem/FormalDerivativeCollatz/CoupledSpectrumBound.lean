import FormalDerivativeCollatz.CoupledSpectrumCount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Absorb the two short labels without changing the exponential rate. -/
theorem clock_label_bound (r : ℕ) :
    31^r + 2*27^r*(5*r+1)^2 ≤ 9929*31^r := by
  have aux (n b c : ℕ) (hc : 5*b ≤ 2*c) (hc' : 0 < c) :
      b^n*(5*n+1) ≤ c*(b+2)^n := by
    induction n with
    | zero => simpa using (show 1 ≤ c from hc')
    | succ n ih =>
      have hl := Nat.pow_le_pow_left (show b ≤ b+2 by omega) n
      calc
        _ = b * (b^n * (5*n+1)) + 5*b * b^n := by ring
        _ ≤ b * (c*(b+2)^n) + 2*c * (b+2)^n :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul hc hl)
        _ = _ := by ring
  have ha : 27^r*(5*r+1) ≤ 68*29^r := aux r 27 68 (by decide) (by decide)
  have hb : 29^r*(5*r+1) ≤ 73*31^r := aux r 29 73 (by decide) (by decide)
  calc
    _ = 31^r + 2*(27^r*(5*r+1))*(5*r+1) := by ring
    _ ≤ 31^r + 2*(68*29^r)*(5*r+1) := by gcongr
    _ = 31^r + 136*(29^r*(5*r+1)) := by ring
    _ ≤ _ := by omega

theorem spectrum_power {ι : Type*} {A : Finset ι} {S : Set ℕ} (hs : ForwardSpine S)
    {v a z : ι → ℕ} (hd : DistinctEntries A v a z)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i))
    (r : ℕ) (hu : ∀ i ∈ A, v i < 32^r) : A.card ≤ 9929*31^r :=
  (spectrum_card hs hd he r hu).trans (clock_label_bound r)

end FormalDerivativeCollatz.Coupling
