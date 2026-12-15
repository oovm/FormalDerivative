import FormalDerivativeCollatz.FirstOneShadow
import FormalDerivativeCollatz.TwoSidedWindow

/-! A whole finite array of past/future tests, including failed tests,
is reproduced on a single trajectory with a prescribed first visit to one. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 950000

theorem window_pass_congr {p q y z : ℕ}
    (h₂ : y ≡ z [MOD 2^(40*q)]) (h₃ : y ≡ z [MOD 3^(25*p)]) :
    WindowPass p q y ↔ WindowPass p q z := by
  have reduce (n k : ℕ) : oddSteps k n = oddSteps k (n % 2^k) := by
    have he := (shortcut_lift k (n%2^k) (n/2^k)).1
    rwa [Nat.mod_add_div] at he
  have he : oddSteps (40*q) y = oddSteps (40*q) z := by
    rw [reduce y,reduce z (40*q),show y%2^(40*q) = z%2^(40*q) from h₂]
  unfold WindowPass
  rw [he]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨w,hw,hh⟩
    exact ⟨w,hw,(h₃.symm.mul_left _).trans hh⟩
  · rintro ⟨w,hw,hh⟩
    exact ⟨w,hw,(h₃.mul_left _).trans hh⟩

theorem first_one_window_table {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (L P Q B : ℕ) :
    ∃ y b : ℕ → ℕ, (∀ i, 2^b i*y (i+1) = 3*y i+1) ∧ (∀ i, Odd (y i)) ∧
      B < y 0 ∧ branchBlock b 0 (L+40*Q) = branchBlock a 0 (L+40*Q) ∧
      (∀ i ≤ L, ∀ p ≤ P, ∀ q ≤ Q, WindowPass p q (y i) ↔ WindowPass p q (x i)) ∧
      (∀ i ≤ L+40*Q, y i ≠ 1) ∧ y (L+40*Q+1) = 1 := by
  obtain ⟨y,b,hy,hu,hB,he,hm,hn,ht⟩ := first_one_shadow h ho L (40*Q) (25*P) B
  refine ⟨y,b,hy,hu,hB,he,?_,hn,ht⟩
  intro i hi p hp q hq
  obtain ⟨h₂,h₃⟩ := (Nat.modEq_and_modEq_iff_modEq_mul
    ((coprime_two_pow_three (40*Q+1)).pow_right (25*P+i))).mpr (hm i hi)
  exact window_pass_congr (h₂.of_dvd (pow_dvd_pow 2 (by omega)))
    (h₃.of_dvd (pow_dvd_pow 3 (by omega)))

end FormalDerivativeCollatz
