import FormalDerivativeCollatz.CoupledTileChain
import FormalDerivativeCollatz.CoupledPeakBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Maximum agreement with the periodic extension of the first r parities.
    A mismatch at offset k relative to the shifted copy makes the order exact. -/
theorem tile_exit_exact {x r k : ℕ}
    (hw : ∀ i < k, shortcut^[i] (shortcut^[r] x) % 2 = shortcut^[i] x % 2)
    (hm : shortcut^[k] (shortcut^[r] x) % 2 ≠ shortcut^[k] x % 2) :
    (2:ℤ)^(r+k) ∣ fineCentered r x x ∧
      ¬(2:ℤ)^(r+k+1) ∣ fineCentered r x x := by
  have hd : (2:ℤ)^k ∣ (shortcut^[r] x : ℤ) - x := by
    simpa using Nat.modEq_iff_dvd.mp (parity_word_mod hw).symm
  have hn : ¬(2:ℤ)^(k+1) ∣ (shortcut^[r] x : ℤ) - x := by
    intro h
    have he : x ≡ shortcut^[r] x [MOD 2^(k+1)] :=
      Nat.modEq_iff_dvd.mpr (by simpa using h)
    exact hm (congrArg Fin.val (congrFun (inputWord_eq_iff.mpr he.symm) ⟨k,by omega⟩))
  rw [fineCentered_initial,add_assoc r k 1,pow_add,pow_add (2:ℤ) r (k+1)]
  exact ⟨mul_dvd_mul_left _ hd,fun h => hn ((mul_dvd_mul_iff_left
    (show (2:ℤ)^r ≠ 0 by positivity)).mp h)⟩

/-- Different exact depths at one phase separate the true inputs at the
    smaller depth. No cancellation of the phase denominator is assumed. -/
theorem tile_exit_separation {x y r a b : ℕ} (hr : 0 < r)
    (hw : ∀ i < r, shortcut^[i] x % 2 = shortcut^[i] y % 2)
    (hab : a < b)
    (hx : (2:ℤ)^a ∣ fineCentered r x x)
    (hn : ¬(2:ℤ)^(a+1) ∣ fineCentered r x x)
    (hy : (2:ℤ)^b ∣ fineCentered r y y) :
    (2:ℤ)^a ∣ (x:ℤ) - y ∧ ¬(2:ℤ)^(a+1) ∣ (x:ℤ) - y := by
  obtain ⟨ho,hf⟩ := fine_same_word hw
  let d : ℤ := 3^oddSteps r x - 2^r
  have he : d * ((x:ℤ) - y) = fineCentered r x x - fineCentered r y y := by
    unfold fineCentered d
    rw [← ho,← hf]
    ring
  have h₂ : IsCoprime (2:ℤ) d := by
    have hp : IsCoprime (2:ℤ) (3^oddSteps r x) :=
      (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow_right
    obtain ⟨u,v,huv⟩ := hp
    obtain ⟨j,hj⟩ := dvd_pow_self (2:ℤ) hr.ne'
    refine ⟨u+v*j,v,?_⟩
    unfold d
    rw [hj]
    linear_combination huv
  have hy' := dvd_trans (pow_dvd_pow (2:ℤ) hab) hy
  constructor
  · apply (show IsCoprime ((2:ℤ)^a) d from h₂.pow_left).dvd_of_dvd_mul_left
    rw [he]
    exact dvd_sub hx (dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ _)) hy')
  · intro h
    have hd := dvd_mul_of_dvd_right h d
    rw [he] at hd
    exact hn (by simpa using dvd_add hd hy')

/-- At the right endpoint the same centered difference has gained the
    ternary order of the input derivative, even for a partial final lap. -/
theorem tile_phase_ternary {x l : ℕ} {d A B : ℤ}
    (he : (2:ℤ)^l * B = 3^oddSteps l x * A + d * (fineOffset l x : ℤ)) :
    (3:ℤ)^oddSteps l x ∣ d * (shortcut^[l] x : ℤ) - B := by
  have hf : (2:ℤ)^l * (shortcut^[l] x : ℤ) =
      3^oddSteps l x * (x:ℤ) + fineOffset l x := by exact_mod_cast fine_affine l x
  have hcop : IsCoprime ((3:ℤ)^oddSteps l x) (2^l) :=
    (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩).pow_left.pow_right
  apply hcop.dvd_of_dvd_mul_left
  refine ⟨d * (x:ℤ) - A,?_⟩
  linear_combination d * hf - he

end FormalDerivativeCollatz.Coupling
