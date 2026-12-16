import FormalDerivativeCollatz.CoupledBandCuts

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- On an odd-rich stretch the true endpoint is larger than any input
    that can compete through the other branch. -/
theorem band_rich_growth {x l : ℕ}
    (ho : 2*l+6 ≤ 3*oddSteps l x) :
    8*x ≤ shortcut^[l] x := by
  have hpow : 2^(l+3) ≤ (3:ℕ)^oddSteps l x := by
    have hh : (2^(l+3) : ℕ)^2 ≤ (3^oddSteps l x)^2 := by
      rw [← pow_mul, ← pow_mul, mul_comm (oddSteps l x), pow_mul 3]
      calc
        _ ≤ 2^(3*oddSteps l x) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^3)^oddSteps l x := pow_mul _ _ _
        _ ≤ _ := Nat.pow_le_pow_left (by decide) _
    rw [sq,sq] at hh
    by_contra! h
    have hpos : 0 < (3:ℕ)^oddSteps l x := by positivity
    exact (not_lt_of_ge hh) ((Nat.mul_lt_mul_of_pos_right h hpos).trans_le
      (Nat.mul_le_mul_left _ h.le))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^l by positivity)
  rw [← mul_assoc, show (8:ℕ) = 2^3 by decide, ← pow_add, fine_affine]
  exact (Nat.mul_le_mul_right _ hpow).trans (Nat.le_add_right _ _)

/-- Transferring a long odd-rich separation to a rank inversion. The
    chronological order of the odd and even input determines which rank
    is charged. -/
theorem band_rich_pair {x i j n : ℕ} (hx : 0 < x) (hij : i < j) (hj : j < n)
    (ho : 2*(j-i)+6 ≤ 3*oddSteps (j-i) (shortcut^[i] x))
    (hd : shortcut^[i] x % 2 ≠ shortcut^[j] x % 2) :
    (shortcut^[i] x % 2 = 0 →
      (i,j) ∈ bandPairs (fun t => shortcut^[t] x) n false) ∧
    (shortcut^[j] x % 2 = 0 →
      (j,i) ∈ bandPairs (fun t => shortcut^[t] x) n true) := by
  have hi := shortcut_pos_iterate hx i
  have he := band_rich_growth ho
  rw [← iterate_add_apply, Nat.sub_add_cancel hij.le] at he
  have ht := twice_shortcut (shortcut^[i] x)
  have hu := twice_shortcut (shortcut^[j] x)
  constructor
  · intro h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hij.trans hj),mem_range.mpr hj⟩,
      h,?_,?_⟩
    · change shortcut^[j] x % 2 = 1
      omega
    · change shortcut^[i] x < shortcut^[j] x
      omega
  · intro h
    have h' : shortcut^[i] x % 2 = 1 := by omega
    rw [h',pow_one] at ht
    rw [h,pow_zero,one_mul,add_zero] at hu
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj,mem_range.mpr (hij.trans hj)⟩,
      h,h',?_⟩
    change shortcut (shortcut^[i] x) ≤ shortcut (shortcut^[j] x)
    omega

/-- If the input cut is high, *every* earlier even input below the cut
    pairs with all the odd inputs above it. -/
theorem band_early_evens {z : ℕ → ℕ} {n c A B : ℕ} (hB : 0 < B)
    (hp : (bandPairs z n false).card ≤ A*B)
    (ho : B ≤ ((range n).filter fun i => z i % 2 = 1 ∧ c ≤ z i).card) :
    ((range n).filter fun i => z i % 2 = 0 ∧ z i < c).card ≤ A := by
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ ho).trans ((band_input_rectangle z n c).trans hp)) hB

end FormalDerivativeCollatz.Coupling
