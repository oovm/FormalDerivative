import FormalDerivativeCollatz.CoupledWindowTarget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {b q M : ℕ}

/-- A single block works simultaneously for every target above the
    width threshold. No infinite-orbit hypothesis is needed here. -/
theorem window_budget (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hq : RotationDenominator q) {w : ℝ}
    (hb : (∑ j ∈ range (M*q), lagError (x (b+j))) < M*(w-4/(q:ℝ))) :
    ∃ l < M, ∀ y : ℕ, 0 < y → w ≤ lagError y →
      ∃ r < q, dyadLoss (x (b+l*q+r)) y = 1 := by
  by_contra! hn
  have he (l : ℕ) (hl : l < M) :
      w-4/(q:ℝ) ≤ ∑ j ∈ range q, lagError (x (b+l*q+j)) := by
    obtain ⟨y,hy,hw,hn'⟩ := hn l hl
    by_contra! hu
    obtain ⟨r,hr,hr'⟩ := window_target h hp hy hq (b := b+l*q) (by linarith)
    exact hn' r hr hr'
  have hh (l : ℕ) (hl : l ≤ M) :
      l*(w-4/(q:ℝ)) ≤ ∑ j ∈ range (l*q), lagError (x (b+j)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
      simp only [← add_assoc b]
      exact add_le_add (ih (by omega)) (he l hl)
  exact (hh M le_rfl).not_gt hb

theorem window_mass (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (b n : ℕ) :
    (∑ j ∈ range n, lagError (x (b+j))) ≤ 2976 := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  have hz (j : ℕ) : 2^a (b+j)*x (b+(j+1)) = 3*x (b+j)+1 := by rw [← add_assoc,h]
  have hin : Injective (fun j => x (b+j)) := fun _ _ he => Nat.add_left_cancel (hi he)
  have hm := odd_reciprocal_tail (x := fun j => x (b+j)) (a := fun j => a (b+j))
    hz (fun j => ho _) hin (range n) 0 (fun j _ => by rw [pow_zero]; exact hp _)
  rw [pow_zero,mul_one] at hm
  refine le_trans (sum_le_sum ?_) hm
  intro j _
  rw [lag_error_step (hp _) (h (b+j)),← one_div]
  exact (odd_phase_step (hp _) (hp _) (h (b+j))).2

/-- Both the block length and the number of trials are independent
    of the orbit, its starting time and the set of target integers. -/
theorem window_uniform (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hq : RotationDenominator q)
    {w : ℝ} (hw : 2976 < M*(w-4/(q:ℝ))) (b : ℕ) :
    ∃ l < M, ∀ y : ℕ, 0 < y → w ≤ lagError y →
      ∃ r < q, dyadLoss (x (b+l*q+r)) y = 1 := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  exact window_budget h hp hq ((window_mass h ho hi b (M*q)).trans_lt hw)

end FormalDerivativeCollatz.Coupling
