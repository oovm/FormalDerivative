import FormalDerivativeCollatz.CoupledCutLevel

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d b N : ℕ}

/-- A single loss with distinct successors has an obligatory depth,
    determined from the terminal valuation alone. -/
theorem cut_terminal_credit (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hd : 0 < d) (hne : x (i+1) ≠ x (i+d+1))
    (hloss : dyadLoss (x i) (x (i+d)) = 1) :
    ∃ l : ℤ, lagCredit x i d (Nat.log 3 (2^a (i+d)) + 2) l := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  obtain ⟨k,_,hl,hu⟩ := (lag_loss_nat (hp (i+d))).mp hloss
  let z := fun j => x (i+j)
  let c := fun j => a (i+j)
  have hz (j : ℕ) : 2^c j*z (j+1) = 3*z j+1 := by
    unfold c z
    rw [← add_assoc,h]
  have hn : z 1 ≠ z (d+1) := by simpa [z,← add_assoc] using hne
  obtain ⟨m,hm,hmd,hc,hf⟩ := keeps_cut_stop hz (fun j => hp (i+j)) hd (k := k) hl hu
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨_,t,r,_,hr,_,_,_,hb⟩ := cut_reflect hz (fun j => ho (i+j)) hl hn hc hf
    have hlt : 2^a (i+d) < 3^n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hr) hb
    have he := Nat.log_lt_of_lt_pow (by positivity) hlt
    have hc' := (cut_iff_credit h hp (i := i) (k := k) hm hmd).mp ⟨hl,hc⟩
    exact ⟨_,lag_credit_down hp hc' (by omega) (by omega)⟩

/-- One common tail works for every positive lag and every finite set
    of starts. No inverse histories occur in the resulting bound. -/
theorem cut_terminal_pack (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) :
    ∃ b : ℕ, ∀ d N : ℕ, 0 < d → ∀ S : Finset ℕ,
      (∀ i ∈ S, b ≤ i ∧ i+d < N) → (∀ i ∈ S, dyadLoss (x i) (x (i+d)) = 1) →
      (∑ i ∈ S, (Nat.log 3 (2^a (i+d)) + 3)) ≤ N-b := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  have hs := lag_error_summable h ho hi
  obtain ⟨b,hb⟩ := ((lag_tail_zero hs).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  refine ⟨b,?_⟩
  intro d N hd S hf hl
  apply lag_credit_pack hp hs hb S (fun i => Nat.log 3 (2^a (i+d)) + 2) hf
  intro i hmem
  exact cut_terminal_credit h ho hd (fun he => by have := hi he; omega) (hl i hmem)

end FormalDerivativeCollatz.Coupling
