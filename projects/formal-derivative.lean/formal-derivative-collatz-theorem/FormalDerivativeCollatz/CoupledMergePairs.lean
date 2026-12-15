import FormalDerivativeCollatz.CoupledMergeGaps

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

noncomputable def pairStarts (h : ℕ) : Finset (ℕ → ℕ) :=
  {fun x => x, fun x => x+h, fun x => 9*x-1, fun x => 9*(x+h)-1}

theorem pairStarts_card (h : ℕ) : (pairStarts h).card ≤ 4 := by
  unfold pairStarts
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ (card_singleton _).le)))))

theorem pairStarts_inj (h : ℕ) {S : Finset ℕ} (f : ℕ → ℕ) (hf : f ∈ pairStarts h) :
    Set.InjOn f ↑S := by
  simp only [pairStarts,mem_insert,mem_singleton] at hf
  intro x _ y _ he
  rcases hf with rfl|rfl|rfl|rfl <;> dsimp at he <;> omega

theorem pack_same_gap (S : Finset ℕ) (k L C D t : ℕ) (hl : 0 < L)
    (hs : ∀ x ∈ S, x < 2^k*(L*C)) (hh : L*C ≤ D) (hd : 2^k*1000^2 ≤ D^2)
    (hbig : 2^k*C + L*((k+1)^2)*(t*((4*(k+1)+1)^2*D)) < S.card) :
    ∃ d i j : ℕ, ∃ A ⊆ S, 0 < d ∧ d < L ∧ t < A.card ∧
      (∀ x ∈ A, x+2^k*d ∈ S ∧ oddSteps k x = i ∧ oddSteps k (9*x-1) = j) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x%2^k ≠ y%2^k ∧
        ∀ f ∈ pairStarts (2^k*d), ∀ g ∈ pairStarts (2^k*d),
        ∀ l ≤ k, ∀ m ≤ k, shortcut^[l] (f x) ≠ shortcut^[m] (g y) := by
  obtain ⟨d,i,j,U,hus,hpos,hlt,hcard,hpair⟩ := same_gap_slopes S k L C _ hl hs hbig
  obtain ⟨A,hau,hb,hsep⟩ := pack_orbits U (pairStarts (2^k*d)) k (L*C) D
    (fun x hx => hs x (hus hx)) hd hh (pairStarts_inj _)
  refine ⟨d,i,j,A,hau.trans hus,hpos,hlt,?_,fun x hx => hpair x (hau hx),hsep⟩
  by_contra! he
  have hw := Nat.add_le_add_right (Nat.mul_le_mul_right (k+1) (pairStarts_card (2^k*d))) 1
  exact (not_lt.mpr (hb.trans (Nat.mul_le_mul he (Nat.mul_le_mul_right D
    (Nat.pow_le_pow_left hw 2))))) hcard

end FormalDerivativeCollatz.Coupling
