import FormalDerivativeCollatz.FirstOneWord

/-! Reproduce a finite observation of one actual odd orbit by another
one which reaches one. The input perturbation is shared at all times. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {x a y b : ℕ → ℕ}

private theorem same_future_bits
    (hx : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hy : ∀ i, 2^b i*y (i+1) = 3*y i+1) (hu : ∀ i, Odd (y i))
    {i k : ℕ} (he : branchBlock b i k = branchBlock a i k) :
    y i ≡ x i [MOD 2^(k+1)] := by
  induction k generalizing i with
  | zero => rw [pow_one,Nat.ModEq,Nat.odd_iff.mp (hu _),Nat.odd_iff.mp (ho _)]
  | succ k ih =>
    rw [branchBlock,branchBlock,List.cons.injEq] at he
    have hp := (shortcut_odd_run (ho i) (hx i) (ho _)).1
    have ht := (ih he.2).mul_left' (2^a i)
    rw [← he.1,hy i,he.1,hx i,← pow_add] at ht
    apply modEq_of_mul_left_cancel (coprime_two_pow_three _).symm
    exact (Nat.ModEq.add_right_cancel' 1 ht).of_dvd (pow_dvd_pow 2 (by omega))

theorem first_one_shadow
    (hx : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (L k r B : ℕ) :
    ∃ y b : ℕ → ℕ, (∀ i, 2^b i*y (i+1) = 3*y i+1) ∧ (∀ i, Odd (y i)) ∧
      B < y 0 ∧ branchBlock b 0 (L+k) = branchBlock a 0 (L+k) ∧
      (∀ i ≤ L, y i ≡ x i [MOD 2^(k+1)*3^(r+i)]) ∧
      (∀ i ≤ L+k, y i ≠ 1) ∧ y (L+k+1) = 1 := by
  have hp := realizes_pos_of_odd _ _ (ho 0) (realizes_branchBlock x a hx ho 0 (L+k))
  obtain ⟨y,b,hy,hu,hB,hm,he,_,hn,ht⟩ := word_before_first_one hp r (x 0) B
  rw [branchBlock_length] at he hn ht
  refine ⟨y,b,hy,hu,hB,he,?_,hn,ht⟩
  have aux (i : ℕ) (hi : i ≤ L) : y i ≡ x i [MOD 3^(r+i)] ∧
      branchBlock b i (L+k-i) = branchBlock a i (L+k-i) := by
    induction i with
    | zero => simpa using And.intro hm he
    | succ i ih =>
      obtain ⟨hm',he'⟩ := ih (by omega)
      rw [show L+k-i = (L+k-i.succ)+1 by omega,branchBlock,branchBlock,List.cons.injEq] at he'
      refine ⟨?_,he'.2⟩
      apply modEq_of_mul_left_cancel ((coprime_two_pow_three (a i)).pow_right (r+i.succ))
      rw [← he'.1,hy i,he'.1,hx i,show r+i.succ = r+i+1 by omega,pow_succ']
      exact (hm'.mul_left' 3).add_right 1
  intro i hi
  obtain ⟨ht',he'⟩ := aux i hi
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    ((coprime_two_pow_three (k+1)).pow_right (r+i))).mp
    ⟨(same_future_bits hx ho hy hu he').of_dvd (pow_dvd_pow 2 (by omega)),ht'⟩

end FormalDerivativeCollatz
