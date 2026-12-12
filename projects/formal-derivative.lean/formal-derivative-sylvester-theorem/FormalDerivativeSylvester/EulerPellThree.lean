import FormalDerivativeSylvester.EulerAllMax

/-!
# The exceptional prime base three

Modulo three, the first coordinate vanishes only at indices 3k+1.
There the triple-index identity factors the coordinate into two odd
neighbours of 2 X_k. Both cannot be nontrivial powers of three.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem pell_three_norm (n : ℕ) :
    3*(pellPair 2 n).1^2 = 2*(pellPair 2 n).2^2+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pell_step]
    dsimp only
    linear_combination ih

theorem pell_three_index {n : ℕ} (h : 3 ∣ (pellPair 2 n).1) : ∃ k, n = 3*k+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 3
    · interval_cases n
      · exact (show ¬ 3 ∣ (pellPair 2 0).1 by decide) h |>.elim
      · exact ⟨0,rfl⟩
      · exact (show ¬ 3 ∣ (pellPair 2 2).1 by decide) h |>.elim
    obtain ⟨i,hi⟩ : ∃ i, n = i+(2*1+1) := ⟨n-3,by omega⟩
    rw [hi, pell_shift, show pellPair 2 1 = (9,11) by decide] at h
    dsimp only at h
    have hd : 3 ∣ (pellPair 2 i).1 := by
      norm_num at h
      omega
    obtain ⟨k,hk⟩ := ih i (by omega) hd
    exact ⟨k+1,by omega⟩

theorem pell_three_triple (k : ℕ) :
    let x := (pellPair 2 k).1
    (pellPair 2 (3*k+1)).1 = 3*x*(2*x-1)*(2*x+1) := by
  dsimp only
  have hpos : 0 < (pellPair 2 k).1 := by
    by_cases hk : k = 0
    · subst k; decide
    · have := pell_first_large (by decide : 0 < 2) (Nat.pos_of_ne_zero hk)
      omega
  rw [show 3*k+1 = k+(2*k+1) by omega, pell_shift]
  dsimp only
  have hh := Nat.sub_add_cancel (show 1 ≤ 2*(pellPair 2 k).1 by omega)
  have hnorm := pell_three_norm k
  have he : (2*(pellPair 2 k).1-1)*(2*(pellPair 2 k).1+1)+1 =
      4*(pellPair 2 k).1^2 := by
    generalize 2*(pellPair 2 k).1-1 = d at hh ⊢
    nlinarith
  rw [mul_assoc (3*(pellPair 2 k).1)]
  linear_combination 3*(pellPair 2 k).1*hnorm.symm + 3*(pellPair 2 k).1*he.symm

theorem pell_three_only {m n : ℕ} (hm : 0 < m) (hx : (pellPair 2 n).1 = 3^m) :
    n = 1 ∧ m = 2 := by
  obtain ⟨k,hk⟩ := pell_three_index (n := n) (by rw [hx]; exact dvd_pow_self _ hm.ne')
  subst n
  by_cases h0 : k = 0
  · subst k
    have he : 3^2 = 3^m := hx
    exact ⟨rfl, (Nat.pow_right_injective (by decide : 2 ≤ 3) he).symm⟩
  have hbig := pell_first_large (by decide : 0 < 2) (Nat.pos_of_ne_zero h0)
  rw [pell_three_triple] at hx
  let x := (pellPair 2 k).1
  have h3 : ∀ d : ℕ, 1 < d → d ∣ 3^m → 3 ∣ d := by
    intro d hd hh
    obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hh
    rw [hb]
    exact dvd_pow_self _ (by intro h; rw [h,pow_zero] at hb; omega)
  have h1 := h3 (2*x-1) (by unfold x; omega)
    (by rw [← hx]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h2 := h3 (2*x+1) (by unfold x; omega) (by rw [← hx]; exact dvd_mul_left _ _)
  unfold x at h1 h2
  omega

end FormalDerivativeSylvester.EulerSupplier
