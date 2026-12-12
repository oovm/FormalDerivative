import FormalDerivativeSzpiro.FreyPowers

/-! At X ≡ 1 the divided difference of X^k is k modulo p.
Apply it to both factorizations of the same exponent n(p-1). -/
namespace FormalDerivative.Szpiro.FreyPowers

theorem tangent_sum {p x : ℕ} (hx : 1 ≤ x) (h : p ∣ x-1) (k : ℕ) :
    (∑ i ∈ Finset.range k, x^i) ≡ k [MOD p] := by
  have h1 := ((Nat.modEq_iff_dvd' hx).mpr h).symm
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using h1.pow k)

theorem square_lift_iff {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (h : p ∣ x-1)
    (k : ℕ) : p^2 ∣ x^k-1 ↔ p ∣ k ∨ p^2 ∣ x-1 := by
  have hsum := (tangent_sum hx h k).dvd_iff (dvd_refl p)
  have he := geom_sum_mul_add (x-1) k
  rw [Nat.sub_add_cancel hx] at he
  have hfac : x^k-1 = (∑ i ∈ Finset.range k, x^i) * (x-1) := by omega
  rw [hfac]
  obtain ⟨a,ha⟩ := h
  rw [ha, mul_left_comm _ p a, sq, Nat.mul_dvd_mul_iff_left hp.pos,
    Nat.mul_dvd_mul_iff_left hp.pos, hp.dvd_mul, hsum]

theorem repeated_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ 6^n-1) :
    p^2 ∣ 6^n-1 ↔ p ∣ n ∨ p^2 ∣ 6^(p-1)-1 := by
  have hp1 := hp.one_lt
  have hpos (j : ℕ) : 1 ≤ 6^j := Nat.one_le_pow _ _ (by decide)
  have h6 : ¬ p ∣ 6 := by
    intro hd
    have hpow := dvd_pow hd hn
    exact hp.not_dvd_one (((Nat.modEq_iff_dvd' (hpos n)).mpr h).dvd_iff
      (dvd_refl p) |>.mpr hpow)
  have hF : p ∣ 6^(p-1)-1 :=
    (Nat.modEq_iff_dvd' (hpos (p-1))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h6).symm).symm
  have hleft := square_lift_iff hp (hpos n) h (p-1)
  have hright := square_lift_iff hp (hpos (p-1)) hF n
  have hnp : ¬ p ∣ p-1 := fun hd => by
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hd
    omega
  rw [← pow_mul, or_iff_right hnp, Nat.mul_comm] at hleft
  rw [← pow_mul] at hright
  exact hleft.symm.trans hright

/-- The one-fold part sees exactly the primes passing both first-order tests. -/
theorem once_eq_tangent (n : ℕ) (hn : n ≠ 0) :
    once (6^n-1) = ∏ p ∈ (6^n-1 : ℕ).primeFactors with
      (¬ p ∣ n) ∧ (¬ p^2 ∣ 6^(p-1)-1), p := by
  unfold once
  apply Finset.prod_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro p hp
  obtain ⟨hp,h,h0⟩ := Nat.mem_primeFactors.mp hp
  have h1 := (hp.dvd_iff_one_le_factorization h0).mp h
  rw [← not_or, ← repeated_iff hp hn h, hp.pow_dvd_iff_le_factorization h0]
  omega

end FormalDerivative.Szpiro.FreyPowers
