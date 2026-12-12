import FormalDerivativeSzpiro.IntegralTangent

/-! A single exponent defeats all bounded nonzero integral readings at six.
The exponent is selected before the derivative, without testing Wieferich primes. -/
namespace FormalDerivative.Szpiro.FreyPowers

def testExponent (p : ℕ) : ℕ := (p-1) * p^(p-1)

theorem testExponent_ge {p : ℕ} (hp : p.Prime) : p-1 ≤ testExponent p :=
  Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)

theorem prime_forced {p : ℕ} (hp : p.Prime) (hp6 : 6 < p)
    {D : ℕ → ℤ} (hD : Leibniz D)
    (hb : D (value (testExponent p)) = D (6^testExponent p)) :
    p ∣ (D 6).natAbs := by
  by_cases h₀ : D 6 = 0
  · simp [h₀]
  have hl := testExponent_ge hp
  have hn : 0 < testExponent p := by omega
  have h6 := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) hp6
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h6).symm
  have hd : p ∣ value (testExponent p) := by
    unfold value testExponent
    rw [pow_mul]
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).mp
    simpa only [one_pow] using hF.symm.pow (p^(p-1))
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(value_pos hn).ne'⟩
  have he : (testExponent p).factorization p = p-1 := by
    have hp0 : 0 < p-1 := by omega
    have hz := Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt hp0 (show p-1 < p by omega))
    rw [testExponent, Nat.factorization_mul hp0.ne' (pow_ne_zero _ hp.ne_zero),
      Finsupp.add_apply, hz, hp.factorization_pow, Finsupp.single_eq_same, zero_add]
  have hs := order_split hn hm
  obtain ⟨hw,hrestore⟩ := hD.order_at_base hn hb hm h₀
  apply (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr h₀)).mpr
  by_cases h : (value (p-1)).factorization p - 1 = 0
  · have hmul : (value (testExponent p)).factorization p = p := by omega
    have := hrestore (dvd_of_eq hmul.symm)
    omega
  · omega

theorem defeats_bounded (K : ℕ) :
    ∃ n : ℕ, K < n ∧ ∀ D : ℕ → ℤ, Leibniz D → D (value n) = D (6^n) →
      D 6 ≠ 0 → K < (D 6).natAbs := by
  obtain ⟨p,hpK,hp⟩ := Nat.exists_infinite_primes (K+7)
  have hl := testExponent_ge hp
  refine ⟨testExponent p,by omega,?_⟩
  intro D hD hb h₀
  exact lt_of_lt_of_le (by omega : K < p)
    (Nat.le_of_dvd (Int.natAbs_pos.mpr h₀) (prime_forced hp (by omega) hD hb))

/-- Even eventual balance forces a fixed derivative to vanish at the base. -/
theorem Leibniz.eventually_zero {D : ℕ → ℤ} (hD : Leibniz D) {N : ℕ}
    (hb : ∀ n : ℕ, N < n → D (value n) = D (6^n)) : D 6 = 0 := by
  by_contra h₀
  obtain ⟨n,hn,h⟩ := defeats_bounded (max N (D 6).natAbs)
  exact (not_lt.mpr (le_max_right N _)) (h D hD (hb n (by omega)) h₀)

end FormalDerivative.Szpiro.FreyPowers
