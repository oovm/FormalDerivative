import FormalDerivativeSylvester.EulerPrimeLength

/-!
# Missing maxima of local residuals

A prime t with t-1 a power of two cannot be the largest residual prime
unless t divides p-1. In fact the obstruction only needs coprimality of
t-1 with the actual length in that row.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- When t-1 is coprime to the length, a hit at t forces t to divide
the length itself and therefore forces a larger hit in the same row. -/
theorem coprime_length_rise {q e t : ℕ} (hq : q.Prime) (ht : t.Prime)
    (ht2 : t ≠ 2) (hc : (t-1).Coprime (e+1)) (hd : t ∣ sigma 1 (q^e)) :
    t ∣ e+1 ∧ ∃ r : ℕ, r.Prime ∧ t ∣ r-1 ∧ t < r ∧ r ∣ sigma 1 (q^e) := by
  let : Fact t.Prime := ⟨ht⟩
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq] at hg
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (q : ZMod t)^(e+1) = 1 := by
    rw [← Nat.cast_pow, ← hg, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add, Nat.cast_one]
  have hn : (q : ZMod t) ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.succ_ne_zero _)] at he
    exact zero_ne_one he
  have h1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)) (orderOf_dvd_of_pow_eq_one he))
  have hl : t ∣ e+1 := by
    rw [sigma_one_apply_prime_pow hq, Nat.cast_sum] at hz
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [h1] using hz
  exact ⟨hl,prime_length_witness hq ht ht2 hl⟩

/-- This formulation allows all row lengths, including those at sources
which do not supply p. -/
def ExcludedMax (p t : ℕ) : Prop :=
  t.Prime ∧ t ≠ 2 ∧ (∃ k : ℕ, t-1 = 2^k) ∧ ¬ t ∣ p-1

theorem residual_rise {p M q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : t.Prime) (ht2 : t ≠ 2) (hn : ¬ t ∣ p-1)
    (hc : (t-1).Coprime (M.factorization q + 1)) (hd : t ∣ residual p M q) :
    ∃ r ∈ (residual p M q).primeFactors, t ∣ r-1 ∧ t < r := by
  have hs : t ∣ sigma 1 (q^M.factorization q) :=
    dvd_trans hd (Nat.ordCompl_dvd _ _)
  obtain ⟨_,r,hr,hrt,hlt,hd'⟩ := coprime_length_rise hq ht ht2 hc hs
  have hne : r ≠ p := fun he => hn (he ▸ hrt)
  have hl := ((Nat.coprime_primes hr hp).mpr hne).pow_right
    ((sigma 1 (q^M.factorization q)).factorization p)
  rw [← residual_eq p M q] at hd'
  have h0 := (sigma_pos 1 _ (pow_ne_zero (M.factorization q) hq.ne_zero)).ne'
  rw [← residual_eq p M q] at h0
  exact ⟨r,Nat.mem_primeFactors.mpr
    ⟨hr,hl.dvd_of_dvd_mul_left hd',right_ne_zero_of_mul h0⟩,hrt,hlt⟩

theorem residual_max_allowed {p M q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hev : Even (M.factorization q)) (ht : t ∈ (residual p M q).primeFactors)
    (hmax : ∀ r ∈ (residual p M q).primeFactors, r ≤ t) : ¬ ExcludedMax p t := by
  rintro ⟨htp,ht2,⟨k,hk⟩,hn⟩
  have hc : (t-1).Coprime (M.factorization q + 1) := by
    rw [hk]
    exact (Nat.coprime_two_left.mpr hev.add_one).pow_left k
  obtain ⟨r,hr,_,hlt⟩ := residual_rise hp hq htp ht2 hn hc (Nat.dvd_of_mem_primeFactors ht)
  exact hlt.not_ge (hmax r hr)

end FormalDerivativeSylvester.EulerSupplier
