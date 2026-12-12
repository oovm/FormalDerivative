import FormalDerivativeSylvester.EulerTwoLengths

/-!
# Length restrictions at actual sources

The local statements do not assume squarefreeness of the common
factor. Under squarefreeness, a length other than a prime or a prime
square requires a different pure source with prime length.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_source_prime_length {p M q b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : IsSquare M) (hq : q ∈ M.primeFactors) (hb : sigma 1 (q^M.factorization q) = p^b) :
    (M.factorization q+1).Prime := by
  obtain ⟨hqp,hd,hM⟩ := Nat.mem_primeFactors.mp hq
  have hpos := hqp.factorization_pos_of_dvd hM hd
  rw [sigma_one_apply_prime_pow hqp] at hb
  exact pure_row_length hp hp2 hqp.one_lt (by omega : 1 < M.factorization q+1)
    (Nat.isSquare_iff_even_factorization.mp hsq q hqp).add_one hb

theorem single_target_shape {p M q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : IsSquare M) (hq : q ∈ M.primeFactors) (hr : (residual p M q).Prime) :
    (M.factorization q+1).Prime ∨ ∃ t : ℕ, t.Prime ∧ M.factorization q+1 = t^2 := by
  obtain ⟨hqp,hd,hM⟩ := Nat.mem_primeFactors.mp hq
  have hpos := hqp.factorization_pos_of_dvd hM hd
  have he := (residual_eq p M q).symm
  rw [sigma_one_apply_prime_pow hqp] at he
  exact prime_row_length_shape hp hp2 hqp.one_lt (by omega : 1 < M.factorization q+1)
    (Nat.isSquare_iff_even_factorization.mp hsq q hqp).add_one hr he

theorem irregular_length_pure {p a j M q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (hq : q ∈ M.primeFactors) (hc : ¬ (M.factorization q+1).Prime)
    (hns : ¬ ∃ t : ℕ, t.Prime ∧ M.factorization q+1 = t^2) :
    p < j^3 ∧ ∃ r ∈ M.primeFactors, r ≠ q ∧ r ∣ j ∧ (M.factorization r+1).Prime ∧
      ∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b := by
  obtain ⟨hlt,h⟩ := composite_length_alternative hp h5 ha ho hsq hpm hσ hG hq hc
  rcases h with ⟨r,hr,hd,b,hb⟩ | ⟨_,hprime⟩
  · have hlen := pure_source_prime_length hp (by omega) hsq hr hb
    exact ⟨hlt,r,hr,fun h => hc (h ▸ hlen),hd,hlen,b,hb⟩
  · exact (hns ((single_target_shape hp (by omega) hsq hq hprime).resolve_left hc)).elim

end FormalDerivativeSylvester.EulerSupplier
