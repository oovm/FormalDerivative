import FormalDerivativeSylvester.EulerLengthOverlap

/-!
# A row escaping the length of a specified first-block source

For any prime t dividing the length at q, an escaping row has base
one modulo t but length not divisible by t. The same source q works
for every t, including the Euler prime.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem length_escape {p a M q t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (hq : q ∈ M.primeFactors) (hd : q ∣ p+1) (hlt : q < p)
    (ht : t.Prime) (hl : t ∣ M.factorization q+1) :
    ∃ r ∈ M.primeFactors, t ∣ r-1 ∧ ¬ t ∣ M.factorization r+1 := by
  by_contra! hret
  have ht2 : t ≠ 2 := by
    rintro rfl
    exact (Nat.isSquare_iff_even_factorization.mp hsq q
      (Nat.prime_of_mem_primeFactors hq)).add_one.not_two_dvd_nat hl
  by_cases htp : t = p
  · subst t
    have h1 := hp.one_lt
    have hq1 := (Nat.prime_of_mem_primeFactors hq).one_lt
    obtain ⟨u,hu,_,_,hs,_⟩ := length_overlap hp ht2 ha hpm hσ hp ht2
      (fun h => by have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) h; omega) hq
      (fun h => by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) h; omega) hl hret
    exact Nat.squarefree_iff_prime_squarefree.mp hG u (Nat.prime_of_mem_primeFactors hu)
      (by rwa [← sq])
  · have hs := length_square (j := 1) hp hp4 ha ho hsq hpm hσ ht ht2 htp hq
      (by simpa using hd) hl hret
    exact Nat.squarefree_iff_prime_squarefree.mp hG t ht (by rwa [← sq])

theorem no_common_prime_length {p a M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (t : ℕ) (ht : t.Prime) : ∃ r ∈ M.primeFactors, ¬ t ∣ M.factorization r+1 := by
  obtain ⟨q,hq,hd,hlt⟩ := first_plus_source hp hp4 ha hM hpm hσ
  by_cases hl : t ∣ M.factorization q+1
  · obtain ⟨r,hr,_,hn⟩ := length_escape hp hp4 ha ho hsq hpm hσ hG hq hd hlt ht hl
    exact ⟨r,hr,hn⟩
  exact ⟨q,hq,hl⟩

/-- At length three the local alternative needs only 9 not dividing G.
The witness is either the prescribed first-block source or a base
one modulo three. -/
theorem third_escape {p a M q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hn : ¬ 3^2 ∣ (sigma 1 M).gcd M)
    (hq : q ∈ M.primeFactors) (hd : q ∣ p+1) :
    ∃ r ∈ M.primeFactors, (r = q ∨ 3 ∣ r-1) ∧ ¬ 3 ∣ M.factorization r+1 ∧
      4 ≤ M.factorization r ∧ r^4 ∣ M := by
  have hw : ∃ r ∈ M.primeFactors, (r = q ∨ 3 ∣ r-1) ∧ ¬ 3 ∣ M.factorization r+1 := by
    by_contra! h
    exact hn (length_square (j := 1) hp hp4 ha ho hsq hpm hσ Nat.prime_three (by decide)
      (by omega) hq (by simpa using hd) (h q hq (Or.inl rfl)) (fun r hr ht => h r hr (Or.inr ht)))
  obtain ⟨r,hr,hs,hl⟩ := hw
  obtain ⟨hrp,hrd,hM⟩ := Nat.mem_primeFactors.mp hr
  have hpos := hrp.factorization_pos_of_dvd hM hrd
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq r hrp)
  have h4 : 4 ≤ M.factorization r := by omega
  exact ⟨r,hr,hs,hl,h4,(hrp.pow_dvd_iff_le_factorization hM).mpr h4⟩

end FormalDerivativeSylvester.EulerSupplier
