import FormalDerivativeSylvester.EulerDirectOrder

/-!
# A simultaneous constraint on every directly returning Euler factor

The product retains one extra copy of each distinct prime. In particular,
when there is no opposite block, the entire product must divide j.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- Combine bounds on distinct prime powers without requiring a ring. -/
theorem prime_powers_dvd {S : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hp : ∀ q ∈ S, Nat.Prime q) (hd : ∀ q ∈ S, q ^ f q ∣ n) :
    (∏ q ∈ S, q ^ f q) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have hc : Nat.Coprime (q ^ f q) (∏ r ∈ S, r ^ f r) := by
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      have hne : q ≠ r := by rintro rfl; exact hq hr
      exact (((Nat.coprime_primes (hp q (Finset.mem_insert_self _ _))
        (hp r (Finset.mem_insert_of_mem hr))).mpr hne).pow_left _).pow_right _
    exact hc.mul_dvd_of_dvd_of_dvd (hd q (Finset.mem_insert_self _ _))
      (ih (fun r hr => hp r (Finset.mem_insert_of_mem hr))
        (fun r hr => hd r (Finset.mem_insert_of_mem hr)))

/-- The product is over the actual suppliers that divide D. -/
theorem direct_product {p a j M D : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hD : 2*D = p+1) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hT : Squarefree ((sigma 1 (block M (suppliers p M))).gcd (block M (suppliers p M)))) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    (∏ q ∈ D.primeFactors ∩ suppliers p M, q ^ (D.factorization q + 1)) ∣
      j * (sigma 1 B).gcd A := by
  let A := block M (suppliers p M)
  let B := block M (others p M)
  have hz : A*B ≠ 0 := by rw [show A*B=M from split_blocks p hM]; exact hM
  have hX := (Nat.gcd_pos_of_pos_right (sigma 1 B)
    (Nat.pos_of_ne_zero (left_ne_zero_of_mul hz))).ne'
  have hj : j ≠ 0 := by omega
  apply prime_powers_dvd
  · exact fun _ hq => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1
  · intro q hq
    obtain ⟨hd,hs⟩ := Finset.mem_inter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hd
    have hqd := Nat.dvd_of_mem_primeFactors hd
    have hq2 : q ≠ 2 := by
      intro he
      rw [he] at hqd
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    rw [hqp.pow_dvd_iff_le_factorization (mul_ne_zero hj hX),
      Nat.factorization_mul hj hX, Finsupp.add_apply]
    exact (direct_transfer_cost hp (by omega) ha hD hM hsq hpm hσ hs hq2 hqd hT).1

/-- Without non-suppliers, equality of the square test requires the
whole first Euler block times its radical to divide the half-length. -/
theorem empty_opposite {p a j M D : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hD : 2*D = p+1) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hT : Squarefree ((sigma 1 (block M (suppliers p M))).gcd (block M (suppliers p M))))
    (hB : others p M = ∅) :
    D * (∏ q ∈ D.primeFactors, q) ∣ j := by
  have h := direct_product hp hp4 ha hD hM hsq hpm hσ hT
  obtain ⟨H,_,hd,_,_,hm⟩ := euler_balance hp ha hD hpm hσ
  have hsub : D.primeFactors ⊆ suppliers p M := by
    intro q hq
    have hqm := Nat.primeFactors_mono (dvd_trans hd hm) hM hq
    apply Finset.mem_filter.mpr
    refine ⟨hqm,?_⟩
    by_contra hn
    have : q ∈ others p M := Finset.mem_filter.mpr ⟨hqm,hn⟩
    simp [hB] at this
  dsimp only at h
  rw [Finset.inter_eq_left.mpr hsub, hB] at h
  have h1 : block M ∅ = 1 := by simp [block]
  have hs1 : sigma 1 1 = 1 := by rw [sigma_one_apply]; simp
  rw [h1, hs1, Nat.gcd_one_left, mul_one] at h
  simp_rw [pow_succ] at h
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization (by omega : D ≠ 0)] at h
  exact h

end FormalDerivativeSylvester.EulerSupplier
