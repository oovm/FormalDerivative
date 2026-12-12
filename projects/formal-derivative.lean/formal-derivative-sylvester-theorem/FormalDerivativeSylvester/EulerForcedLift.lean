import FormalDerivativeSylvester.EulerPairedCompression

/-!
# A failed supply at the least square forces another full square

No search over exponents is needed. If the geometric sum at a specific
prime fails the required membership test, that prime must divide the
square multiplier. This gives another divisor-sum test at the same V.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem scaled_bound {n k W : ℕ} (h0 : n*k ≠ 0)
    (he : sigma 1 (n*k) = W*k) :
    sigma 1 n ≤ W ∧ (sigma 1 n = W ↔ k = 1) := by
  by_cases hk : k = 1
  · subst k
    rw [mul_one, mul_one] at he
    exact ⟨he.le, iff_of_true he rfl⟩
  have hk0 := right_ne_zero_of_mul h0
  have hlt := sigma_scaled (left_ne_zero_of_mul h0) (by omega : 1 < k)
  rw [he] at hlt
  have h := Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨h.le, iff_of_false h.ne hk⟩

/-- Q can test either required supply or required non-supply. The new
test still uses the same outgoing factor V. -/
theorem forced_lift {A C T V v d q : ℕ} (h0 : A ≠ 0) (hs : IsSquare A)
    (hA : C*T = A) (hv : sigma 1 A = V*T) (hc : v^2*d = C) (hd : Squarefree d)
    (hq : q.Prime) (hne : (C*d).factorization q ≠ A.factorization q) :
    d*q^2 ∣ T ∧ sigma 1 (C*d*q^2) ≤ V*(d*q^2) ∧
      (sigma 1 (C*d*q^2) = V*(d*q^2) ↔ T = d*q^2) := by
  subst A
  obtain ⟨w,hw⟩ := square_remainder h0 hs hc hd
  have hmul : C*T = C*d*w^2 := by rw [hw, mul_assoc]
  have hz : C*d*w^2 ≠ 0 := by rwa [← hmul]
  have hwq : q ∣ w := by
    by_contra hn
    apply hne
    rw [hmul, Nat.factorization_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
        (show ¬ q ∣ w^2 from fun h => hn (hq.dvd_of_dvd_pow h)), add_zero]
  obtain ⟨u,hu⟩ := hwq
  have ht : T = d*q^2*u^2 := by rw [hw, hu, mul_pow, mul_assoc]
  have ha : C*T = C*d*q^2*u^2 := by rw [ht]; ring
  rw [ha] at h0 hv
  rw [ht, ← mul_assoc V] at hv
  obtain ⟨hle,heq⟩ := scaled_bound h0 hv
  refine ⟨⟨_,ht⟩,hle,heq.trans ?_⟩
  have hct : C*T ≠ 0 := by rwa [ha]
  have ht0 : d*q^2*u^2 ≠ 0 := by rw [← ht]; exact right_ne_zero_of_mul hct
  have hpos : 0 < d*q^2 := Nat.pos_of_ne_zero (left_ne_zero_of_mul ht0)
  rw [ht]
  exact ⟨fun h => by rw [h,mul_one], fun h => Nat.eq_of_mul_eq_mul_left hpos
    (h.trans (mul_one _).symm)⟩

/-- Detect a discrepancy for a prime of the actual supplier block,
with no equality assumption on the two exponent functions. -/
theorem failed_supply {p M q C T V v d : ℕ} (hM : M ≠ 0)
    (hq : q ∈ suppliers p M)
    (hs : IsSquare (block M (suppliers p M)))
    (hA : C*T = block M (suppliers p M))
    (hv : sigma 1 (block M (suppliers p M)) = V*T)
    (hc : v^2*d = C) (hd : Squarefree d)
    (hfail : ¬ p ∣ sigma 1 (q ^ (C*d).factorization q)) :
    d*q^2 ∣ T ∧ sigma 1 (C*d*q^2) ≤ V*(d*q^2) ∧
      (sigma 1 (C*d*q^2) = V*(d*q^2) ↔ T = d*q^2) := by
  have hAB := split_blocks p hM
  have hz : block M (suppliers p M) * block M (others p M) ≠ 0 := by rwa [hAB]
  obtain ⟨hqm,hsup⟩ := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqa : q ∣ block M (suppliers p M) := dvd_trans (dvd_pow_self _
    (hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hqm)).ne')
    (Finset.dvd_prod_of_mem (fun r => r ^ M.factorization r) hq)
  have hqb : ¬ q ∣ block M (others p M) := fun h =>
    hqp.ne_one (Nat.eq_one_of_dvd_coprimes (disjoint_blocks p M) hqa h)
  apply forced_lift (left_ne_zero_of_mul hz) hs hA hv hc hd hqp
  intro he
  apply hfail
  have hfact := congrArg (fun n : ℕ => n.factorization q) hAB
  change (block M (suppliers p M) * block M (others p M)).factorization q =
    M.factorization q at hfact
  rw [Nat.factorization_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqb, add_zero] at hfact
  rwa [he,hfact]

end FormalDerivativeSylvester.EulerSupplier
