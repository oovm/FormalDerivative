import FormalDerivativeSylvester.EulerPureProduct

/-!
# The mixed suppliers collectively supply at least the half-length

When the internal factor is squarefree, *all* pure suppliers together
fall short of p^j. No individual mixed factor is presumed to reach p^j.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

noncomputable def mixed (p M : ℕ) : Finset ℕ := by
  classical
  exact (suppliers p M).filter (fun q => ¬ ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b)

private theorem cube_lt_power {p : ℕ} (hp : 5 ≤ p) (j : ℕ) : j^3 < p^j := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp j)
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : 2 ≤ j
    · rw [pow_succ 5 j]
      have ht : (j+1)^3 ≤ 5*j^3 := by
        have h' := Nat.zero_le (j-2)
        have he : j = (j-2)+2 := by omega
        generalize j-2 = k at he h'
        rw [he]
        nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
      omega
    · interval_cases j <;> decide

/-- All local divisor sums with at least one prime besides p and a
positive p-valuation, taken on the actual prime powers of M. -/
theorem mixed_half {p a j M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree ((sigma 1 M).gcd M)) :
    p^j ∣ sigma 1 (block M (mixed p M)) := by
  classical
  let pure := fun q : ℕ => ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b
  let S := (suppliers p M).filter pure
  have hsub : suppliers p M ⊆ M.primeFactors := Finset.filter_subset _ _
  have hs : S ⊆ M.primeFactors := (Finset.filter_subset _ _).trans hsub
  have ht : mixed p M ⊆ M.primeFactors := (Finset.filter_subset _ _).trans hsub
  have hlt : sigma 1 (block M S) < p^j := by
    have h := pure_product (w := 1) hp h5 ha hM ho hsq hpm hσ
      (by simp) hG hs (fun q hq => (Finset.mem_filter.mp hq).2)
    rw [one_pow, mul_one] at h
    exact lt_of_le_of_lt h (cube_lt_power h5 _)
  have hab : block M (suppliers p M) * block M (others p M) = M := split_blocks p hM
  have hc : p.Coprime (sigma 1 (block M (others p M))) := by
    rw [block_sigma (show others p M ⊆ M.primeFactors from Finset.filter_subset _ _)]
    exact Nat.coprime_prod_right_iff.mpr (fun r hr =>
      hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2)
  have hdiv : p^a ∣ sigma 1 (block M S) * sigma 1 (block M (mixed p M)) := by
    rw [block_sigma hs, block_sigma ht]
    change p^a ∣ (∏ q ∈ (suppliers p M).filter pure, sigma 1 (q^M.factorization q)) *
      ∏ q ∈ (suppliers p M).filter (fun q => ¬ pure q), sigma 1 (q^M.factorization q)
    rw [Finset.prod_filter_mul_prod_filter_not, ← block_sigma hsub]
    apply (hc.pow_left a).dvd_of_dvd_mul_right
    rw [← isMultiplicative_sigma.map_mul_of_coprime (disjoint_blocks p M), hab,
      (common_factor hp (Nat.odd_iff.mpr (by omega)) (by omega) hpm hσ).1]
    exact dvd_mul_right _ _
  by_cases hz : sigma 1 (block M (mixed p M)) = 0
  · rw [hz]; exact dvd_zero _
  have hs0 : sigma 1 (block M S) ≠ 0 := by
    refine (sigma_pos 1 _ ?_).ne'
    exact Finset.prod_ne_zero_iff.mpr (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero)
  have hn : ¬ p^j ∣ sigma 1 (block M S) := fun h =>
    hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) h)
  rw [hp.pow_dvd_iff_le_factorization hs0] at hn
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hs0 hz),
    Nat.factorization_mul hs0 hz, Finsupp.add_apply] at hdiv
  rw [hp.pow_dvd_iff_le_factorization hz]
  omega

end FormalDerivativeSylvester.EulerSupplier
