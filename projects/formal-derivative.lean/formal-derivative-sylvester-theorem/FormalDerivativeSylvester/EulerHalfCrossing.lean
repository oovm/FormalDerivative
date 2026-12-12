import FormalDerivativeSylvester.EulerClosedGroup

/-!
# The two halves cannot both keep all their residual factors

Each half exceeds or equals p^(j-1). Closure would require at least
j units of the Euler exponent on each side, out of only 2j-1.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- A crossing in one of the two directions, without a squarefreeness
hypothesis, a single large supplier, or any restriction on the order of 2. -/
theorem half_crossing {p a j M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (hj : 1 < j) (hM : M ≠ 0) (ho : Odd M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    (∃ q ∈ M.primeFactors, q ∣ p^j+1 ∧
      ∃ u ∈ M.primeFactors, ¬ u ∣ p^j+1 ∧ u ∣ residual p M q) ∨
    (∃ q ∈ M.primeFactors, ¬ q ∣ p^j+1 ∧
      ∃ u ∈ M.primeFactors, u ∣ p^j+1 ∧ u ∣ residual p M q) := by
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  let L := ∑ i ∈ Finset.range j, p^i
  obtain ⟨k,hk⟩ := (show Odd (p^j) from (hp.odd_of_ne_two hp2).pow)
  let C := k+1
  have hC : p^j+1 = 2*C := by unfold C; omega
  have he : sigma 1 (p^a) = (p^j+1) * L := by
    unfold L
    rw [sigma_one_apply_prime_pow hp, ha, two_mul, Finset.sum_range_add,
      add_mul, one_mul, Finset.mul_sum]
    simp_rw [pow_add]
    rw [add_comm]
  have hprod : C * L * (∏ q ∈ M.primeFactors, residual p M q) = M := by
    have h := (common_factor hp hao hp2 hpm hσ).2
    rw [he, hC, mul_assoc 2 C L, mul_assoc 2] at h
    rw [residual_product hp hao hp2 hM hpm hσ]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hlow : 1 < p^(j-1) := one_lt_pow₀ hp.one_lt (by omega)
  have hcl : p^(j-1) ≤ C := by
    have hpow : p^j = p^(j-1)*p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    nlinarith [hp.two_le]
  have hll : p^(j-1) ≤ L :=
    Finset.single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show j-1 < j by omega))
  have hlarge : ∀ {T : Finset ℕ} {D : ℕ}, T ⊆ M.primeFactors → p^(j-1) ≤ D →
      D ∣ C*L → (∀ u ∈ M.primeFactors, u ∣ D → u ∈ T) →
      (∀ q ∈ T, ∀ u ∈ M.primeFactors, u ∣ residual p M q → u ∈ T) →
      j ≤ ∑ q ∈ T, supplyAt p M q := by
    intro T D ht hl hd hs hclosed
    have hdiv : D * (∏ q ∈ M.primeFactors, residual p M q) ∣ M :=
      dvd_trans (mul_dvd_mul_right hd _) (dvd_of_eq hprod)
    have hgt := closed_group_cost hM ht (hlow.trans_le hl) hdiv hs hclosed
    by_contra hn
    exact hgt.not_ge ((Nat.pow_le_pow_right hp.pos (show (∑ q ∈ T, supplyAt p M q) ≤ j-1
      by omega)).trans hl)
  by_contra hn
  have hleft := hlarge (Finset.filter_subset (fun q => q ∣ p^j+1) M.primeFactors)
    hcl (dvd_mul_right C L) (fun u hu hd => Finset.mem_filter.mpr
      ⟨hu, by rw [hC]; exact dvd_mul_of_dvd_right hd _⟩) (by
        intro q hq u hu hd
        obtain ⟨hq,hplus⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hu,by
          by_contra h
          exact hn (Or.inl ⟨q,hq,hplus,u,hu,h,hd⟩)⟩)
  have hright := hlarge (Finset.filter_subset (fun q => ¬ q ∣ p^j+1) M.primeFactors)
    hll (dvd_mul_left L C) (by
      intro u hu hd
      refine Finset.mem_filter.mpr ⟨hu,?_⟩
      intro hd'
      have hg := geom_sum_mul_add (p-1) j
      rw [Nat.sub_add_cancel hp.one_lt.le] at hg
      rw [← hg, add_assoc, Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)] at hd'
      have h2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hu)
        Nat.prime_two).mp hd'
      exact ho.not_two_dvd_nat (h2 ▸ Nat.dvd_of_mem_primeFactors hu)) (by
        intro q hq u hu hd
        obtain ⟨hq,hminus⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hu,fun h => hn (Or.inr ⟨q,hq,hminus,u,hu,h,hd⟩)⟩)
  have hb := Nat.add_le_add hleft hright
  rw [Finset.sum_filter_add_sum_filter_not, total_supply hp hao hp2 hM hpm hσ] at hb
  omega

end FormalDerivativeSylvester.EulerSupplier
