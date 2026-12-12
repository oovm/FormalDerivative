import FormalDerivativeSylvester.EulerLengthPlus

/-!
# Two different sources returning to a prescribed prime

Away from p-1, two applications of the prime length lemma suffice.
When the length divides p-1 and a+1, the two sources come from the
Euler row itself. Neither argument requires the common factor to be
squarefree.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem length_pair_away {p a M q t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t.Prime) (ht2 : t ≠ 2) (hn : ¬ t ∣ p-1)
    (hq : q ∈ M.primeFactors) (hl : t ∣ M.factorization q+1)
    (hret : ∀ r ∈ M.primeFactors, t ∣ r-1 → t ∣ M.factorization r+1) :
    ∃ r ∈ M.primeFactors, ∃ s ∈ M.primeFactors, r ≠ s ∧ t ∣ r-1 ∧ t ∣ s-1 := by
  obtain ⟨r,hr,hrt,_,hrd⟩ := prime_length_witness (Nat.prime_of_mem_primeFactors hq) ht ht2 hl
  have hrm := (row_prime_mem hp ha hp2 hpm hσ hq hr (fun h => hn (h ▸ hrt)) hrd).2
  obtain ⟨s,hs,hst,_,hsd⟩ := prime_length_witness hr ht ht2 (hret r hrm hrt)
  have hsm := (row_prime_mem hp ha hp2 hpm hσ hrm hs (fun h => hn (h ▸ hst)) hsd).2
  refine ⟨r,hrm,s,hsm,?_,hrt,hst⟩
  rintro rfl
  exact hr.coprime_iff_not_dvd.mp (sigma_coprime hr) hsd

theorem length_pair_euler {p a M t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hM : M ≠ 0) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t.Prime) (ht2 : t ≠ 2) (htp : t ∣ p-1) (hd : t ∣ a+1) :
    ∃ r ∈ M.primeFactors, ∃ s ∈ M.primeFactors, r ≠ s ∧ t ∣ r-1 ∧ t ∣ s-1 := by
  have h2 : 2 ∣ a+1 := even_iff_two_dvd.mp ha.add_one
  have hdt := (Nat.coprime_two_left.mpr (ht.odd_of_ne_two ht2)).mul_dvd_of_dvd_of_dvd h2 hd
  obtain ⟨r,s,hr,hs,hne,hrt,hst,hrd,hsd⟩ := two_length_primes hp ht ht2 htp hdt
  have hm : ∀ u : ℕ, u.Prime → t ∣ u-1 → u ∣ sigma 1 (p^a) → u ∈ M.primeFactors := by
    intro u hu hud hdu
    have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hu.one_lt) hud
    have htu := ht.one_lt
    have h2u : ¬ u ∣ 2 := fun h => (show u ≠ 2 by omega)
      ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp h)
    have h : u ∣ 2*M := by
      rw [← (common_factor hp ha hp2 hpm hσ).2]
      exact dvd_mul_of_dvd_left hdu _
    exact Nat.mem_primeFactors.mpr ⟨hu,(hu.dvd_mul.mp h).resolve_left h2u,hM⟩
  exact ⟨r,hm r hr hrt hrd,s,hm s hs hst hsd,hne,hrt,hst⟩

theorem two_returns_square {p a M t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t.Prime) (hne : t ≠ p)
    (hret : ∀ r ∈ M.primeFactors, t ∣ r-1 → t ∣ M.factorization r+1)
    (hpair : ∃ r ∈ M.primeFactors, ∃ s ∈ M.primeFactors, r ≠ s ∧ t ∣ r-1 ∧ t ∣ s-1) :
    t^2 ∣ (sigma 1 M).gcd M := by
  obtain ⟨r,hr,s,hs,hrs,hrt,hst⟩ := hpair
  have hM := (Nat.mem_primeFactors.mp hr).2.2
  have hd : ∀ u ∈ M.primeFactors, t ∣ u-1 → t ∣ residual p M u := by
    intro u hu hut
    exact (row_prime_mem hp ha hp2 hpm hσ hu ht hne
      (length_returns (Nat.prime_of_mem_primeFactors hu) hut (hret u hu hut))).1
  rw [sq, ← residual_product hp ha hp2 hM hpm hσ,
    ← Finset.prod_erase_mul _ (residual p M) hr]
  exact mul_dvd_mul (dvd_trans (hd s hs hst) (Finset.dvd_prod_of_mem (residual p M)
    (Finset.mem_erase.mpr ⟨Ne.symm hrs,hs⟩))) (hd r hr hrt)

end FormalDerivativeSylvester.EulerSupplier
