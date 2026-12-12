import FormalDerivativeSylvester.EulerTwoPrimePowers

/-!
# Disjoint residual supports with arbitrary multiplicities

For a finite support, one nontrivial row per source already uses
every available prime if the rows have pairwise disjoint supports.
All copies of a target are then supplied by a single row.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem separate_power_cover {M : ℕ} {R : ℕ → ℕ} (hM : M ≠ 0)
    (hd : (∏ q ∈ M.primeFactors, R q) ∣ M)
    (hne : ∀ q ∈ M.primeFactors, R q ≠ 1)
    (hsep : ∀ q ∈ M.primeFactors, ∀ r ∈ M.primeFactors, ∀ u ∈ M.primeFactors,
      u ∣ R q → u ∣ R r → q = r) :
    Set.BijOn (fun q => (R q).minFac) (↑M.primeFactors) (↑M.primeFactors) ∧
    ∀ q ∈ M.primeFactors, R q = (R q).minFac ^ (R q).factorization (R q).minFac := by
  let f := fun q => (R q).minFac
  have mem : ∀ q ∈ M.primeFactors, ∀ u : ℕ, u.Prime → u ∣ R q → u ∈ M.primeFactors :=
    fun q hq u hu h => Nat.mem_primeFactors.mpr
      ⟨hu,dvd_trans h (dvd_trans (Finset.dvd_prod_of_mem R hq) hd),hM⟩
  have hmap : Set.MapsTo f (↑M.primeFactors) (↑M.primeFactors) := fun q hq =>
    mem q hq _ (Nat.minFac_prime (hne q hq)) (Nat.minFac_dvd _)
  have hi : Set.InjOn f (↑M.primeFactors) := by
    intro q hq r hr he
    exact hsep q hq r hr _ (hmap hq) (Nat.minFac_dvd _) (by rw [he]; exact Nat.minFac_dvd _)
  have hu := Finset.surjOn_of_injOn_of_card_le f hmap hi le_rfl
  refine ⟨⟨hmap,hi,hu⟩,?_⟩
  intro q hq
  have h0 := ne_zero_of_dvd_ne_zero hM (dvd_trans (Finset.dvd_prod_of_mem R hq) hd)
  have hs : (R q).primeFactors = {f q} := by
    ext u
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hdu := Nat.dvd_of_mem_primeFactors h
      have hum := mem q hq u (Nat.prime_of_mem_primeFactors h) hdu
      obtain ⟨r,hr,he⟩ := hu hum
      have heq := hsep q hq r hr u hum hdu (by rw [← he]; exact Nat.minFac_dvd _)
      exact he.symm.trans (congrArg f heq.symm)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (hne q hq),Nat.minFac_dvd _,h0⟩
  have he := Nat.prod_primeFactors_pow_factorization h0
  rw [hs,Finset.prod_singleton] at he
  exact he

theorem power_target_shape {p M q r c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ho : Odd M) (hsq : IsSquare M) (hq : q ∈ M.primeFactors) (hr : r ∈ M.primeFactors)
    (he : residual p M q = r^c) :
    (M.factorization q+1).Prime ∨ ∃ t : ℕ, t.Prime ∧ M.factorization q+1 = t^2 := by
  obtain ⟨hqp,hd,hM⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : q ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hd
  have hr2 : r ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  have hpos := hqp.factorization_pos_of_dvd hM hd
  have hq1 := hqp.one_lt
  have hx := (residual_eq p M q).symm
  rw [he,sigma_one_apply_prime_pow hqp] at hx
  exact two_power_length_shape hp hp2 (by omega : 3 ≤ q) (by omega : 1 < M.factorization q+1)
    (Nat.isSquare_iff_even_factorization.mp hsq q hqp).add_one (Nat.prime_of_mem_primeFactors hr) hr2 hx

end FormalDerivativeSylvester.EulerSupplier
