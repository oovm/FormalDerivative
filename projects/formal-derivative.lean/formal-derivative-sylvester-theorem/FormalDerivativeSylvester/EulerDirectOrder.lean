import FormalDerivativeSylvester.EulerHalfTransfer
import Mathlib.NumberTheory.Multiplicity

/-!
# The first Euler block and the exponent lift

An odd prime in (p+1)/2 occurs in the full Euler sum with exactly the
additional multiplicity it has in the half-length j.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem first_order {p a j D q : ℕ} (hp : p.Prime) (ha : a+1 = 2*j)
    (hD : 2*D = p+1) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ D) :
    (sigma 1 (p^a)).factorization q = D.factorization q + j.factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have hp1 := hp.one_lt
  have hqD : q ∣ p+1 := by rw [← hD]; exact dvd_mul_of_dvd_right hd _
  have hqn : ¬ q ∣ p := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp hqD)
  have hq2n : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hsq : p^2-1 = (p+1)*(p-1) := by simpa using Nat.pow_two_sub_pow_two p 1
  have hdiv : q ∣ p^2 - 1 := by rw [hsq]; exact dvd_mul_of_dvd_left hqD _
  have hpow : ¬ q ∣ p^2 := fun h => hqn (hq.dvd_of_dvd_pow h)
  have hl := Nat.multiplicity_pow_sub_pow (hq.odd_of_ne_two hq2)
    (show 1 < p^2 from one_lt_pow₀ hp1 (by decide)) hdiv hpow (by omega : j ≠ 0)
  rw [one_pow, ← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
    ← Nat.factorization_def _ hq] at hl
  have hg := geom_sum_mul_add (p-1) (a+1)
  rw [Nat.sub_add_cancel hp1.le, ← sigma_one_apply_prime_pow hp, ha, pow_mul] at hg
  have hdn : D ≠ 0 := by omega
  have hpn : p-1 ≠ 0 := by omega
  rw [← hg, Nat.add_sub_cancel, hsq, ← hD,
    Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' hpn,
    Nat.factorization_mul (mul_ne_zero (by decide : 2 ≠ 0) hdn) hpn,
    Nat.factorization_mul (by decide : 2 ≠ 0) hdn, Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2n] at hl
  omega

/-- No half-supply condition. When T is squarefree, the missing
multiplicity must occur in j or in the incoming factor X. -/
theorem direct_transfer_cost {p a j M D q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (hD : 2*D = p+1) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ suppliers p M) (hq2 : q ≠ 2) (hd : q ∣ D)
    (hT : Squarefree ((sigma 1 (block M (suppliers p M))).gcd (block M (suppliers p M)))) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    let X := (sigma 1 B).gcd A
    let s := D.factorization q
    s+1 ≤ j.factorization q + X.factorization q ∧
      2*s ≤ j.factorization q + X.factorization q + 1 := by
  obtain ⟨H,hH,_,he⟩ := supplier_coordinate hp ha hD hM hpm hσ hq
  obtain ⟨hqm,hsup⟩ := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hs := hqp.factorization_pos_of_dvd (by omega : D ≠ 0) hd
  have hev := Nat.isSquare_iff_even_factorization.mp hsq q hqp
  rw [Nat.even_iff] at hev
  have hret := return_cost (hp.odd_of_ne_two hp2) hqp hq2 hsup
    (show q ^ D.factorization q ∣ p+1 by
      rw [← hD]; exact dvd_mul_of_dvd_right (Nat.ordProj_dvd D q) _)
  have hA : 0 < block M (suppliers p M) := Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (show block M (suppliers p M) * block M (others p M) ≠ 0 by rwa [split_blocks p hM]))
  have ht := (Nat.squarefree_iff_factorization_le_one
    (Nat.gcd_pos_of_pos_right _ hA).ne').mp hT q
  have hsig := (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne'
  have hle := (Nat.factorization_le_iff_dvd
    (Nat.gcd_pos_of_pos_right H hA).ne' hsig).mpr
    (dvd_trans (Nat.gcd_dvd_left _ _) (by rw [← hH];exact dvd_mul_left _ _)) q
  rw [first_order hp ha hD hqp hq2 hd] at hle
  dsimp only
  omega

end FormalDerivativeSylvester.EulerSupplier
