import FormalDerivativeSylvester.EulerLengthOrderWitness

/-!
# The two targets at a square length

The sources of the two orders are determined up to swapping p and
the actual residual. The local return bound refers to the same base.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem square_target_orders {p q t b r : ℕ} (hp : p.Prime) (hq : 1 < q)
    (ht : t.Prime) (ht2 : t ≠ 2) (hr : r.Prime) (he : rowSum q (t^2) = p^b*r) :
    t ∣ p-1 ∧ t ∣ r-1 ∧
    ((orderOf (q : ZMod p) = t ∧ orderOf (q : ZMod r) = t^2 ∧ t^2 ∣ r-1) ∨
     (orderOf (q : ZMod r) = t ∧ orderOf (q : ZMod p) = t^2 ∧ t^2 ∣ p-1)) := by
  obtain ⟨u,v,hu,hv,hne,hd,hd',hou,hov,htu,htv⟩ := square_row_orders hq ht ht2
  have h : ∀ w : ℕ, w.Prime → w ∣ rowSum q (t^2) → w = p ∨ w = r := by
    intro w hw hwD
    rw [he] at hwD
    rcases hw.dvd_mul.mp hwD with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hw hp).mp (hw.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hw hr).mp h)
  have ht1 := dvd_trans (dvd_pow_self t (by decide : 2 ≠ 0)) htv
  rcases h u hu hd with h1 | h1 <;> rcases h v hv hd' with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · subst u; subst v
    exact ⟨htu,ht1,Or.inl ⟨hou,hov,htv⟩⟩
  · subst u; subst v
    exact ⟨ht1,htu,Or.inr ⟨hou,hov,htv⟩⟩
  · exact (hne (h1.trans h2.symm)).elim

theorem square_length_constraints {p a j M q t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hq : q ∈ M.primeFactors)
    (ht : t.Prime) (he : M.factorization q+1 = t^2) (hr : (residual p M q).Prime)
    (hthin : ((sigma 1 M).gcd M).factorization q ≤ 1) :
    let r := residual p M q
    q^4 ∣ j ∧ p < j^3 ∧ t ∣ p-1 ∧ t ∣ r-1 ∧
    ((orderOf (q : ZMod p) = t ∧ orderOf (q : ZMod r) = t^2 ∧ t^2 ∣ r-1) ∨
     (orderOf (q : ZMod r) = t ∧ orderOf (q : ZMod p) = t^2 ∧ t^2 ∣ p-1)) := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have ht2 : t ≠ 2 := by
    have hodd := (Nat.isSquare_iff_even_factorization.mp hsq q hqp).add_one
    rw [he] at hodd
    rintro rfl
    exact (by decide : ¬ Odd (2^2 : ℕ)) hodd
  have hc : ¬ (M.factorization q+1).Prime := by
    rw [he,sq]; exact Nat.not_prime_mul ht.ne_one ht.ne_one
  obtain ⟨h4,hlt⟩ := composite_thin_threshold hp hp2 ha ho hsq hpm hσ hq hc hr hthin
  have hx := (residual_eq p M q).symm
  rw [sigma_one_apply_prime_pow hqp,he] at hx
  exact ⟨h4,hlt,square_target_orders hp hqp.one_lt ht ht2 hr hx⟩

end FormalDerivativeSylvester.EulerSupplier
