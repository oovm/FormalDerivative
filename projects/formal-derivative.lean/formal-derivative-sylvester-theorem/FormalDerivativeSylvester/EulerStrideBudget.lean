import FormalDerivativeSylvester.EulerStrideSplit

/-!
# Size of the Euler prime from a single composite length

No other coordinate is assumed to be squarefree.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem composite_thin_threshold {p a j M q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hq : q ∈ M.primeFactors)
    (hc : ¬ (M.factorization q+1).Prime) (hr : (residual p M q).Prime)
    (hthin : ((sigma 1 M).gcd M).factorization q ≤ 1) :
    q^4 ∣ j ∧ p < j^3 := by
  obtain ⟨h1,h2,hd⟩ := composite_stride_budget hp hp2 ha ho hsq hpm hσ hq hc hr
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hj : j ≠ 0 := by omega
  refine ⟨(hqp.pow_dvd_iff_le_factorization hj).mpr (by omega),?_⟩
  have hg := geom_sum_mul_add (q-1) (M.factorization q+1)
  rw [Nat.sub_add_cancel hqp.one_lt.le, ← sigma_one_apply_prime_pow hqp] at hg
  calc
    p ≤ sigma 1 (q^M.factorization q) := Nat.le_of_dvd
      (sigma_pos 1 _ (pow_ne_zero _ hqp.ne_zero)) hd
    _ < q^(M.factorization q+1) := by
      have := Nat.le_mul_of_pos_right (sigma 1 (q^M.factorization q))
        (Nat.sub_pos_of_lt hqp.one_lt)
      omega
    _ ≤ (q^j.factorization q)^3 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hqp.pos (by omega)
    _ ≤ j^3 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hj)
      (Nat.ordProj_dvd j q)) _

end FormalDerivativeSylvester.EulerSupplier
