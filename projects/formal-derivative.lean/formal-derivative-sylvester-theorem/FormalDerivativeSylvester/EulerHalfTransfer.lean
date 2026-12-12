import FormalDerivativeSylvester.EulerForcedLift
import FormalDerivativeSylvester.EulerExactReturn

/-!
# Where the cost of a half-length return is paid

At a supplier q, the exponent in M is the sum of three actual
contributions. If the internal contribution is squarefree, the rest
of the cost must arrive from the other block at this very q.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- Keep the three source valuations even if they share a prime. -/
theorem supplier_coordinate {p a j M D q : ℕ} (hp : p.Prime) (ha : a+1 = 2*j)
    (hD : 2*D = p+1) (hM : M ≠ 0) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hq : q ∈ suppliers p M) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    ∃ H, 2*H = sigma 1 (p^a) ∧ D ∣ H ∧
      M.factorization q = (H.gcd A).factorization q +
        ((sigma 1 B).gcd A).factorization q + ((sigma 1 A).gcd A).factorization q := by
  let A := block M (suppliers p M)
  let B := block M (others p M)
  have hab : A*B = M := split_blocks p hM
  have hz : A*B ≠ 0 := by rwa [hab]
  have hA := left_ne_zero_of_mul hz
  have hqm := (Finset.mem_filter.mp hq).1
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqa : q ∣ A := dvd_trans (dvd_pow_self _
    (hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hqm)).ne')
    (Finset.dvd_prod_of_mem (fun r => r ^ M.factorization r) hq)
  have hqb : ¬ q ∣ B := fun hd =>
    hqp.ne_one (Nat.eq_one_of_dvd_coprimes (disjoint_blocks p M) hqa hd)
  obtain ⟨H,hH,hd,he,_⟩ := supplier_balance hp ha hD hM hpm hσ
  refine ⟨H,hH,hd,?_⟩
  have hprod : H.gcd A * (sigma 1 B).gcd A * (sigma 1 A).gcd A ≠ 0 := by
    rw [he]; exact hA
  have h12 := left_ne_zero_of_mul hprod
  calc
    M.factorization q = A.factorization q := by
      rw [← hab, Nat.factorization_mul hA (right_ne_zero_of_mul hz), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqb, add_zero]
    _ = (H.gcd A * (sigma 1 B).gcd A * (sigma 1 A).gcd A).factorization q :=
      congrArg (fun x : ℕ => x.factorization q) he.symm
    _ = _ := by
      rw [Nat.factorization_mul h12 (right_ne_zero_of_mul hprod),
        Nat.factorization_mul (left_ne_zero_of_mul h12) (right_ne_zero_of_mul h12),
        Finsupp.add_apply, Finsupp.add_apply]

/-- At least two copies of q are required from the non-Euler sources,
and taken together they provide at least two thirds of the exponent. -/
theorem half_transfer_cost {p a j M D q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : Odd j) (ha : a+1 = 2*j) (hD : 2*D = p+1) (hM : M ≠ 0)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ suppliers p M) (hq2 : q ≠ 2)
    (hsup : p^j ∣ sigma 1 (q ^ M.factorization q)) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    let x := ((sigma 1 B).gcd A).factorization q
    let t := ((sigma 1 A).gcd A).factorization q
    2 ≤ x+t ∧ 2*M.factorization q ≤ 3*(x+t) := by
  obtain ⟨H,hH,_,he⟩ := supplier_coordinate hp ha hD hM hpm hσ hq
  have hqm := (Finset.mem_filter.mp hq).1
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hpos := hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hqm)
  have hev := Nat.isSquare_iff_even_factorization.mp hsq q hqp
  have hd : q ^ (H.gcd (block M (suppliers p M))).factorization q ∣ sigma 1 (p^a) := by
    rw [← hH]
    exact dvd_trans (Nat.ordProj_dvd _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left _ _))
  have hc := half_return_bound hp h5 hj hqp hq2 ha hsup hd
  dsimp only
  rw [Nat.even_iff] at hev
  omega

/-- An actual predecessor for the specified supplier, not merely for
some prime of A. -/
theorem incoming_source {p M q : ℕ} (hq : q.Prime)
    (hd : q ∣ sigma 1 (block M (others p M))) :
    ∃ r ∈ others p M, q ∣ sigma 1 (r ^ M.factorization r) := by
  rw [block_sigma (show others p M ⊆ M.primeFactors from Finset.filter_subset _ _)] at hd
  exact (hq.prime.dvd_finsetProd_iff _).mp hd

/-- Equality in the supplier square test makes T squarefree. Under
that hypothesis the transfer from B to this q is mandatory. -/
theorem half_transfer_source {p a j M D q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : Odd j) (ha : a+1 = 2*j) (hD : 2*D = p+1) (hM : M ≠ 0)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ suppliers p M) (hq2 : q ≠ 2)
    (hsup : p^j ∣ sigma 1 (q ^ M.factorization q))
    (hT : Squarefree ((sigma 1 (block M (suppliers p M))).gcd (block M (suppliers p M)))) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    let x := ((sigma 1 B).gcd A).factorization q
    1 ≤ x ∧ 2*M.factorization q ≤ 3*(x+1) ∧
      ∃ r ∈ others p M, q ∣ sigma 1 (r ^ M.factorization r) := by
  let A := block M (suppliers p M)
  let B := block M (others p M)
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hz : A*B ≠ 0 := by rw [show A*B = M from split_blocks p hM]; exact hM
  have hA := Nat.pos_of_ne_zero (left_ne_zero_of_mul hz)
  have ht := (Nat.squarefree_iff_factorization_le_one
    (Nat.gcd_pos_of_pos_right (sigma 1 A) hA).ne').mp hT q
  obtain ⟨h1,h2⟩ := half_transfer_cost hp h5 hj ha hD hM hsq hpm hσ hq hq2 hsup
  unfold A at ht
  have hx : 1 ≤ ((sigma 1 B).gcd A).factorization q := by unfold A B; omega
  refine ⟨hx,?_,incoming_source hqp ?_⟩
  · omega
  · exact dvd_trans ((hqp.dvd_iff_one_le_factorization
      (Nat.gcd_pos_of_pos_right (sigma 1 B) hA).ne').mpr hx) (Nat.gcd_dvd_left _ _)

end FormalDerivativeSylvester.EulerSupplier
