import FormalDerivativeSylvester.EulerCubeAlternative

/-!
# Transfer from all non-suppliers to the Euler suppliers

Group full prime powers of the same M. In the reduced ratio σ(B)/B the
numerator divides the supplier part A, while the denominator must absorb
each Euler factor supported on B. Keep the ratio and an actual two-step
path; the starting vertex need not be any preselected prime of B.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

noncomputable def suppliers (p M : ℕ) : Finset ℕ :=
  M.primeFactors.filter (fun r => p ∣ sigma 1 (r ^ M.factorization r))

noncomputable def others (p M : ℕ) : Finset ℕ :=
  M.primeFactors.filter (fun r => ¬ p ∣ sigma 1 (r ^ M.factorization r))

noncomputable def block (M : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ r ∈ T, r ^ M.factorization r

private theorem split_blocks {M : ℕ} (p : ℕ) (hM : M ≠ 0) :
    block M (suppliers p M) * block M (others p M) = M := by
  unfold block suppliers others
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hM).symm

private theorem block_sigma {M : ℕ} {T : Finset ℕ} (hT : T ⊆ M.primeFactors) :
    sigma 1 (block M T) = ∏ r ∈ T, sigma 1 (r ^ M.factorization r) := by
  apply isMultiplicative_sigma.map_prod
  intro r hr q hq hne
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hT hr))
    (Nat.prime_of_mem_primeFactors (hT hq))).mpr hne).pow_left _).pow_right _

private theorem supplier_mem {p M r : ℕ} (hr : r.Prime)
    (hd : r ∣ block M (suppliers p M)) : r ∈ suppliers p M := by
  obtain ⟨x,hx,h⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
  have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have heq := (Nat.prime_dvd_prime_iff_eq hr hxp).mp (hr.dvd_of_dvd_pow h)
  rwa [heq]

private theorem other_divides {p M a H : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (hc : p.Coprime H) (hbal : H * sigma 1 M = p^a * M) :
    H * sigma 1 (block M (others p M)) ∣ M := by
  have ht : others p M ⊆ M.primeFactors := Finset.filter_subset _ _
  have hcop : p.Coprime (sigma 1 (block M (others p M))) := by
    rw [block_sigma ht]
    exact Nat.coprime_prod_right_iff.mpr (fun r hr =>
      hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2)
  apply ((hc.mul_right hcop).symm.pow_right a).dvd_of_dvd_mul_left
  rw [← hbal]
  apply mul_dvd_mul_left
  rw [block_sigma ht]
  have he : sigma 1 M = ∏ r ∈ M.primeFactors, sigma 1 (r ^ M.factorization r) :=
    isMultiplicative_sigma.multiplicative_factorization _ hM
  rw [he, ← Finset.prod_filter_mul_prod_filter_not M.primeFactors
    (fun r => p ∣ sigma 1 (r ^ M.factorization r))]
  exact dvd_mul_left _ _

/-- A reduced ratio obtained from the non-suppliers. H is the half
divisor sum of the Euler power. In particular H divides A*Y, without
assuming that H and σ(B) are relatively prime. -/
theorem transfer_ratio {p M a H t L : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (hsq : IsSquare M) (hL : p-1 = 2^t*L) (hc : p.Coprime H)
    (hbal : H * sigma 1 M = p^a * M) (hne : (others p M).Nonempty) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    ∃ X Y : ℕ, X.Coprime Y ∧ 0 < Y ∧ Y < X ∧ sigma 1 B * Y = B * X ∧
      X ∣ A ∧ H * X ∣ A * Y ∧ (X : ZMod p)^L = 1 ∧
      ∃ r ∈ others p M, ∃ q ∈ suppliers p M,
        q ∣ X ∧ q ∣ sigma 1 (r ^ M.factorization r) := by
  let A := block M (suppliers p M)
  let B := block M (others p M)
  have hAB : A * B = M := split_blocks p hM
  have hb : 1 < B := by
    obtain ⟨r,hr⟩ := hne
    have hrf := (Finset.mem_filter.mp hr).1
    have hrp := Nat.prime_of_mem_primeFactors hrf
    have hrB : r ∣ B := dvd_trans (dvd_pow_self _
      (hrp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hrf)).ne')
      (Finset.dvd_prod_of_mem (fun x => x ^ M.factorization x) hr)
    exact hrp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul (hAB.symm ▸ hM : A*B ≠ 0))) hrB)
  let g := Nat.gcd (sigma 1 B) B
  let X := sigma 1 B / g
  let Y := B / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hx : g*X = sigma 1 B := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*Y = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hy0 : 0 < Y := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hy
    exact (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hb)) hy.symm
  have hlt : Y < X := Nat.lt_of_mul_lt_mul_left (by rw [hy,hx]; exact sigma_gt hb)
  have hxy : X.Coprime Y := Nat.coprime_div_gcd_div_gcd hg
  have hd : H * sigma 1 B ∣ M := other_divides hp hM hc hbal
  have hdiv : H * X ∣ A * Y := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [mul_left_comm, hx, mul_left_comm g A, hy, hAB]
    exact hd
  have hxa : X ∣ A := hxy.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_left _ _) hdiv)
  have hpow : (X : ZMod p)^L = 1 := by
    have hxe := Nat.prod_primeFactors_pow_factorization (by omega : X ≠ 0)
    conv => lhs; arg 1; arg 1; rw [hxe]
    rw [Nat.cast_prod, ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hs := supplier_mem hqp (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hxa)
    have he : Even (M.factorization q) := by
      obtain ⟨m, hm⟩ := hsq
      rw [hm, ← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul,
      supplier_odd_part hp hqp hL he (Finset.mem_filter.mp hs).2, one_pow]
  refine ⟨X,Y,hxy,hy0,hlt,?_,hxa,hdiv,hpow,?_⟩
  · change sigma 1 B * Y = B * X
    rw [← hx]
    exact (mul_right_comm g X Y).trans (by rw [hy])
  · obtain ⟨q,hq,hqx⟩ := Nat.exists_prime_and_dvd (by omega : X ≠ 1)
    have hqB : q ∣ sigma 1 (block M (others p M)) :=
      dvd_trans hqx (by change X ∣ sigma 1 B; rw [← hx]; exact dvd_mul_left _ _)
    rw [block_sigma (show others p M ⊆ M.primeFactors from Finset.filter_subset _ _)] at hqB
    obtain ⟨r,hr,hrq⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqB
    exact ⟨r,hr,q,supplier_mem hq (dvd_trans hqx hxa),hqx,hrq⟩

end FormalDerivativeSylvester.EulerSupplier
