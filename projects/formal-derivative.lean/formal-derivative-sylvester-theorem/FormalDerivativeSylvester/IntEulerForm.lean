import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import FormalDerivativeSylvester.NatGeomSumParity

/-!
# 奇完全数的欧拉结构

若奇数 `N` 满足 `σ(N) = 2N`，则其素幂分解中恰有一个指数为奇数，并且这个
素数 `p` 及其指数都模四余一。把其余素幂的偶指数折成平方，即得
`N = p^(4b+1) * m^2`，且可直接取 `m` 不含因子 `p`。
-/

namespace FormalDerivativeSylvester

private theorem odd_of_mem_primeFactors_of_odd {N q : ℕ}
    (hNodd : N % 2 = 1) (hq : q ∈ N.primeFactors) : q % 2 = 1 := by
  have hqdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
  have hq2 : q % 2 ≠ 0 := by
    intro hq0
    have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero hq0
    have h2N : 2 ∣ N := dvd_trans h2q hqdvd
    have hN0 : N % 2 = 0 := Nat.mod_eq_zero_of_dvd h2N
    omega
  omega

private theorem natGeomSum_mod_two_eq_zero_of_odd_index {q a : ℕ}
    (hqodd : q % 2 = 1) (ha : Odd a) : natGeomSum q a % 2 = 0 := by
  obtain ⟨k, hk⟩ := ha
  rw [natGeomSum_mod_two_of_odd hqodd a, hk]
  omega

private theorem natGeomSum_mod_two_eq_one_of_even_index {q a : ℕ}
    (hqodd : q % 2 = 1) (ha : Even a) : natGeomSum q a % 2 = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [natGeomSum_mod_two_of_odd hqodd a, hk]
  omega

private theorem prod_mod_two_eq_one_of_all_mod_two_eq_one
    {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hf : ∀ i ∈ s, f i % 2 = 1) : (∏ i ∈ s, f i) % 2 = 1 := by
  rw [Finset.prod_nat_mod]
  have hprod : ∏ i ∈ s, f i % 2 = 1 :=
    Finset.prod_eq_one fun i hi ↦ hf i hi
  rw [hprod]

/-- `σ(N)=2N` 时，恰有一个奇分解指数，且该素数与指数均模四余一。 -/
theorem exists_unique_odd_factorization_exponent_of_sigma_eq_two_mul
    {N : ℕ} (hNodd : N % 2 = 1)
    (hσ : ArithmeticFunction.sigma 1 N = 2 * N) :
    ∃ p, p ∈ N.primeFactors ∧ Odd (N.factorization p) ∧
      p % 4 = 1 ∧ N.factorization p % 4 = 1 ∧
      ∀ q ∈ N.primeFactors, q ≠ p → Even (N.factorization q) := by
  have hN0 : N ≠ 0 := by omega
  have hσprod :=
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hN0
  simp only [Nat.mul_one] at hσprod
  have hσgeom : ArithmeticFunction.sigma 1 N =
      ∏ q ∈ N.primeFactors, natGeomSum q (N.factorization q) := by
    rw [hσprod]
    apply Finset.prod_congr rfl
    intro q _hq
    rfl
  have hprod4 :
      (∏ q ∈ N.primeFactors, natGeomSum q (N.factorization q)) % 4 = 2 := by
    rw [← hσgeom, hσ]
    omega
  have hqodd : ∀ q ∈ N.primeFactors, q % 2 = 1 :=
    fun _q hq ↦ odd_of_mem_primeFactors_of_odd hNodd hq

  have hex : ∃ p ∈ N.primeFactors, Odd (N.factorization p) := by
    by_contra hno
    have heven : ∀ q ∈ N.primeFactors, Even (N.factorization q) := by
      intro q hq
      apply Nat.not_odd_iff_even.mp
      intro hodd
      exact hno ⟨q, hq, hodd⟩
    have hmods : ∀ q ∈ N.primeFactors,
        natGeomSum q (N.factorization q) % 2 = 1 := by
      intro q hq
      exact natGeomSum_mod_two_eq_one_of_even_index
        (hqodd q hq) (heven q hq)
    have hprod2 := prod_mod_two_eq_one_of_all_mod_two_eq_one hmods
    have hzero :
        (∏ q ∈ N.primeFactors, natGeomSum q (N.factorization q)) % 2 = 0 := by
      rw [← hσgeom, hσ]
      simp
    omega
  obtain ⟨p, hp, hpoddExp⟩ := hex

  have hothers : ∀ q ∈ N.primeFactors, q ≠ p → Even (N.factorization q) := by
    intro q hq hqp
    by_contra hqnotEven
    have hqoddExp : Odd (N.factorization q) := Nat.not_even_iff_odd.mp hqnotEven
    have hSp2 : 2 ∣ natGeomSum p (N.factorization p) :=
      Nat.dvd_of_mod_eq_zero <|
        natGeomSum_mod_two_eq_zero_of_odd_index (hqodd p hp) hpoddExp
    have hSq2 : 2 ∣ natGeomSum q (N.factorization q) :=
      Nat.dvd_of_mod_eq_zero <|
        natGeomSum_mod_two_eq_zero_of_odd_index (hqodd q hq) hqoddExp
    have h4pair : 4 ∣ natGeomSum p (N.factorization p) *
        natGeomSum q (N.factorization q) := by
      have hmul := mul_dvd_mul hSp2 hSq2
      norm_num at hmul
      exact hmul

    have hqErase : q ∈ N.primeFactors.erase p :=
      Finset.mem_erase.mpr ⟨hqp, hq⟩
    have hsplitp := Finset.prod_erase_mul N.primeFactors
      (fun r ↦ natGeomSum r (N.factorization r)) hp
    have hsplitq := Finset.prod_erase_mul (N.primeFactors.erase p)
      (fun r ↦ natGeomSum r (N.factorization r)) hqErase
    let R := ∏ r ∈ (N.primeFactors.erase p).erase q,
      natGeomSum r (N.factorization r)
    have hprodEq :
        (∏ r ∈ N.primeFactors, natGeomSum r (N.factorization r)) =
          R * natGeomSum q (N.factorization q) *
            natGeomSum p (N.factorization p) := by
      rw [← hsplitp, ← hsplitq]
    have h4SqSp : 4 ∣ natGeomSum q (N.factorization q) *
        natGeomSum p (N.factorization p) := by
      simpa [mul_comm] using h4pair
    have h4rest : 4 ∣ (natGeomSum q (N.factorization q) *
        natGeomSum p (N.factorization p)) * R :=
      dvd_mul_of_dvd_left h4SqSp R
    have h4full : 4 ∣
        ∏ r ∈ N.primeFactors, natGeomSum r (N.factorization r) := by
      rw [hprodEq]
      simpa [mul_assoc, mul_comm, mul_left_comm] using h4rest
    have hzero := Nat.mod_eq_zero_of_dvd h4full
    omega

  let Rp := ∏ q ∈ N.primeFactors.erase p,
    natGeomSum q (N.factorization q)
  have hRp2 : Rp % 2 = 1 := by
    apply prod_mod_two_eq_one_of_all_mod_two_eq_one
    intro q hq
    have hqs : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    exact natGeomSum_mod_two_eq_one_of_even_index
      (hqodd q hqs) (hothers q hqs hqp)
  have hsplitp := Finset.prod_erase_mul N.primeFactors
    (fun r ↦ natGeomSum r (N.factorization r)) hp
  have hEq : (Rp * natGeomSum p (N.factorization p)) % 4 = 2 := by
    rw [hsplitp]
    exact hprod4
  have hSp2 : natGeomSum p (N.factorization p) % 2 = 0 :=
    natGeomSum_mod_two_eq_zero_of_odd_index (hqodd p hp) hpoddExp
  have hSp4 : natGeomSum p (N.factorization p) % 4 = 2 := by
    have hr13 : Rp % 4 = 1 ∨ Rp % 4 = 3 := by omega
    have hs02 : natGeomSum p (N.factorization p) % 4 = 0 ∨
        natGeomSum p (N.factorization p) % 4 = 2 := by omega
    rcases hr13 with hr1 | hr3
    · rcases hs02 with hs0 | hs2
      · rw [Nat.mul_mod, hr1, hs0] at hEq
        norm_num at hEq
      · exact hs2
    · rcases hs02 with hs0 | hs2
      · rw [Nat.mul_mod, hr3, hs0] at hEq
        norm_num at hEq
      · exact hs2
  have hpcong :=
    q_mod_four_eq_one_and_a_mod_four_eq_one_of_natGeomSum_mod_four_two
      (hqodd p hp) hSp4
  exact ⟨p, hp, hpoddExp, hpcong.1, hpcong.2, hothers⟩

/-- **欧拉结构定理。** 奇完全数的奇数部分可写成一个 `1 mod 4` 素数的
`4b+1` 次幂乘一个平方，且平方底数不含该素数。 -/
theorem exists_prime_four_mul_add_one_pow_mul_sq_of_sigma_eq_two_mul
    {N : ℕ} (hNodd : N % 2 = 1)
    (hσ : ArithmeticFunction.sigma 1 N = 2 * N) :
    ∃ p b m : ℕ, p.Prime ∧ p % 4 = 1 ∧ ¬ p ∣ m ∧
      N = p ^ (4 * b + 1) * m ^ 2 := by
  obtain ⟨p, hp, hpoddExp, hp4, hep4, hothers⟩ :=
    exists_unique_odd_factorization_exponent_of_sigma_eq_two_mul hNodd hσ
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hN0 : N ≠ 0 := by omega
  let e := N.factorization
  let s := N.primeFactors
  let b := e p / 4
  have hep4' : e p % 4 = 1 := by simpa [e] using hep4
  have hepb : e p = 4 * b + 1 := by
    have hdiv := Nat.div_add_mod (e p) 4
    dsimp [b]
    omega
  let m := ∏ q ∈ s.erase p, q ^ (e q / 2)
  have heq2 : ∀ q ∈ s.erase p, e q = 2 * (e q / 2) := by
    intro q hq
    have hqs : q ∈ s := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    obtain ⟨k, hk⟩ := hothers q hqs hqp
    have heq : e q = 2 * k := by simpa [e, two_mul] using hk
    rw [heq, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  have hm2 : m ^ 2 = ∏ q ∈ s.erase p, q ^ e q := by
    calc
      m ^ 2 = (∏ q ∈ s.erase p, q ^ (e q / 2)) ^ 2 := rfl
      _ = ∏ q ∈ s.erase p, (q ^ (e q / 2)) ^ 2 := by
        rw [Finset.prod_pow]
      _ = ∏ q ∈ s.erase p, q ^ e q := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [← pow_mul, heq2 q hq]
        congr 1
        omega
  have hNprod : N = ∏ q ∈ s, q ^ e q :=
    Nat.prod_primeFactors_pow_factorization hN0
  have hsplit : (∏ q ∈ s.erase p, q ^ e q) * p ^ e p =
      ∏ q ∈ s, q ^ e q := Finset.prod_erase_mul s (fun q ↦ q ^ e q) hp
  have hNrep : N = p ^ e p * m ^ 2 := by
    calc
      N = ∏ q ∈ s, q ^ e q := hNprod
      _ = (∏ q ∈ s.erase p, q ^ e q) * p ^ e p := hsplit.symm
      _ = p ^ e p * m ^ 2 := by rw [hm2]; ring
  have hcop : Nat.Coprime p m := by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    have hqs : q ∈ s := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hpq : p ≠ q := Ne.symm hqp
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqs
    exact ((Nat.coprime_primes hpprime hqprime).mpr hpq).pow_right (e q / 2)
  have hpm : ¬ p ∣ m := hpprime.coprime_iff_not_dvd.mp hcop
  refine ⟨p, b, m, hpprime, hp4, hpm, ?_⟩
  rw [← hepb]
  exact hNrep

/-- 以正数与 `Odd N` 表述的欧拉结构定理。 -/
theorem euler_prime_square_representation_of_pos_odd
    {N : ℕ} (_hNpos : 0 < N) (hNodd : Odd N)
    (hσ : ArithmeticFunction.sigma 1 N = 2 * N) :
    ∃ p b m : ℕ, p.Prime ∧ p % 4 = 1 ∧ ¬ p ∣ m ∧
      N = p ^ (4 * b + 1) * m ^ 2 := by
  obtain ⟨k, hk⟩ := hNodd
  apply exists_prime_four_mul_add_one_pow_mul_sq_of_sigma_eq_two_mul
    (N := N) ?_ hσ
  omega

end FormalDerivativeSylvester
