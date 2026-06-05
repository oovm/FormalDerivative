import FormalDerivativeElementary.DifferenceValuation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 整数等差点列的逐层同余计数与差积重数

取 `0,1,…,n-1 : ℤ`。模 `p^k` 的剩余类由指标除以 `p^k` 的余数决定，
因此每层的点对数恰为 `∑ j<n / p^k`。另一方面，所有点对差的乘积等于
`∏_{j=1}^{n-1} j!`，其 `p`-重数由 Legendre 公式给出。
-/

namespace FormalDerivativeElementary

open Finset IsDedekindDomain HeightOneSpectrum Ideal

attribute [local instance] Classical.propDecidable

/-- 素数 `p` 给出 `ℤ` 的非零素理想 `(p)`。 -/
private noncomputable def intPrimeSpectrum (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (p := Ideal.span {(p : ℤ)}) <|
    Ideal.prime_of_isPrime
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero)
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        ((Int.prime_iff_natAbs_prime (k := (p : ℤ))).mpr (by simpa using hp)))

@[simp]
private theorem intPrimeSpectrum_asIdeal (p : ℕ) (hp : p.Prime) :
    (intPrimeSpectrum p hp).asIdeal = Ideal.span {(p : ℤ)} := rfl

/-- 当 `i≤j` 时，整数差属于 `(q)` 当且仅当 `q ∣ j-i`。 -/
private theorem intCast_mem_span_iff_of_le {q i j : ℕ} (hij : i ≤ j) :
    ((j : ℤ) - (i : ℤ)) ∈ Ideal.span {(q : ℤ)} ↔ q ∣ j - i := by
  have hz : ((j - i : ℕ) : ℤ) = (j : ℤ) - (i : ℤ) := Nat.cast_sub hij
  rw [Ideal.mem_span_singleton, ← hz]
  constructor
  · rintro ⟨z, hz'⟩
    have hd : (q : ℤ) ∣ ((j - i : ℕ) : ℤ) := ⟨z, hz'⟩
    exact Int.natCast_dvd_natCast.mp hd
  · intro h
    obtain ⟨c, hc⟩ := h
    use (c : ℤ)
    rw [hc, Nat.cast_mul]

/-- 固定较小指标 `i` 时，满足 `i<j<n` 且 `q ∣ j-i` 的 `j` 的个数。 -/
private theorem count_dvd_sub_range (n q i : ℕ) (hi : i < n) :
    ((range n).filter fun j => i < j ∧ q ∣ j - i).card = (n - 1 - i) / q := by
  let N := n - 1 - i
  have hmap : (Ioc 0 N).map (addLeftEmbedding i) = (range n).filter (i < ·) := by
    ext j
    simp only [mem_map, mem_Ioc, mem_range, mem_filter, addLeftEmbedding_apply]
    constructor
    · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hjn, hij⟩
      refine ⟨j - i, ⟨by omega, by omega⟩, ?_⟩
      omega
  have hfilter : (range n).filter (fun j => i < j ∧ q ∣ j - i) =
      ((range n).filter (i < ·)).filter (fun j => q ∣ j - i) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj, hlt, hdvd⟩
      exact ⟨⟨hj, hlt⟩, hdvd⟩
    · rintro ⟨⟨hj, hlt⟩, hdvd⟩
      exact ⟨hj, hlt, hdvd⟩
  rw [hfilter, ← hmap, Finset.filter_map, Finset.card_map]
  have hdvd : ∀ t : ℕ, q ∣ i + t - i ↔ q ∣ t := by
    intro t
    rw [show i + t - i = t by omega]
  have hfilter_map : (Ioc 0 N).filter ((fun j => q ∣ j - i) ∘ addLeftEmbedding i) =
      (Ioc 0 N).filter (fun t : ℕ => q ∣ t) := by
    apply Finset.filter_congr
    intro t ht
    simpa only [Function.comp_def, addLeftEmbedding_apply] using hdvd t
  rw [hfilter_map]
  exact Nat.Ioc_filter_dvd_card_eq_div N q

/-- 整数等差点列在第 `k` 层的同余点数恰好达到均分公式。 -/
theorem residuePairCountAt_int_range (p : ℕ) (hp : p.Prime) (n k : ℕ) (hk : 0 < k) :
    residuePairCountAt (intPrimeSpectrum p hp) k (range n) (fun i => (i : ℤ)) =
      balancedPairLowerBound (p ^ k) n := by
  let q := p ^ k
  let v := intPrimeSpectrum p hp
  have hvpow : v.asIdeal ^ k = Ideal.span {(↑q : ℤ)} := by
    rw [intPrimeSpectrum_asIdeal, Ideal.span_singleton_pow]
    norm_cast
  rw [balancedPairLowerBound]
  unfold residuePairCountAt
  rw [Finset.card_filter]
  have hsum : ∑ ij ∈ indexPairs (range n),
      (if pairDifference (fun i : ℕ => (i : ℤ)) ij ∈ v.asIdeal ^ k then 1 else 0 : ℕ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ q ∣ j - i then 1 else 0 : ℕ) := by
    rw [indexPairs]
    simp only [Finset.sum_filter]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    change (if i < j then (if pairDifference (fun i : ℕ => (i : ℤ)) (i, j) ∈
      v.asIdeal ^ k then (1 : ℕ) else 0) else 0) =
      (if i < j ∧ q ∣ j - i then 1 else 0)
    by_cases hij : i < j
    · simp only [hij, ite_true, true_and]
      have hmem : pairDifference (fun i : ℕ => (i : ℤ)) (i, j) ∈ v.asIdeal ^ k ↔
          q ∣ j - i := by
        rw [hvpow]
        exact intCast_mem_span_iff_of_le (Nat.le_of_lt hij)
      simp only [hmem]
    · simp [hij]
  rw [hsum]
  calc
    ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ q ∣ j - i then 1 else 0 : ℕ) =
        ∑ i ∈ range n, ((range n).filter fun j => i < j ∧ q ∣ j - i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_filter]
    _ = ∑ i ∈ range n, (n - 1 - i) / q := by
      apply Finset.sum_congr rfl
      intro i hi
      exact count_dvd_sub_range n q i (mem_range.mp hi)
    _ = ∑ j ∈ range n, j / q := by
      exact sum_range_reflect (fun j => j / q) n

end FormalDerivativeElementary
