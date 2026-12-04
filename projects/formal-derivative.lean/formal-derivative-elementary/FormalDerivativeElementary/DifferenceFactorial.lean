import FormalDerivativeElementary.DifferenceEquality
import Mathlib.Data.Nat.Multiplicity

/-!
# 整数差积的阶乘公式与 Legendre 读数

对 `0,1,…,n-1` 的所有 `i<j`，差 `j-i` 在固定 `i` 后遍历 `1,…,n-1-i`。
因此差积等于 `∏_{j=0}^{n-1} j!`（约定 `0!=1`），也等于
`∏_{j=1}^{n-1} j!`。本文件把这一组合恒等式接到 `ℤ` 的主理想重数、
素数因子分解和逐层同余计数。
-/

namespace FormalDerivativeElementary

open Finset IsDedekindDomain HeightOneSpectrum Ideal

attribute [local instance] Classical.propDecidable

/-- `ℕ` 上的无序指标对差积。 -/
noncomputable def natDifferenceProduct (n : ℕ) : ℕ :=
  ∏ ij ∈ indexPairs (range n), (ij.2 - ij.1)

/-- 固定 `i` 后，`i<j<n` 的差 `j-i` 恰好遍历 `1,…,n-1-i`。 -/
private theorem prod_sub_eq_factorial (n i : ℕ) (hi : i < n) :
    ∏ j ∈ (range n).filter (fun j => i < j), (j - i) = Nat.factorial (n - 1 - i) := by
  let N := n - 1 - i
  have hmap : (Ioc 0 N).map (addLeftEmbedding i) =
      (range n).filter (fun j => i < j) := by
    ext j
    simp only [mem_map, mem_Ioc, mem_range, mem_filter, addLeftEmbedding_apply]
    constructor
    · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hjn, hij⟩
      exact ⟨j - i, ⟨by omega, by omega⟩, by omega⟩
  rw [← hmap, prod_map]
  simp only [addLeftEmbedding_apply]
  have hsub : ∀ t ∈ Ioc 0 N, i + t - i = t := by
    intro t _
    omega
  rw [Finset.prod_congr rfl hsub]
  have hIoc : Ioc 0 N = Ico 1 (N + 1) := by
    ext t
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hIoc, Finset.prod_Ico_id_eq_factorial]

/-- 差积等于 `∏_{i<n} (n-1-i)!`。 -/
theorem natDifferenceProduct_eq_prod_reverse_factorial (n : ℕ) :
    natDifferenceProduct n = ∏ i ∈ range n, Nat.factorial (n - 1 - i) := by
  unfold natDifferenceProduct
  rw [indexPairs]
  simp only [Finset.prod_filter]
  rw [Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i hi
  have hpair : (∏ j ∈ range n,
      (if i < j then (i, j).2 - (i, j).1 else 1)) =
      ∏ j ∈ (range n).filter (fun j => i < j), (j - i) := by
    rw [← Finset.prod_filter]
  rw [hpair]
  exact prod_sub_eq_factorial n i (mem_range.mp hi)

/-- **差积的阶乘公式：** `∏_{0≤i<j<n}(j-i) = ∏_{j=0}^{n-1} j!`。 -/
theorem natDifferenceProduct_eq_prod_range_factorial (n : ℕ) :
    natDifferenceProduct n = ∏ j ∈ range n, Nat.factorial j := by
  rw [natDifferenceProduct_eq_prod_reverse_factorial]
  exact Finset.prod_range_reflect (fun j => Nat.factorial j) n

/-- 去掉因子 `0! = 1` 后的形式：`∏_{0≤i<j<n}(j-i) = ∏_{j=1}^{n-1} j!`。 -/
theorem natDifferenceProduct_eq_prod_Ico_factorial (n : ℕ) :
    natDifferenceProduct n = ∏ j ∈ Ico 1 n, Nat.factorial j := by
  rw [natDifferenceProduct_eq_prod_range_factorial]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.prod_range_eq_mul_Ico (f := Nat.factorial) (Nat.succ_pos n)]
    simp

/-- 整数等差点列的差积（后项减前项）等于上述自然数差积的整数投射。 -/
theorem differenceProduct_int_range_eq_natCast (n : ℕ) :
    differenceProduct (range n) (fun i => (i : ℤ)) = (natDifferenceProduct n : ℤ) := by
  unfold differenceProduct natDifferenceProduct
  rw [show (∏ ij ∈ indexPairs (range n),
      pairDifference (fun i : ℕ => (i : ℤ)) ij) =
      ∏ ij ∈ indexPairs (range n), ((ij.2 - ij.1 : ℕ) : ℤ) from by
    apply Finset.prod_congr rfl
    intro ij hij
    have hlt : ij.1 < ij.2 := (mem_indexPairs.mp hij).2.2
    change (ij.2 : ℤ) - (ij.1 : ℤ) = ↑(ij.2 - ij.1)
    rw [Nat.cast_sub (Nat.le_of_lt hlt)],
    ← Finset.prod_natCast]

/-- 整数等差点列的差积等于 `∏_{j=0}^{n-1} j!` 的整数投射。 -/
theorem differenceProduct_int_range_eq_prod_factorial (n : ℕ) :
    differenceProduct (range n) (fun i => (i : ℤ)) =
      ∏ j ∈ range n, (Nat.factorial j : ℤ) := by
  rw [differenceProduct_int_range_eq_natCast, natDifferenceProduct_eq_prod_range_factorial]
  simp only [Finset.prod_natCast]

/-- 素数 `p` 给出 `ℤ` 的非零素理想 `(p)`。 -/
noncomputable def intPrimeSpectrum (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (p := Ideal.span {(p : ℤ)}) <|
    Ideal.prime_of_isPrime
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero)
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        ((Int.prime_iff_natAbs_prime (k := (p : ℤ))).mpr (by simpa using hp)))

@[simp]
theorem intPrimeSpectrum_asIdeal (p : ℕ) (hp : p.Prime) :
    (intPrimeSpectrum p hp).asIdeal = Ideal.span {(p : ℤ)} := rfl

/-- 在 `(p)`-理想重数与整数元素重数之间换算。 -/
theorem multiplicity_intPrimeSpectrum_span (p : ℕ) (hp : p.Prime) (z : ℤ) :
    multiplicity (intPrimeSpectrum p hp).asIdeal (Ideal.span {z}) =
      multiplicity (p : ℤ) z := by
  rw [intPrimeSpectrum_asIdeal, Ideal.multiplicity_span_eq_multiplicity]

/-- 自然数在 `(p)` 中的理想重数等于 `Nat.factorization p`。 -/
theorem multiplicity_intPrimeSpectrum_span_natCast (p : ℕ) (hp : p.Prime) (m : ℕ) :
    multiplicity (intPrimeSpectrum p hp).asIdeal (Ideal.span {(m : ℤ)}) =
      m.factorization p := by
  rw [multiplicity_intPrimeSpectrum_span, Int.natCast_multiplicity,
    Nat.factorization_def m hp]

/-- 把差积的理想重数写成各阶乘因子的 `factorization` 之和。 -/
theorem multiplicity_differenceProduct_int_range (p : ℕ) (hp : p.Prime) (n : ℕ) :
    multiplicity (intPrimeSpectrum p hp).asIdeal
        (Ideal.span {differenceProduct (range n) (fun i => (i : ℤ))}) =
      ∑ j ∈ range n, (Nat.factorial j).factorization p := by
  rw [differenceProduct_int_range_eq_prod_factorial]
  have hcast : (∏ j ∈ range n, (Nat.factorial j : ℤ)) =
      ((∏ j ∈ range n, Nat.factorial j : ℕ) : ℤ) := by
    simp only [Finset.prod_natCast]
  rw [hcast, multiplicity_intPrimeSpectrum_span_natCast]
  exact Nat.factorization_prod_apply (p := p)
    (fun j _ => Nat.factorial_ne_zero j)

/-- 同一读数在 `Ico 1 n` 上求和，去掉 `0!`。 -/
theorem multiplicity_differenceProduct_int_range_eq_sum_Ico (p : ℕ) (hp : p.Prime) (n : ℕ) :
    multiplicity (intPrimeSpectrum p hp).asIdeal
        (Ideal.span {differenceProduct (range n) (fun i => (i : ℤ))}) =
      ∑ j ∈ Ico 1 n, (Nat.factorial j).factorization p := by
  rw [multiplicity_differenceProduct_int_range]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_eq_add_Ico (f := fun j => (Nat.factorial j).factorization p)
      (Nat.succ_pos n)]
    simp

/-- 当 `B` 大于 `log p (n-1)` 时，差积重数等于各阶乘的 Legendre 商和。 -/
theorem multiplicity_differenceProduct_int_range_eq_legendre
    (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (n - 1) < b) :
    multiplicity (intPrimeSpectrum p hp).asIdeal
        (Ideal.span {differenceProduct (range n) (fun i => (i : ℤ))}) =
      ∑ j ∈ range n, ∑ k ∈ Ico 1 b, j / p ^ k := by
  rw [multiplicity_differenceProduct_int_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ n - 1 := by
    cases n with
    | zero => exact absurd (mem_range.mp hj) (Nat.not_lt_zero j)
    | succ n => exact Nat.le_sub_one_of_lt (mem_range.mp hj)
  exact Nat.factorization_factorial hp
    ((Nat.log_mono_right hjle).trans_lt hb)

/-- 差积非零，因而可以使用有限重数的逐层求和公式。 -/
theorem differenceProduct_int_range_ne_zero (n : ℕ) :
    differenceProduct (range n) (fun i => (i : ℤ)) ≠ 0 := by
  apply differenceProduct_ne_zero
  intro ij hij
  have hlt : ij.1 < ij.2 := (mem_indexPairs.mp hij).2.2
  change (ij.2 : ℤ) - (ij.1 : ℤ) ≠ 0
  omega

/-- 每个点对差的 `(p)`-重数不超过 `n-1`，故 `B=n+1` 是统一的有限截断。 -/
theorem multiplicity_pairDifference_int_range_lt (p : ℕ) (hp : p.Prime) (n : ℕ)
    (ij : ℕ × ℕ) (hij : ij ∈ indexPairs (range n)) :
    multiplicity (intPrimeSpectrum p hp).asIdeal
        (Ideal.span {pairDifference (fun i : ℕ => (i : ℤ)) ij}) < n + 1 := by
  have hi := (mem_indexPairs.mp hij).1
  have hj := (mem_indexPairs.mp hij).2.1
  have hlt := (mem_indexPairs.mp hij).2.2
  have hjn : ij.2 < n := mem_range.mp hj
  have hpos : 0 < ij.2 - ij.1 := Nat.sub_pos_of_lt hlt
  have hle : ij.2 - ij.1 ≤ n - 1 := by omega
  rw [show pairDifference (fun i : ℕ => (i : ℤ)) ij =
      ((ij.2 - ij.1 : ℕ) : ℤ) by
    change (ij.2 : ℤ) - (ij.1 : ℤ) = ↑(ij.2 - ij.1)
    rw [Nat.cast_sub (Nat.le_of_lt hlt)],
    multiplicity_intPrimeSpectrum_span_natCast]
  calc
    (ij.2 - ij.1).factorization p = multiplicity p (ij.2 - ij.1) :=
      Nat.factorization_def _ hp
    _ ≤ ij.2 - ij.1 := Nat.multiplicity_le_self _
    _ < n + 1 := by omega

/-- **整数等差点列的精确分层公式：**
`v_(p)(Δ_n) = ∑_{1≤k<n+1} ∑_{j<n} j/p^k`。 -/
theorem multiplicity_differenceProduct_int_range_eq_sum_layers
    (p : ℕ) (hp : p.Prime) (n : ℕ) :
    multiplicity (intPrimeSpectrum p hp).asIdeal
        (Ideal.span {differenceProduct (range n) (fun i => (i : ℤ))}) =
      ∑ k ∈ Ico 1 (n + 1), residuePairCountAt (intPrimeSpectrum p hp) k
        (range n) (fun i => (i : ℤ)) := by
  apply multiplicity_differenceProduct_eq_sum_layers
    (v := intPrimeSpectrum p hp) (s := range n)
    (a := fun i : ℕ => (i : ℤ)) (B := n + 1)
  · intro ij hij
    have hlt : ij.1 < ij.2 := (mem_indexPairs.mp hij).2.2
    change pairDifference (fun i : ℕ => (i : ℤ)) ij ≠ 0
    simp only [pairDifference]
    omega
  · intro ij hij
    exact multiplicity_pairDifference_int_range_lt p hp n ij hij

/-- **与 balanced 各层之和对接：** 每层恰好等于 `∑_{j<n} j/p^k`。 -/
theorem multiplicity_differenceProduct_int_range_eq_balanced_sum
    (p : ℕ) (hp : p.Prime) (n : ℕ) :
    multiplicity (intPrimeSpectrum p hp).asIdeal
        (Ideal.span {differenceProduct (range n) (fun i => (i : ℤ))}) =
      ∑ k ∈ Ico 1 (n + 1), balancedPairLowerBound (p ^ k) n := by
  rw [multiplicity_differenceProduct_int_range_eq_sum_layers]
  apply Finset.sum_congr rfl
  intro k hk
  exact residuePairCountAt_int_range p hp n k (Finset.mem_Ico.mp hk).1

/-- 四点 `0,1,2,3` 在素位 `(2)` 上的差积重数为 `2`。 -/
theorem multiplicity_differenceProduct_int_range_four :
    multiplicity (intPrimeSpectrum 2 Nat.prime_two).asIdeal
      (Ideal.span {differenceProduct (range 4) (fun i => (i : ℤ))}) = 2 := by
  rw [multiplicity_differenceProduct_int_range_eq_legendre 2 4 2 Nat.prime_two
    (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]
  norm_num [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]

end FormalDerivativeElementary
