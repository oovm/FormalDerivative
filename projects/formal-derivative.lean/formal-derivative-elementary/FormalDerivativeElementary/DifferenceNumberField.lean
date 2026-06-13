import FormalDerivativeElementary.DifferenceDigits
import Mathlib.NumberTheory.NumberField.Basic

/-!
# E3 在任意数域整数环上的全称形式

`𝓞 K` 自动是 Dedekind 环且每个非零理想有有限商。这里把一般 Dedekind 素位上的
下界和数字点组取等定理直接特化到 `K`，并为所有素理想幂局部合成有限商实例。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum Ideal Finset
open scoped NumberField

/-- 任意数域整数环上，带显式统一截断 `B` 的差积最佳下界。 -/
theorem numberField_multiplicity_differenceProduct_ge_balanced
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → 𝓞 K) {n B : ℕ}
    (hcard : s.card = n)
    (hne : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0)
    (hB : ∀ ij ∈ indexPairs s,
      multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) < B) :
    balancedDifferenceLowerBound (Nat.card (𝓞 K ⧸ v.asIdeal)) n B ≤
      multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) := by
  haveI hfinite0 : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI hfintype0 : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  haveI hfinite : ∀ k, Finite (𝓞 K ⧸ v.asIdeal ^ k) := fun k =>
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k v.ne_bot)
  haveI hfintype : ∀ k, Fintype (𝓞 K ⧸ v.asIdeal ^ k) := fun k =>
    Fintype.ofFinite _
  exact multiplicity_differenceProduct_ge_balanced v s a hcard hne hB

/-- 任意数域整数环上，无需调用者提供截断的统一下界。 -/
theorem numberField_multiplicity_differenceProduct_ge_balanced_of_ne
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → 𝓞 K) {n : ℕ}
    (hcard : s.card = n)
    (hne : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0) :
    balancedDifferenceLowerBound (Nat.card (𝓞 K ⧸ v.asIdeal)) n
        (pairDifferenceMultiplicityBound v s a) ≤
      multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) := by
  haveI hfinite0 : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI hfintype0 : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  haveI hfinite : ∀ k, Finite (𝓞 K ⧸ v.asIdeal ^ k) := fun k =>
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k v.ne_bot)
  haveI hfintype : ∀ k, Fintype (𝓞 K ⧸ v.asIdeal ^ k) := fun k =>
    Fintype.ofFinite _
  exact multiplicity_differenceProduct_ge_balanced_of_ne v s a hcard hne

/-- 任意数域整数环的任意指定素位上，都存在全局互异的 `n` 个点，
使差积重数在 `Ico 1 n` 的所有层同时达到 balanced 下界。 -/
theorem numberField_exists_injective_differenceProduct_balanced_sum
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    ∃ a : ℕ → 𝓞 K, Function.Injective a ∧
      multiplicity v.asIdeal (Ideal.span {differenceProduct (range n) a}) =
        ∑ k ∈ Ico 1 n,
          balancedPairLowerBound (Nat.card (𝓞 K ⧸ v.asIdeal) ^ k) n :=
  exists_injective_differenceProduct_balanced_sum v n

end FormalDerivativeElementary
