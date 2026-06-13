import FormalDerivativeElementary.DifferenceBound
import FormalDerivativeElementary.PrimeMultiplicity
import Mathlib.Data.Finset.Interval
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# E3：差积的逐素位分层读数

设 `a : ι → R`，`s` 是一个有限下标集，`pairs(s)` 是 `i<j` 的无序点对。
对每个 `k≥1`，模 `P^k` 的剩余类把点分组；同一类中的点对恰好满足
`a_j-a_i ∈ P^k`。因此每一对的重数等于它进入这些同余类的层数，
而整个差积的重数就是各层同余点对数之和。

本模块使用显式有限上限 `B`。当 `B` 大于所有点对的重数时，截断和是精确的。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum Ideal Finset

attribute [local instance] Classical.propDecidable
attribute [local instance] LinearOrder.toDecidableLT

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- 有限下标集中的无序点对。 -/
noncomputable def indexPairs {ι : Type*} [LinearOrder ι] (s : Finset ι) : Finset (ι × ι) :=
  (s ×ˢ s).filter fun ij => ij.1 < ij.2

theorem mem_indexPairs {ι : Type*} [LinearOrder ι] {s : Finset ι} {ij : ι × ι} :
    ij ∈ indexPairs s ↔ ij.1 ∈ s ∧ ij.2 ∈ s ∧ ij.1 < ij.2 := by
  simp [indexPairs, and_assoc]

/-- 点对差，固定使用后项减前项。 -/
def pairDifference {ι : Type*} (a : ι → R) (ij : ι × ι) : R :=
  a ij.2 - a ij.1

/-- 差积本身。 -/
noncomputable def differenceProduct {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → R) : R :=
  ∏ ij ∈ indexPairs s, pairDifference a ij

/-- 模 `P^k` 的剩余类映射。 -/
def primePowerResidue (v : HeightOneSpectrum R) (k : ℕ) (a : ι → R) (i : ι) :
    R ⧸ v.asIdeal ^ k :=
  Ideal.Quotient.mk _ (a i)

/-- 第 `k` 层的同余点对数。`k=0` 不进入重数求和。 -/
noncomputable def residuePairCountAt (v : HeightOneSpectrum R) (k : ℕ)
    {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → R) : ℕ :=
  ((indexPairs s).filter fun ij => pairDifference a ij ∈ v.asIdeal ^ k).card

/-- 单个非零差的 `P`-重数等于 `1≤k<B` 中被 `P^k` 整除的层数。 -/
theorem multiplicity_span_eq_card_pow_dvd (v : HeightOneSpectrum R)
    {d : R} (hd : d ≠ 0) {B : ℕ}
    (hB : multiplicity v.asIdeal (Ideal.span {d}) < B) :
    multiplicity v.asIdeal (Ideal.span {d}) =
      ((Ico 1 B).filter fun k => d ∈ v.asIdeal ^ k).card := by
  have hI : Ideal.span {d} ≠ ⊥ := by
    intro h
    exact hd (Ideal.span_singleton_eq_bot.mp h)
  have hfin := FiniteMultiplicity.of_prime_left v.prime hI
  let e := multiplicity v.asIdeal (Ideal.span {d})
  have hdvd : ∀ k : ℕ, v.asIdeal ^ k ∣ Ideal.span {d} ↔ k ≤ e := by
    intro k
    rw [pow_dvd_iff_le_emultiplicity, hfin.emultiplicity_eq_multiplicity]
    exact_mod_cast Iff.rfl
  have hfilter : (Ico 1 B).filter (fun k => d ∈ v.asIdeal ^ k) = Ico 1 (e + 1) := by
    ext k
    simp only [mem_filter, mem_Ico]
    rw [show (d ∈ v.asIdeal ^ k) ↔ (v.asIdeal ^ k ∣ Ideal.span {d}) from
      Ideal.dvd_span_singleton.symm, hdvd k]
    constructor
    · rintro ⟨⟨hk1, _⟩, hke⟩
      exact ⟨hk1, by omega⟩
    · rintro ⟨hk1, hklt⟩
      exact ⟨⟨hk1, by omega⟩, by omega⟩
  rw [hfilter, Nat.card_Ico, Nat.add_sub_cancel]

/-- 所有点对的差非零时，差积非零。 -/
theorem differenceProduct_ne_zero {ι : Type*} [LinearOrder ι]
    {s : Finset ι} {a : ι → R}
    (h : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0) :
    differenceProduct s a ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr h

/-- 主理想差积分解为各差的主理想乘积。 -/
theorem span_differenceProduct {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (a : ι → R) :
    Ideal.span {differenceProduct s a} =
      ∏ ij ∈ indexPairs s, Ideal.span {pairDifference a ij} := by
  rw [differenceProduct, Ideal.prod_span_singleton]

/-- 任意有限点对集合上，主理想乘积的重数等于各重数之和。 -/
private theorem multiplicity_prod_pairDifferences {ι : Type*}
    (v : HeightOneSpectrum R) (t : Finset (ι × ι)) (a : ι → R)
    (h : ∀ ij ∈ t, pairDifference a ij ≠ 0) :
    multiplicity v.asIdeal (∏ ij ∈ t, Ideal.span {pairDifference a ij}) =
      ∑ ij ∈ t, multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert ij t hnot ih =>
    rw [Finset.prod_insert hnot, Finset.sum_insert hnot]
    have hIij : Ideal.span {pairDifference a ij} ≠ (⊥ : Ideal R) := by
      intro hz
      exact h ij (Finset.mem_insert_self ij t)
        (Ideal.span_singleton_eq_bot.mp hz)
    have hIt : ∀ x ∈ t, pairDifference a x ≠ 0 :=
      fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ht0 : ∏ x ∈ t, Ideal.span {pairDifference a x} ≠ (⊥ : Ideal R) := by
      apply Finset.prod_ne_zero_iff.mpr
      intro x hx hz
      exact hIt x hx (Ideal.span_singleton_eq_bot.mp hz)
    have hfin := FiniteMultiplicity.of_prime_left v.prime (mul_ne_zero hIij ht0)
    rw [multiplicity_mul v.prime hfin, ih hIt]

/-- 差积的素位重数是各点对重数之和。 -/
theorem multiplicity_differenceProduct {ι : Type*} [LinearOrder ι]
    (v : HeightOneSpectrum R) {s : Finset ι} {a : ι → R}
    (h : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0) :
    multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) =
      ∑ ij ∈ indexPairs s, multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) := by
  rw [span_differenceProduct]
  exact multiplicity_prod_pairDifferences v (indexPairs s) a h

/-- **E3 的导数读数展开。** `D_P[(Δ)]` 的系数等于各点对差的权重之和。 -/
theorem primeIdealWeight_differenceProduct_eq_sum {ι : Type*} [LinearOrder ι]
    (v : HeightOneSpectrum R) {s : Finset ι} {a : ι → R}
    (h : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0) :
    primeIdealWeight v (Ideal.span {differenceProduct s a}) =
      ∑ ij ∈ indexPairs s, primeIdealWeight v (Ideal.span {pairDifference a ij}) := by
  unfold primeIdealWeight
  rw [multiplicity_differenceProduct v h]
  push_cast
  rfl

/-- 差落入 `P^k` 当且仅当两点在模 `P^k` 下同类。 -/
theorem pairDifference_mem_pow_iff_residue_eq (v : HeightOneSpectrum R) (k : ℕ)
    (a : ι → R) (ij : ι × ι) :
    pairDifference a ij ∈ v.asIdeal ^ k ↔
      primePowerResidue v k a ij.1 = primePowerResidue v k a ij.2 := by
  rw [primePowerResidue, primePowerResidue, Ideal.Quotient.eq]
  change a ij.2 - a ij.1 ∈ v.asIdeal ^ k ↔ a ij.1 - a ij.2 ∈ v.asIdeal ^ k
  constructor <;> intro h
  · have hneg : -(a ij.2 - a ij.1) ∈ v.asIdeal ^ k := (v.asIdeal ^ k).neg_mem h
    simpa using hneg
  · have hneg : -(a ij.1 - a ij.2) ∈ v.asIdeal ^ k := (v.asIdeal ^ k).neg_mem h
    simpa using hneg

/-- 第 `k` 层点对数等于各剩余类内部无序点对数之和。 -/
theorem residuePairCountAt_eq_residuePairCount (v : HeightOneSpectrum R) (k : ℕ)
    [Ring.HasFiniteQuotients R] [Fintype (R ⧸ v.asIdeal ^ k)]
    {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → R) :
    residuePairCountAt v k s a =
      residuePairCount s (primePowerResidue v k a) := by
  classical
  rw [residuePairCountAt, residuePairCount]
  have hpairs : (indexPairs s).filter
      (fun ij => pairDifference a ij ∈ v.asIdeal ^ k) =
      (indexPairs s).filter (fun ij =>
        primePowerResidue v k a ij.1 = primePowerResidue v k a ij.2) := by
    apply Finset.filter_congr
    intro ij _
    exact pairDifference_mem_pow_iff_residue_eq v k a ij
  rw [hpairs]
  rw [card_eq_sum_card_fiberwise
    (s := (indexPairs s).filter (fun ij =>
      primePowerResidue v k a ij.1 = primePowerResidue v k a ij.2))
    (f := fun ij => primePowerResidue v k a ij.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro c _
  let sc := s.filter fun i => primePowerResidue v k a i = c
  have hfilter : ((indexPairs s).filter (fun ij =>
        primePowerResidue v k a ij.1 = primePowerResidue v k a ij.2)).filter
      (fun ij => primePowerResidue v k a ij.1 = c) = indexPairs sc := by
    ext ij
    simp only [sc, indexPairs, mem_filter, mem_product, Finset.mem_univ,
      true_and]
    constructor
    · intro h
      grind
    · intro h
      grind
  rw [hfilter, show residueFiberCard s (primePowerResidue v k a) c = sc.card from rfl]
  exact Finset.card_product_filter_lt (s := sc)

/-- 任意素理想幂的有限商基数为 `Q^k`。 -/
theorem card_quotient_prime_pow [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) (k : ℕ) :
    Nat.card (R ⧸ v.asIdeal ^ k) = Nat.card (R ⧸ v.asIdeal) ^ k := by
  have hpow := cardQuot_pow_of_prime (P := v.asIdeal) v.ne_bot (i := k)
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at hpow
  exact hpow

/-- 每一层都达到均分下界 `∑_{j<n} j/(Q^k)`。 -/
theorem residuePairCountAt_ge_balanced [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) (k : ℕ)
    [Fintype (R ⧸ v.asIdeal ^ k)] [Fintype (R ⧸ v.asIdeal)] (hk : 0 < k)
    {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → R) {n : ℕ}
    (hcard : s.card = n) :
    balancedPairLowerBound (Nat.card (R ⧸ v.asIdeal) ^ k) n ≤
      residuePairCountAt v k s a := by
  haveI : Finite (R ⧸ v.asIdeal ^ k) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k v.ne_bot)
  haveI : Fintype (R ⧸ v.asIdeal ^ k) := Fintype.ofFinite _
  haveI : Finite (R ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI : Fintype (R ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [residuePairCountAt_eq_residuePairCount]
  apply residuePairCount_ge_balanced
    (Nat.card (R ⧸ v.asIdeal) ^ k) (pow_pos (Nat.card_pos) k) n s
    (primePowerResidue v k a) hcard
  · rw [Fintype.card_eq_nat_card, card_quotient_prime_pow v k]

/-- **E3 的分层计数公式。** `B` 大于每一对差的重数时，差积重数等于逐层同余点对数。 -/
theorem multiplicity_differenceProduct_eq_sum_layers {ι : Type*} [LinearOrder ι]
    (v : HeightOneSpectrum R) {s : Finset ι} {a : ι → R}
    (h : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0)
    {B : ℕ} (hB : ∀ ij ∈ indexPairs s,
      multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) < B) :
    multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) =
      ∑ k ∈ Ico 1 B, residuePairCountAt v k s a := by
  rw [multiplicity_differenceProduct v h]
  calc
    ∑ ij ∈ indexPairs s, multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) =
        ∑ ij ∈ indexPairs s, ((Ico 1 B).filter
          fun k => pairDifference a ij ∈ v.asIdeal ^ k).card := by
      apply Finset.sum_congr rfl
      intro ij hij
      exact multiplicity_span_eq_card_pow_dvd v (h ij hij) (hB ij hij)
    _ = ∑ ij ∈ indexPairs s, ∑ k ∈ Ico 1 B,
          if pairDifference a ij ∈ v.asIdeal ^ k then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [Finset.card_filter]
    _ = ∑ k ∈ Ico 1 B, ∑ ij ∈ indexPairs s,
          if pairDifference a ij ∈ v.asIdeal ^ k then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ k ∈ Ico 1 B, residuePairCountAt v k s a := by
      apply Finset.sum_congr rfl
      intro k _
      rw [residuePairCountAt, Finset.card_filter]

/-- **导数读数的逐层形式。** 在统一截断 `B` 下，差积权重等于各层同余点对数之和。 -/
theorem primeIdealWeight_differenceProduct_eq_sum_layers
    {ι : Type*} [LinearOrder ι] (v : HeightOneSpectrum R)
    {s : Finset ι} {a : ι → R}
    (h : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0)
    {B : ℕ} (hB : ∀ ij ∈ indexPairs s,
      multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) < B) :
    primeIdealWeight v (Ideal.span {differenceProduct s a}) =
      ∑ k ∈ Ico 1 B, residuePairCountAt v k s a := by
  unfold primeIdealWeight
  exact_mod_cast multiplicity_differenceProduct_eq_sum_layers v h hB

/-- 有限层范围内的最佳下界总和。 -/
def balancedDifferenceLowerBound (Q n B : ℕ) : ℕ :=
  ∑ k ∈ Ico 1 B, balancedPairLowerBound (Q ^ k) n

/-- 所有点对差重数的统一有限截断：最大值加一。 -/
noncomputable def pairDifferenceMultiplicityBound (v : HeightOneSpectrum R)
    {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → R) : ℕ :=
  (indexPairs s).sup (fun ij => multiplicity v.asIdeal (Ideal.span {pairDifference a ij})) + 1

/-- 每个点对差的重数都严格小于上述统一截断。 -/
theorem multiplicity_pairDifference_lt_bound (v : HeightOneSpectrum R)
    {ι : Type*} [LinearOrder ι] {s : Finset ι} {a : ι → R}
    (ij : ι × ι) (hij : ij ∈ indexPairs s) :
    multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) <
      pairDifferenceMultiplicityBound v s a := by
  unfold pairDifferenceMultiplicityBound
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun ij =>
    multiplicity v.asIdeal (Ideal.span {pairDifference a ij})) hij)

/-- 任意点对差非零的点组都有精确的逐层有限和，无需调用者另给截断 `B`。 -/
theorem multiplicity_differenceProduct_eq_sum_layers_of_ne
    {ι : Type*} [LinearOrder ι] (v : HeightOneSpectrum R)
    {s : Finset ι} {a : ι → R}
    (h : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0) :
    multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) =
      ∑ k ∈ Ico 1 (pairDifferenceMultiplicityBound v s a),
        residuePairCountAt v k s a :=
  multiplicity_differenceProduct_eq_sum_layers v h
    (fun ij hij => multiplicity_pairDifference_lt_bound v ij hij)

/-- **E3 的差积重数下界。** 在每一对差的重数都小于 `B` 时，
`v_P(Δ)` 至少为 `∑_{1≤k<B}∑_{j<n}⌊j/Q^k⌋`。 -/
theorem multiplicity_differenceProduct_ge_balanced
    [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) [Fintype (R ⧸ v.asIdeal)]
    [∀ k, Fintype (R ⧸ v.asIdeal ^ k)]
    {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (a : ι → R) {n B : ℕ}
    (hcard : s.card = n)
    (hne : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0)
    (hB : ∀ ij ∈ indexPairs s,
      multiplicity v.asIdeal (Ideal.span {pairDifference a ij}) < B) :
    balancedDifferenceLowerBound (Nat.card (R ⧸ v.asIdeal)) n B ≤
      multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) := by
  rw [multiplicity_differenceProduct_eq_sum_layers v hne hB,
    balancedDifferenceLowerBound]
  exact Finset.sum_le_sum fun k hk =>
    residuePairCountAt_ge_balanced v k (Finset.mem_Ico.mp hk).1 s a hcard

/-- **E3 任意互异点组的统一最佳下界。** 截断由点组自动给出，无需额外 `hB`。 -/
theorem multiplicity_differenceProduct_ge_balanced_of_ne
    [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) [Fintype (R ⧸ v.asIdeal)]
    [∀ k, Fintype (R ⧸ v.asIdeal ^ k)]
    {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (a : ι → R) {n : ℕ}
    (hcard : s.card = n)
    (hne : ∀ ij ∈ indexPairs s, pairDifference a ij ≠ 0) :
    balancedDifferenceLowerBound (Nat.card (R ⧸ v.asIdeal)) n
        (pairDifferenceMultiplicityBound v s a) ≤
      multiplicity v.asIdeal (Ideal.span {differenceProduct s a}) :=
  multiplicity_differenceProduct_ge_balanced v s a hcard hne
    (fun ij hij => multiplicity_pairDifference_lt_bound v ij hij)

end FormalDerivativeElementary
