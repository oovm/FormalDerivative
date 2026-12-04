import FormalDerivativeElementary.DifferenceValuation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# 非主素理想上的 Q 进制数字点列

设 `P` 是 Dedekind 整环的高度一素理想，`Q = |R/P|`。取剩余类代表和
`π ∈ P \ P²`，用 `i` 的 `Q` 进制数字递归构造 `a_i`。这里不要求 `P` principal。

核心结果是：对 `i ≤ j` 和任意 `k`，
`a_j - a_i ∈ P^k ↔ Q^k ∣ j - i`。
因此前 `n` 个点在每一层的同余点对数与整数 `0,…,n-1` 完全相同。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum Ideal Finset

attribute [local instance] Classical.propDecidable

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- `Fin Q` 的零数字。 -/
def zeroDigit {Q : ℕ} (hQ : 0 < Q) : Fin Q := ⟨0, hQ⟩

/-- 一个把零数字送到零剩余类的等价。 -/
noncomputable def zeroResidueEquiv (v : HeightOneSpectrum R)
    [Fintype (R ⧸ v.asIdeal)] (hQ : 0 < Nat.card (R ⧸ v.asIdeal)) :
    Fin (Nat.card (R ⧸ v.asIdeal)) ≃ R ⧸ v.asIdeal := by
  let Q := Nat.card (R ⧸ v.asIdeal)
  let z : Fin Q := zeroDigit hQ
  let e₀ : Fin Q ≃ R ⧸ v.asIdeal :=
    (finCongr Fintype.card_eq_nat_card).symm.trans (Fintype.equivFin _).symm
  exact (Equiv.swap z (e₀.symm 0)).trans e₀

theorem zeroResidueEquiv_zero (v : HeightOneSpectrum R)
    [Fintype (R ⧸ v.asIdeal)] (hQ : 0 < Nat.card (R ⧸ v.asIdeal)) :
    zeroResidueEquiv v hQ (zeroDigit hQ) = 0 := by
  unfold zeroResidueEquiv
  simp only [Equiv.trans_apply]
  rw [Equiv.swap_apply_left]
  exact Equiv.symm_apply_apply _ _

/-- 剩余类代表；零类特别取代表元 `0`。 -/
noncomputable def residueRepresentative {v : HeightOneSpectrum R} {Q : ℕ}
    (e : Fin Q ≃ R ⧸ v.asIdeal)
    (d : Fin Q) : R :=
  if e d = 0 then 0 else Quotient.out (e d)

theorem mk_residueRepresentative {v : HeightOneSpectrum R} {Q : ℕ}
    (e : Fin Q ≃ R ⧸ v.asIdeal) (d : Fin Q) :
    Ideal.Quotient.mk v.asIdeal (residueRepresentative e d) = e d := by
  unfold residueRepresentative
  split_ifs with h
  · simp [h]
  · exact Ideal.Quotient.mk_out (e d)

theorem residueRepresentative_zero {v : HeightOneSpectrum R} {Q : ℕ} (hQ : 0 < Q)
    (e : Fin Q ≃ R ⧸ v.asIdeal) (he0 : e (zeroDigit hQ) = 0) :
    residueRepresentative e (zeroDigit hQ) = 0 := by
  unfold residueRepresentative
  simp [he0]

/-- 自然数 `i` 的第 `0` 个 `Q` 进制数字。 -/
def digitIndex {Q : ℕ} (hQ : 0 < Q) (i : ℕ) : Fin Q :=
  ⟨i % Q, Nat.mod_lt i hQ⟩

/-- 由剩余类代表和统一化子定义的数字点列。 -/
noncomputable def digitPoint {v : HeightOneSpectrum R} {Q : ℕ} (hQ : 1 < Q)
    (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R) : ℕ → R
  | i =>
    if i = 0 then 0
    else residueRepresentative e (digitIndex (Q := Q) (by omega) i) +
      π * digitPoint hQ e π (i / Q)
termination_by i => i
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹i ≠ 0›) hQ

theorem digitPoint_zero {v : HeightOneSpectrum R} {Q : ℕ} (hQ : 1 < Q)
    (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R) : digitPoint hQ e π 0 = 0 := by
  rw [digitPoint]
  simp

/-- 点列的逐位递推式；在 `i=0` 时使用零类的代表也是 `0`。 -/
theorem digitPoint_eq {v : HeightOneSpectrum R} {Q : ℕ} (hQ : 1 < Q)
    (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0) (i : ℕ) :
    digitPoint hQ e π i =
      residueRepresentative e (digitIndex (Q := Q) (by omega) i) +
        π * digitPoint hQ e π (i / Q) := by
  by_cases hi : i = 0
  · subst i
    have hidx : digitIndex (Q := Q) (by omega) 0 = zeroDigit (Q := Q) (by omega) := by
      apply Fin.ext
      simp [digitIndex, zeroDigit]
    rw [digitPoint_zero, Nat.zero_div, digitPoint_zero, hidx,
      residueRepresentative_zero (by omega) e he0]
    ring
  · rw [digitPoint]
    simp only [hi, ↓reduceIte]

/-- 由 `v(π)=-1` 得到的约化等价：`πx ∈ P^(k+1) ↔ x ∈ P^k`。 -/
theorem uniformizer_mul_mem_pow_iff (v : HeightOneSpectrum R) {π : R}
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (k : ℕ) (x : R) :
    π * x ∈ v.asIdeal ^ (k + 1) ↔ x ∈ v.asIdeal ^ k := by
  have hπpos : 0 < v.intValuation π := by
    rw [hπ]
    exact WithZero.exp_pos
  rw [hπ] at hπpos
  have hπmem : π ∈ v.asIdeal := by
    rw [← pow_one v.asIdeal]
    exact (v.intValuation_le_pow_iff_mem π 1).mp (by
      rw [hπ]
      exact le_refl _)
  constructor
  · intro hx
    have hval : v.intValuation (π * x) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_mem (π * x) (k + 1)).mpr hx
    rw [map_mul, hπ] at hval
    have hpow : WithZero.exp (-((k + 1 : ℕ) : ℤ)) =
        WithZero.exp (-1 : ℤ) * WithZero.exp (-(k : ℤ)) := by
      rw [← WithZero.exp_add]
      congr 1
      push_cast
      ring
    rw [hpow] at hval
    have hxval : v.intValuation x ≤ WithZero.exp (-(k : ℤ)) := by
      exact (mul_le_mul_iff_right₀ hπpos).mp hval
    exact (v.intValuation_le_pow_iff_mem x k).mp hxval
  · intro hx
    rw [pow_succ']
    exact Ideal.mul_mem_mul hπmem hx

/-- 若两个点在模 `P` 下同余，则它们的最低数字相同。 -/
theorem digitIndex_eq_of_digitPoint_sub_mem (v : HeightOneSpectrum R)
    {Q : ℕ} (hQ : 1 < Q) (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ))
    {i j k : ℕ} (hk : 1 ≤ k)
    (h : digitPoint hQ e π j - digitPoint hQ e π i ∈ v.asIdeal ^ k) :
    digitIndex (Q := Q) (by omega) i = digitIndex (Q := Q) (by omega) j := by
  have hπmem : π ∈ v.asIdeal := by
    rw [← pow_one v.asIdeal]
    exact (v.intValuation_le_pow_iff_mem π 1).mp (by
      rw [hπ]
      exact le_refl _)
  have hP : digitPoint hQ e π j - digitPoint hQ e π i ∈ v.asIdeal := by
    have hpow := Ideal.pow_le_pow_right hk h
    rwa [pow_one] at hpow
  rw [digitPoint_eq hQ e π he0 i, digitPoint_eq hQ e π he0 j] at hP
  have hπi : π * digitPoint hQ e π (i / Q) ∈ v.asIdeal :=
    Ideal.mul_mem_right _ _ hπmem
  have hπj : π * digitPoint hQ e π (j / Q) ∈ v.asIdeal :=
    Ideal.mul_mem_right _ _ hπmem
  have hrep : residueRepresentative e (digitIndex (Q := Q) (by omega) j) -
      residueRepresentative e (digitIndex (Q := Q) (by omega) i) ∈ v.asIdeal := by
    have hz := v.asIdeal.sub_mem hP (v.asIdeal.sub_mem hπj hπi)
    convert hz using 1
    ring
  have hq : Ideal.Quotient.mk v.asIdeal
      (residueRepresentative e (digitIndex (Q := Q) (by omega) j)) =
      Ideal.Quotient.mk v.asIdeal
        (residueRepresentative e (digitIndex (Q := Q) (by omega) i)) :=
    Ideal.Quotient.eq.mpr hrep
  rw [mk_residueRepresentative, mk_residueRepresentative] at hq
  exact e.injective hq.symm

/-- 同余的最低位给出 `j-i=Q*(j/Q-i/Q)`。 -/
private theorem div_sub_div_eq_of_mod_eq {Q i j : ℕ} (_hQ : 0 < Q)
    (hij : i ≤ j) (hmod : i % Q = j % Q) :
    j - i = Q * (j / Q - i / Q) := by
  have hi := Nat.div_add_mod i Q
  have hj := Nat.div_add_mod j Q
  have hqle : i / Q ≤ j / Q := Nat.div_le_div_right (c := Q) hij
  have hq := Nat.mul_sub_left_distrib Q (j / Q) (i / Q)
  omega

/-- 最低数字相同时，两点差恰好提出一个 `π`。 -/
theorem digitPoint_sub_eq_of_digitIndex_eq {v : HeightOneSpectrum R} {Q : ℕ} (hQ : 1 < Q)
    (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0) {i j : ℕ}
    (hd : digitIndex (Q := Q) (by omega) i = digitIndex (Q := Q) (by omega) j) :
    digitPoint hQ e π j - digitPoint hQ e π i =
      π * (digitPoint hQ e π (j / Q) - digitPoint hQ e π (i / Q)) := by
  have hr : residueRepresentative e (digitIndex (Q := Q) (by omega) i) =
      residueRepresentative e (digitIndex (Q := Q) (by omega) j) := congrArg _ hd
  rw [digitPoint_eq hQ e π he0 i, digitPoint_eq hQ e π he0 j, hr]
  ring

/-- **核心差分整除等价。** 不要求 `P` principal，也不要求指标有上界。 -/
theorem digitPoint_sub_mem_pow_iff (v : HeightOneSpectrum R)
    {Q : ℕ} (hQ : 1 < Q) (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (k : ℕ) :
    ∀ {i j : ℕ}, i ≤ j →
      (digitPoint hQ e π j - digitPoint hQ e π i ∈ v.asIdeal ^ k ↔
        Q ^ k ∣ j - i) := by
  induction k with
  | zero =>
      intro i j hij
      simp only [pow_zero, Nat.one_dvd, iff_true]
      rw [Ideal.one_eq_top]
      exact Submodule.mem_top (R := R)
  | succ k ih =>
      intro i j hij
      have hQpos : 0 < Q := by omega
      constructor
      · intro hmem
        have hdig := digitIndex_eq_of_digitPoint_sub_mem v hQ e π he0 hπ
          (k := k + 1) (by omega) hmem
        have hmod : i % Q = j % Q := congrArg Fin.val hdig
        have hqle : i / Q ≤ j / Q := Nat.div_le_div_right (c := Q) hij
        have hsub := div_sub_div_eq_of_mod_eq hQpos hij hmod
        have hrec := digitPoint_sub_eq_of_digitIndex_eq hQ e π he0 hdig
        rw [hrec] at hmem
        have hparent : digitPoint hQ e π (j / Q) -
            digitPoint hQ e π (i / Q) ∈ v.asIdeal ^ k :=
          (uniformizer_mul_mem_pow_iff v hπ k _).mp hmem
        have hdiv : Q ^ k ∣ j / Q - i / Q := (ih hqle).mp hparent
        rw [pow_succ', hsub]
        exact mul_dvd_mul_left Q hdiv
      · intro hdvd
        have hQdvd : Q ∣ j - i := by
          rw [pow_succ'] at hdvd
          exact dvd_trans (dvd_mul_right Q (Q ^ k)) hdvd
        have hmod : i % Q = j % Q :=
          (Nat.modEq_iff_dvd' hij).mpr hQdvd
        have hdig : digitIndex hQpos i = digitIndex hQpos j := Fin.ext hmod
        have hqle : i / Q ≤ j / Q := Nat.div_le_div_right (c := Q) hij
        have hsub := div_sub_div_eq_of_mod_eq hQpos hij hmod
        rw [pow_succ', hsub] at hdvd
        have hdiv : Q ^ k ∣ j / Q - i / Q :=
          (Nat.mul_dvd_mul_iff_left hQpos).mp hdvd
        have hparent : digitPoint hQ e π (j / Q) -
            digitPoint hQ e π (i / Q) ∈ v.asIdeal ^ k :=
          (ih hqle).mpr hdiv
        have hrec := digitPoint_sub_eq_of_digitIndex_eq hQ e π he0 hdig
        rw [hrec]
        exact (uniformizer_mul_mem_pow_iff v hπ k _).mpr hparent

/-- 数字点列在所有自然数指标上全局单射。 -/
theorem digitPoint_injective (v : HeightOneSpectrum R)
    {Q : ℕ} (hQ : 1 < Q) (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    Function.Injective (digitPoint hQ e π) := by
  have hforce : ∀ {i j : ℕ}, i ≤ j →
      digitPoint hQ e π i = digitPoint hQ e π j → i = j := by
    intro i j hij heq
    by_contra hne
    have hltij : i < j := by omega
    let d := j - i
    have hdpos : 0 < d := by omega
    let k := d
    have hmem : digitPoint hQ e π j - digitPoint hQ e π i ∈ v.asIdeal ^ k := by
      rw [heq]
      simp
    have hdvd : Q ^ k ∣ d :=
      (digitPoint_sub_mem_pow_iff v hQ e π he0 hπ k hij).mp hmem
    have hsmall : d < Q ^ d := Nat.lt_pow_self hQ
    have hzero : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsmall
    omega
  intro i j heq
  rcases le_total i j with hij | hji
  · exact hforce hij heq
  · exact (hforce hji heq.symm).symm

/-- 固定较小指标时，满足 `i<j<n` 且 `q∣j-i` 的 `j` 的个数。 -/
private theorem count_dvd_sub_range_of_digits (n q i : ℕ) (hi : i < n) :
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

/-- **每一层的精确计数。** 前 `n` 个数字点达到 balanced lower bound。 -/
theorem residuePairCountAt_digitPoint (v : HeightOneSpectrum R)
    {Q : ℕ} (hQ : 1 < Q) (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (n k : ℕ) :
    residuePairCountAt v k (range n) (digitPoint hQ e π) =
      balancedPairLowerBound (Q ^ k) n := by
  let q := Q ^ k
  rw [balancedPairLowerBound]
  unfold residuePairCountAt
  rw [Finset.card_filter]
  have hsum : ∑ ij ∈ indexPairs (range n),
      (if pairDifference (digitPoint hQ e π) ij ∈ v.asIdeal ^ k
        then 1 else 0 : ℕ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ q ∣ j - i then 1 else 0 : ℕ) := by
    rw [indexPairs]
    simp only [Finset.sum_filter]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    change (if i < j then (if pairDifference (digitPoint hQ e π) (i, j) ∈
      v.asIdeal ^ k then (1 : ℕ) else 0) else 0) =
      (if i < j ∧ q ∣ j - i then 1 else 0)
    by_cases hij : i < j
    · simp only [hij, ite_true, true_and]
      have hmem : pairDifference (digitPoint hQ e π) (i, j) ∈ v.asIdeal ^ k ↔
          q ∣ j - i := by
        exact digitPoint_sub_mem_pow_iff v hQ e π he0 hπ k (Nat.le_of_lt hij)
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
      exact count_dvd_sub_range_of_digits n q i (mem_range.mp hi)
    _ = ∑ j ∈ range n, j / q := by
      exact sum_range_reflect (fun j => j / q) n

/-- 在任意有限商 Dedekind 高度一素理想上，存在全局互异的点列，
且其前 `n` 项在第 `k` 层恰好达到 balanced lower bound。 -/
theorem exists_injective_digitPoint_balanced [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) (n k : ℕ) :
    ∃ a : ℕ → R, Function.Injective a ∧
      residuePairCountAt v k (range n) a =
        balancedPairLowerBound (Nat.card (R ⧸ v.asIdeal) ^ k) n := by
  haveI : Finite (R ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI : Fintype (R ⧸ v.asIdeal) := Fintype.ofFinite _
  haveI : Nontrivial (R ⧸ v.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
  let Q := Nat.card (R ⧸ v.asIdeal)
  have hQpos : 0 < Q := Nat.card_pos
  have hQ : 1 < Q := by
    rw [show Q = Fintype.card (R ⧸ v.asIdeal) from Fintype.card_eq_nat_card.symm]
    exact Fintype.one_lt_card
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let e : Fin Q ≃ R ⧸ v.asIdeal := zeroResidueEquiv v hQpos
  have he0 : e (zeroDigit hQpos) = 0 := zeroResidueEquiv_zero v hQpos
  let a := digitPoint hQ e π
  refine ⟨a, digitPoint_injective v hQ e π he0 hπ, ?_⟩
  exact residuePairCountAt_digitPoint v hQ e π he0 hπ n k

/-- 数字点列的每个差都非零。 -/
theorem pairDifference_digitPoint_ne_zero (v : HeightOneSpectrum R)
    {Q : ℕ} (hQ : 1 < Q) (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ))
    {ij : ℕ × ℕ} (hij : ij ∈ indexPairs (range n)) :
    pairDifference (digitPoint hQ e π) ij ≠ 0 := by
  have hlt : ij.1 < ij.2 := (mem_indexPairs.mp hij).2.2
  intro hzero
  have heq : digitPoint hQ e π ij.2 = digitPoint hQ e π ij.1 := by
    simpa [pairDifference, sub_eq_zero] using hzero
  exact ne_of_lt hlt (digitPoint_injective v hQ e π he0 hπ heq.symm)

/-- 数字点列的任意点对差重数都小于 `n`；`B=n` 是统一截断。 -/
theorem multiplicity_pairDifference_digitPoint_lt (v : HeightOneSpectrum R)
    {Q : ℕ} (hQ : 1 < Q) (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ))
    {n : ℕ} (ij : ℕ × ℕ) (hij : ij ∈ indexPairs (range n)) :
    multiplicity v.asIdeal (Ideal.span {pairDifference (digitPoint hQ e π) ij}) < n := by
  have hlt : ij.1 < ij.2 := (mem_indexPairs.mp hij).2.2
  have hjn : ij.2 < n := mem_range.mp (mem_indexPairs.mp hij).2.1
  have hne := pairDifference_digitPoint_ne_zero v hQ e π he0 hπ hij
  have hdvd_iff : ∀ k, Q ^ k ∣ ij.2 - ij.1 ↔
      pairDifference (digitPoint hQ e π) ij ∈ v.asIdeal ^ k := fun k =>
    (digitPoint_sub_mem_pow_iff v hQ e π he0 hπ k (Nat.le_of_lt hlt)).symm
  let m := multiplicity v.asIdeal (Ideal.span {pairDifference (digitPoint hQ e π) ij})
  have hm_dvd : v.asIdeal ^ m ∣ Ideal.span {pairDifference (digitPoint hQ e π) ij} :=
    pow_multiplicity_dvd _ _
  have hmem : pairDifference (digitPoint hQ e π) ij ∈ v.asIdeal ^ m :=
    Ideal.dvd_span_singleton.mp hm_dvd
  have hQdvd : Q ^ m ∣ ij.2 - ij.1 := (hdvd_iff m).mpr hmem
  have hpos : 0 < ij.2 - ij.1 := Nat.sub_pos_of_lt hlt
  have hle : Q ^ m ≤ ij.2 - ij.1 := Nat.le_of_dvd hpos hQdvd
  have hQ2 : 2 ≤ Q := hQ
  have h2 : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ]
      omega
  have hpow_le : m + 1 ≤ Q ^ m := (h2 m).trans (Nat.pow_le_pow_left hQ2 m)
  have hdiff_lt : ij.2 - ij.1 < n := by omega
  omega

/-- **同一数字点组在所有层同时取等。** 差积重数等于有限截断
`Ico 1 n` 上的全部 balanced 层之和。 -/
theorem multiplicity_differenceProduct_digitPoint_eq_balanced_sum
    [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) [Fintype (R ⧸ v.asIdeal)]
    {Q : ℕ} (hQ : 1 < Q) [Fintype (R ⧸ v.asIdeal ^ n)]
    (e : Fin Q ≃ R ⧸ v.asIdeal) (π : R)
    (he0 : e (zeroDigit (Q := Q) (by omega)) = 0)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (n : ℕ) :
    multiplicity v.asIdeal (Ideal.span {differenceProduct (range n) (digitPoint hQ e π)}) =
      ∑ k ∈ Ico 1 n, balancedPairLowerBound (Q ^ k) n := by
  rw [multiplicity_differenceProduct_eq_sum_layers v
    (h := fun ij hij => pairDifference_digitPoint_ne_zero v hQ e π he0 hπ hij)
    (B := n) (hB := fun ij hij => multiplicity_pairDifference_digitPoint_lt
      v hQ e π he0 hπ ij hij)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [residuePairCountAt_digitPoint v hQ e π he0 hπ n k]

/-- 任意有限商 Dedekind 素位上的总存在形式：无需调用者显式提供商环有限实例。 -/
theorem exists_injective_differenceProduct_balanced_sum
    [Ring.HasFiniteQuotients R] (v : HeightOneSpectrum R) (n : ℕ) :
    ∃ a : ℕ → R, Function.Injective a ∧
      multiplicity v.asIdeal (Ideal.span {differenceProduct (range n) a}) =
        ∑ k ∈ Ico 1 n, balancedPairLowerBound (Nat.card (R ⧸ v.asIdeal) ^ k) n := by
  haveI : Finite (R ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI : Fintype (R ⧸ v.asIdeal) := Fintype.ofFinite _
  haveI : Finite (R ⧸ v.asIdeal ^ n) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n v.ne_bot)
  haveI : Fintype (R ⧸ v.asIdeal ^ n) := Fintype.ofFinite _
  haveI : Nontrivial (R ⧸ v.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
  let Q := Nat.card (R ⧸ v.asIdeal)
  have hQpos : 0 < Q := Nat.card_pos
  have hQ : 1 < Q := by
    rw [show Q = Fintype.card (R ⧸ v.asIdeal) from Fintype.card_eq_nat_card.symm]
    exact Fintype.one_lt_card
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let e : Fin Q ≃ R ⧸ v.asIdeal := zeroResidueEquiv v hQpos
  have he0 : e (zeroDigit hQpos) = 0 := zeroResidueEquiv_zero v hQpos
  let a := digitPoint hQ e π
  refine ⟨a, digitPoint_injective v hQ e π he0 hπ, ?_⟩
  exact multiplicity_differenceProduct_digitPoint_eq_balanced_sum
    (n := n) v hQ e π he0 hπ n

end FormalDerivativeElementary
