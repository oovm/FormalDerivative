import FormalDerivativeElementary.PrimeMultiplicity
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# E2：同时避开素理想平方的局部与有限窗口计数

对固定素理想 `P` 和移位 `h`，商环 `R/P²` 中的坏类恰好是 `0` 与 `-h`。
好类定义为 `a ≠ 0 ∧ a + h ≠ 0`，因而无需选择代表元。若 `h ∈ P²`，两个坏类重合，
否则它们不同。对互异素理想集，中国剩余定理把全局好类与逐位置好类的直积等同起来。

本模块只处理每个有限素理想集的精确计数，不证明无限筛的自然密度。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum Ideal

attribute [local instance] Classical.propDecidable

variable {R : Type*} [CommRing R]

/-- 模 `P²` 后同时避开 `0` 与 `-h` 的剩余类。 -/
def SquarefreePairLocal (P : Ideal R) (h : R) : Type _ :=
  {a : R ⧸ P ^ 2 // a ≠ 0 ∧ a + Ideal.Quotient.mk (P ^ 2) h ≠ 0}

/-- 局部坏类的有限集合。 -/
noncomputable def squarefreePairBadClasses (P : Ideal R) (h : R) :
    Finset (R ⧸ P ^ 2) := by
  classical
  exact {0, -Ideal.Quotient.mk (P ^ 2) h}

section Dedekind

variable [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

/-- 非零素理想平方的商是有限类型。 -/
noncomputable instance instFintypeQuotientPrimeSquared (v : HeightOneSpectrum R) :
    Fintype (R ⧸ v.asIdeal ^ 2) := by
  haveI : Finite (R ⧸ v.asIdeal ^ 2) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero 2 v.ne_bot)
  exact Fintype.ofFinite _

/-- 好类子类型可判定，便于用有限集基数计数。 -/
noncomputable instance instDecidablePredSquarefreePair (v : HeightOneSpectrum R) (h : R) :
    DecidablePred fun a : R ⧸ v.asIdeal ^ 2 => a ≠ 0 ∧ a + Ideal.Quotient.mk _ h ≠ 0 :=
  Classical.decPred _

/-- 好类恰好是坏类补集。 -/
noncomputable def squarefreePairLocalEquivNotMemBad (v : HeightOneSpectrum R) (h : R) :
    SquarefreePairLocal v.asIdeal h ≃
      {a : R ⧸ v.asIdeal ^ 2 // a ∉ squarefreePairBadClasses v.asIdeal h} := by
  classical
  apply Equiv.subtypeEquivRight
  intro a
  simp [SquarefreePairLocal, squarefreePairBadClasses, not_or, eq_neg_iff_add_eq_zero]

/-- `h ∈ P²` 当且仅当 `0 = -h (mod P²)`，即两个坏类重合。 -/
theorem neg_mk_eq_zero_iff_mem_sq (v : HeightOneSpectrum R) (h : R) :
    -(Ideal.Quotient.mk (v.asIdeal ^ 2) h) = 0 ↔ h ∈ v.asIdeal ^ 2 := by
  rw [neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- 两个坏类是否相同，恰好由 `h` 是否落入 `P²` 决定。 -/
theorem zero_eq_neg_mk_iff_mem_sq (v : HeightOneSpectrum R) (h : R) :
    (0 : R ⧸ v.asIdeal ^ 2) = -Ideal.Quotient.mk _ h ↔ h ∈ v.asIdeal ^ 2 := by
  rw [← neg_mk_eq_zero_iff_mem_sq v h]
  exact eq_comm

/-- **E2 局部精确公式。** `#good = #(R/P²) - 1`（`h∈P²`）或 `-2`（否则）。 -/
theorem card_squarefreePairLocal (v : HeightOneSpectrum R) (h : R) :
    Nat.card (SquarefreePairLocal v.asIdeal h) =
      Nat.card (R ⧸ v.asIdeal ^ 2) -
        if h ∈ v.asIdeal ^ 2 then 1 else 2 := by
  classical
  let bad := squarefreePairBadClasses v.asIdeal h
  have hbad : bad.card = if h ∈ v.asIdeal ^ 2 then 1 else 2 := by
    by_cases hh : h ∈ v.asIdeal ^ 2
    · rw [if_pos hh]
      have heq : -(Ideal.Quotient.mk (v.asIdeal ^ 2) h) = 0 :=
        neg_mk_eq_zero_iff_mem_sq v h |>.mpr hh
      change (squarefreePairBadClasses v.asIdeal h).card = 1
      simp [squarefreePairBadClasses, heq]
    · rw [if_neg hh]
      have hne : (0 : R ⧸ v.asIdeal ^ 2) ≠ -Ideal.Quotient.mk _ h := by
        intro heq
        exact hh (zero_eq_neg_mk_iff_mem_sq v h |>.mp heq)
      change (squarefreePairBadClasses v.asIdeal h).card = 2
      simp [squarefreePairBadClasses, hne]
  have hcard : Fintype.card {a : R ⧸ v.asIdeal ^ 2 // a ∉ bad} =
      Fintype.card (R ⧸ v.asIdeal ^ 2) - bad.card := by
    rw [Fintype.card_subtype_compl (fun a => a ∈ bad)]
    congr 1
    rw [Fintype.card_subtype (fun a => a ∈ bad)]
    simp
  rw [Nat.card_congr (squarefreePairLocalEquivNotMemBad v h),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hbad]

/-- 素理想平方的商基数是剩余域基数的平方。 -/
theorem card_quotient_prime_sq (v : HeightOneSpectrum R) :
    Nat.card (R ⧸ v.asIdeal ^ 2) = Nat.card (R ⧸ v.asIdeal) ^ 2 := by
  have hpow := cardQuot_pow_of_prime (P := v.asIdeal) v.ne_bot (i := 2)
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at hpow
  exact hpow

/-- 局部公式的 `Q² - 1` 或 `Q² - 2` 形式。 -/
theorem card_squarefreePairLocal_eq (v : HeightOneSpectrum R) (h : R) :
    Nat.card (SquarefreePairLocal v.asIdeal h) =
      Nat.card (R ⧸ v.asIdeal) ^ 2 - if h ∈ v.asIdeal ^ 2 then 1 else 2 := by
  classical
  rw [card_squarefreePairLocal, card_quotient_prime_sq]

/-- 二阶导数检测与同余禁类的对应：主理想重数小于二当且仅当元素不在 `P²`。 -/
theorem multiplicity_span_lt_two_iff_not_mem_sq (v : HeightOneSpectrum R)
    {a : R} (ha : a ≠ 0) :
    multiplicity v.asIdeal (Ideal.span {a}) < 2 ↔ a ∉ v.asIdeal ^ 2 := by
  have hI : Ideal.span {a} ≠ ⊥ := by
    intro h
    exact ha (Ideal.span_singleton_eq_bot.mp h)
  have hfin := FiniteMultiplicity.of_prime_left v.prime hI
  have hdvd : (v.asIdeal ^ 2 ∣ Ideal.span {a}) ↔
      2 ≤ multiplicity v.asIdeal (Ideal.span {a}) := by
    rw [pow_dvd_iff_le_emultiplicity, hfin.emultiplicity_eq_multiplicity]
    norm_cast
  rw [← not_le, ← hdvd]
  exact not_congr Ideal.dvd_span_singleton

/-- 第 `i` 个局部商因子的投影。 -/
noncomputable def squarefreePairWindowFactor {ι : Type*} (s : Finset ι)
    (P : ι → HeightOneSpectrum R) (i : ι) (hi : i ∈ s) :
    R ⧸ ∏ j ∈ s, (P j).asIdeal ^ 2 →+* R ⧸ (P i).asIdeal ^ 2 :=
  Ideal.Quotient.factor (by
    apply Ideal.dvd_iff_le.mp
    exact Finset.dvd_prod_of_mem _ hi)

/-- 有限窗口的全局好类：模 `M = ∏_{P∈S} P²` 后，每个局部条件都成立。 -/
def SquarefreePairWindow {ι : Type*} (s : Finset ι)
    (P : ι → HeightOneSpectrum R) (h : R) : Type _ :=
  {a : R ⧸ ∏ i ∈ s, (P i).asIdeal ^ 2 //
    ∀ i (hi : i ∈ s),
      squarefreePairWindowFactor s P i hi a ≠ 0 ∧
      squarefreePairWindowFactor s P i hi a + Ideal.Quotient.mk _ h ≠ 0}

/-- **E2：CRT 把全局好类等同于各局部好类的直积。** 这里 `s` 中素位必须互异。 -/
noncomputable def squarefreePairWindowEquivPi {ι : Type*} (s : Finset ι)
    (P : ι → HeightOneSpectrum R) (h : R)
    (hP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ≠ P j) :
    SquarefreePairWindow s P h ≃ ∀ i : s, SquarefreePairLocal (P i).asIdeal h := by
  let M : Ideal R := ∏ i ∈ s, (P i).asIdeal ^ 2
  have hprime : ∀ i ∈ s, Prime (P i).asIdeal := fun i _ => (P i).prime
  have hP' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).asIdeal ≠ (P j).asIdeal := by
    intro i hi j hj hij heq
    exact hP i hi j hj hij (HeightOneSpectrum.ext heq)
  let crt : R ⧸ M ≃+* ∀ i : s, R ⧸ (P i).asIdeal ^ 2 :=
    IsDedekindDomain.quotientEquivPiOfFinsetProdEq M
      (fun i => (P i).asIdeal) (fun _ => 2) hprime hP' rfl
  let Q : (i : s) → R ⧸ (P i).asIdeal ^ 2 → Prop := fun i a =>
    a ≠ 0 ∧ a + Ideal.Quotient.mk _ h ≠ 0
  have hcomp : ∀ (a : R ⧸ M) (i : s),
      squarefreePairWindowFactor s P i i.2 a = crt a i := by
    intro a i
    induction a using Quotient.inductionOn with
    | h x => exact Ideal.Quotient.factor_mk _ x
  apply Equiv.trans (Equiv.subtypeEquiv crt.toEquiv ?_)
    (Equiv.subtypePiEquivPi (p := Q))
  intro a
  change (∀ i (hi : i ∈ s),
    squarefreePairWindowFactor s P i hi a ≠ 0 ∧
      squarefreePairWindowFactor s P i hi a + Ideal.Quotient.mk _ h ≠ 0) ↔
    ∀ i : s, Q i (crt a i)
  simp_rw [← hcomp a]
  constructor
  · intro ha i
    exact ha i i.2
  · intro ha i hi
    exact ha ⟨i, hi⟩

/-- **E2 的有限窗口精确乘积公式。** -/
theorem card_squarefreePairWindow {ι : Type*} (s : Finset ι)
    (P : ι → HeightOneSpectrum R) (h : R)
    (hP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ≠ P j) :
    Nat.card (SquarefreePairWindow s P h) =
      ∏ i ∈ s, (Nat.card (R ⧸ (P i).asIdeal) ^ 2 -
        if h ∈ (P i).asIdeal ^ 2 then 1 else 2) := by
  classical
  rw [Nat.card_congr (squarefreePairWindowEquivPi s P h hP), Nat.card_pi]
  simp_rw [card_squarefreePairLocal_eq]
  exact Finset.prod_coe_sort s (fun i =>
    Nat.card (R ⧸ (P i).asIdeal) ^ 2 - if h ∈ (P i).asIdeal ^ 2 then 1 else 2)

end Dedekind

end FormalDerivativeElementary
