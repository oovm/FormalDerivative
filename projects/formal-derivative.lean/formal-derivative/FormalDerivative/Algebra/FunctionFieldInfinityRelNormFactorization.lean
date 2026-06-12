import FormalDerivative.Algebra.FunctionFieldInfinityRelNormDegree
import FormalDerivative.Algebra.FunctionFieldInfinityZeroPart
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# 倒数图相对理想范数的局部分解

设 `A = ↥(infinityPolynomials F K)`、`B = InfinityIntegers F K`，底域为
`k = ↥(infinityChartField F K)`。本文件把
`FunctionFieldRelNormFactorization.lean` 的局部指数公式镜像到倒数图：

* `infinityEmultiplicity_relNorm_eq_sum`：任意非零理想 `I` 的扩张重数公式；
* `infinityMultiplicity_relNorm_eq_sum`：`multiplicity` 形式；
* `infinityMultiplicity_relNorm_differentIdeal_eq_sum`：取 `I = 𝔇∞`，
  右端为 `∑_{Q | p} f_Q * v_Q(𝔇∞)`。

特别取 `p = (Y)`（`Y = infinityChartX F K`），得到所有位于 `Y = 0` 上方的
无穷远位置的局部和。这里不把 `infinityOverZero` 与 `primesOver` 另行等同：
前者按定义就是后者的成员谓词，求和转换只使用这一定义及
`HeightOneSpectrum` 与非零素理想之间的一一对应。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
-- 与其他倒数图文件相同：隐性代数实例与 `infinityChart_tower` 的 defeq
-- 只在默认透明度下成立。
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 实例基础设施 -/

/-- `B` 在 `A` 上整；这是下方非零理想非零等论证所需的实例。 -/
noncomputable instance infinityRelNormFactorizationIntegersIsIntegral :
    Algebra.IsIntegral (InfinityPolynomialRing F K) (InfinityIntegerRing F K) :=
  IsIntegralClosure.isIntegral_algebra
    (R := InfinityPolynomialRing F K) (B := K)

/-- `p.primesOver B` 的有限性。`Module.Finite A B` 与一维 Dedekind 情形
由 Mathlib 的准有限性实例给出所需的 `Algebra.QuasiFinite`。 -/
noncomputable instance infinityPrimesOverFintype
    (p : Ideal (InfinityPolynomialRing F K)) :
    Fintype (p.primesOver (InfinityIntegerRing F K)) :=
  (Algebra.QuasiFinite.finite_primesOver
    (R := InfinityPolynomialRing F K) (S := InfinityIntegerRing F K) p).fintype

/-! ## 素理想情形的局部计算 -/

/-- **倒数图素理想情形**：若 `q` 是 `B` 中的素理想，则

`v_p(N(q)) = ∑_{Q | p} f_Q · v_Q(q)`。 -/
private theorem infinityEmultiplicity_relNorm_prime
    (p : Ideal (InfinityPolynomialRing F K)) [p.IsMaximal] (hp : p ≠ ⊥)
    (q : Ideal (InfinityIntegerRing F K)) (hq : Prime q) :
    emultiplicity p (Ideal.relNorm (InfinityPolynomialRing F K) q) =
      ((∑ Q : p.primesOver (InfinityIntegerRing F K),
          (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
            (InfinityPolynomialRing F K) *
            multiplicity (Q : Ideal (InfinityIntegerRing F K)) q : ℕ) : ℕ∞) := by
  classical
  have hq_ne_bot : q ≠ ⊥ := hq.ne_zero
  have hq_prime : q.IsPrime := Ideal.isPrime_of_prime hq
  have hq_max : q.IsMaximal := Ideal.IsPrime.isMaximal hq_prime hq_ne_bot
  let p' : Ideal (InfinityPolynomialRing F K) :=
    q.under (InfinityPolynomialRing F K)
  have hp'_prime : p'.IsPrime := by
    change (q.under (InfinityPolynomialRing F K)).IsPrime
    infer_instance
  have hp'_ne_bot : p' ≠ ⊥ := by
    change q.under (InfinityPolynomialRing F K) ≠ ⊥
    exact Ideal.under_ne_bot (A := InfinityPolynomialRing F K) hq_ne_bot
  have hp'_max : p'.IsMaximal := Ideal.IsPrime.isMaximal hp'_prime hp'_ne_bot
  have hp_prime : Prime p := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  have : q.IsMaximal := hq_max
  have : p'.IsMaximal := hp'_max
  have : q.LiesOver p' := by
    change q.LiesOver (q.under (InfinityPolynomialRing F K))
    infer_instance
  have hrelNorm : Ideal.relNorm (InfinityPolynomialRing F K) q =
      p' ^ q.inertiaDeg (InfinityPolynomialRing F K) :=
    Ideal.relNorm_eq_pow_of_isMaximal
      (R := InfinityPolynomialRing F K) (S := InfinityIntegerRing F K) q p'
  have hemult : emultiplicity p p' = if p' = p then 1 else 0 := by
    by_cases h : p' = p
    · rw [ite_eq_left h, h]
      exact (FiniteMultiplicity.of_prime_left hp_prime hp).emultiplicity_self
    · rw [ite_eq_right h]
      refine emultiplicity_eq_zero.mpr ?_
      intro hdvd
      exact h (hp'_max.eq_of_le (inferInstance : p.IsPrime).ne_top
        (Ideal.dvd_iff_le.mp hdvd))
  have hmemiff : q ∈ p.primesOver (InfinityIntegerRing F K) ↔ p' = p := by
    constructor
    · intro hmem
      simpa only [p'] using hmem.2.over.symm
    · intro h
      refine ⟨hq_prime, ⟨?over⟩⟩
      simpa only [p'] using h.symm
  have hsum : (∑ Q : p.primesOver (InfinityIntegerRing F K),
      (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
        (InfinityPolynomialRing F K) *
        multiplicity (Q : Ideal (InfinityIntegerRing F K)) q) =
      ((if p' = p then q.inertiaDeg (InfinityPolynomialRing F K) else 0) : ℕ) := by
    by_cases h : p' = p
    · rw [ite_eq_left h]
      have hmem : q ∈ p.primesOver (InfinityIntegerRing F K) := hmemiff.mpr h
      rw [Fintype.sum_eq_single (⟨q, hmem⟩ :
        p.primesOver (InfinityIntegerRing F K))]
      · dsimp only
        rw [multiplicity_self (FiniteMultiplicity.of_prime_left hq hq_ne_bot), mul_one]
      · intro Q hQ
        have hQq : (Q : Ideal (InfinityIntegerRing F K)) ≠ q := by
          intro heq
          apply hQ
          exact Subtype.ext heq
        rw [multiplicity_eq_zero_of_not_dvd, mul_zero]
        intro hdvd
        have hQmax : (Q : Ideal (InfinityIntegerRing F K)).IsMaximal :=
          Ideal.IsPrime.isMaximal Q.2.1
            (Ideal.ne_bot_of_mem_primesOver hp Q.2)
        exact hQq (hq_max.eq_of_le hQmax.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    · rw [ite_eq_right h]
      apply Fintype.sum_eq_zero
      intro Q
      have hQq : (Q : Ideal (InfinityIntegerRing F K)) ≠ q := by
        intro heq
        exact h (hmemiff.mp (heq ▸ Q.2))
      rw [multiplicity_eq_zero_of_not_dvd, mul_zero]
      intro hdvd
      have hQmax : (Q : Ideal (InfinityIntegerRing F K)).IsMaximal :=
        Ideal.IsPrime.isMaximal Q.2.1
          (Ideal.ne_bot_of_mem_primesOver hp Q.2)
      exact hQq (hq_max.eq_of_le hQmax.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
  rw [hrelNorm, emultiplicity_pow hp_prime, hemult, hsum]
  by_cases h : p' = p <;> simp [h]

/-! ## 一般理想的指数公式 -/

/-- **核心定理（`emultiplicity` 形式，倒数图）**：对任意非零理想 `I ⊆ B`，

`emultiplicity p (N(I)) = ∑_{Q | p} f_Q · v_Q(I)`。 -/
theorem infinityEmultiplicity_relNorm_eq_sum
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥)
    (p : Ideal (InfinityPolynomialRing F K)) [p.IsMaximal] (hp : p ≠ ⊥) :
    emultiplicity p (Ideal.relNorm (InfinityPolynomialRing F K) I) =
      ((∑ Q : p.primesOver (InfinityIntegerRing F K),
          (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
            (InfinityPolynomialRing F K) *
            multiplicity (Q : Ideal (InfinityIntegerRing F K)) I : ℕ) : ℕ∞) := by
  classical
  have hp_prime : Prime p := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  have key : ∀ I : Ideal (InfinityIntegerRing F K), I ≠ ⊥ →
      emultiplicity p (Ideal.relNorm (InfinityPolynomialRing F K) I) =
        ((∑ Q : p.primesOver (InfinityIntegerRing F K),
            (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
              (InfinityPolynomialRing F K) *
              multiplicity (Q : Ideal (InfinityIntegerRing F K)) I : ℕ) : ℕ∞) := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
        intro hbot
        exact absurd rfl hbot
    | h₂ x hx =>
        intro _
        have hx_top : x = ⊤ := Ideal.isUnit_iff.mp hx
        subst hx_top
        rw [Ideal.relNorm_top,
          emultiplicity_of_isUnit_right
            (Ideal.isUnit_iff.not.mpr (inferInstance : p.IsPrime).ne_top) (by simp)]
        simp [Ideal.multiplicity_top_right]
    | h₃ a q ha hq ih =>
        intro hqa
        have ha_ne : a ≠ ⊥ := by
          rintro rfl
          exact hqa (by simp)
        have hq_ne : q ≠ ⊥ := hq.ne_zero
        rw [map_mul, emultiplicity_mul hp_prime]
        have hsum_split :
            (∑ Q : p.primesOver (InfinityIntegerRing F K),
                (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
                  (InfinityPolynomialRing F K) *
                  multiplicity (Q : Ideal (InfinityIntegerRing F K)) (q * a)) =
              (∑ Q : p.primesOver (InfinityIntegerRing F K),
                (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
                  (InfinityPolynomialRing F K) *
                  multiplicity (Q : Ideal (InfinityIntegerRing F K)) q) +
              (∑ Q : p.primesOver (InfinityIntegerRing F K),
                (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
                  (InfinityPolynomialRing F K) *
                  multiplicity (Q : Ideal (InfinityIntegerRing F K)) a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun Q _ => ?_
          have hQprime : Prime (Q : Ideal (InfinityIntegerRing F K)) :=
            Ideal.prime_of_isPrime
              (Ideal.ne_bot_of_mem_primesOver hp Q.2) Q.2.1
          have hfin : FiniteMultiplicity (Q : Ideal (InfinityIntegerRing F K)) (q * a) :=
            FiniteMultiplicity.of_prime_left hQprime (mul_ne_zero hq_ne ha_ne)
          rw [multiplicity_mul hQprime hfin, mul_add]
        rw [hsum_split, Nat.cast_add, ih ha_ne,
          infinityEmultiplicity_relNorm_prime F K p hp q hq]
  exact key I hI

/-- **核心定理（`multiplicity` 形式，倒数图）**：对任意非零理想 `I ⊆ B`
与极大非零理想 `p ⊆ A`，

`multiplicity p (N(I)) = ∑_{Q | p} f_Q · v_Q(I)`。 -/
theorem infinityMultiplicity_relNorm_eq_sum
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥)
    (p : Ideal (InfinityPolynomialRing F K)) [p.IsMaximal] (hp : p ≠ ⊥) :
    multiplicity p (Ideal.relNorm (InfinityPolynomialRing F K) I) =
      ∑ Q : p.primesOver (InfinityIntegerRing F K),
        (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
          (InfinityPolynomialRing F K) *
          multiplicity (Q : Ideal (InfinityIntegerRing F K)) I := by
  classical
  have hp_prime : Prime p := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  have hrel_ne_bot : Ideal.relNorm (InfinityPolynomialRing F K) I ≠ ⊥ := by
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact hI
  have hfin : FiniteMultiplicity p (Ideal.relNorm (InfinityPolynomialRing F K) I) :=
    FiniteMultiplicity.of_prime_left hp_prime hrel_ne_bot
  have h := infinityEmultiplicity_relNorm_eq_sum F K I hI p hp
  rw [hfin.emultiplicity_eq_multiplicity] at h
  exact ENat.natCast_inj.mp h

/-- **无穷远分歧理想推论**：

`v_p(N(𝔇∞)) = ∑_{Q | p} f_Q · infinityDifferentExponent F K Q`。 -/
theorem infinityMultiplicity_relNorm_differentIdeal_eq_sum
    (p : Ideal (InfinityPolynomialRing F K)) [p.IsMaximal] (hp : p ≠ ⊥) :
    multiplicity p (Ideal.relNorm (InfinityPolynomialRing F K)
        (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))) =
      ∑ Q : p.primesOver (InfinityIntegerRing F K),
        (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
          (InfinityPolynomialRing F K) *
          infinityDifferentExponent F K
            ⟨(Q : Ideal (InfinityIntegerRing F K)), Q.2.1,
              Ideal.ne_bot_of_mem_primesOver hp Q.2⟩ := by
  rw [infinityMultiplicity_relNorm_eq_sum F K _ (infinityDifferentIdeal_ne_bot' F K) p hp]
  rfl

/-! ## `Y = infinityChartX` 处的特殊化 -/

/-- `(Y)` 是 `F[Y]` 中的极大理想。 -/
theorem infinityChartX_ideal_isMaximal :
    (Ideal.span {infinityChartX F K}).IsMaximal := by
  haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hmap : Ideal.map (infinityPolynomialsAlgEquiv F K).toRingHom
      (Ideal.span {(Polynomial.X : Polynomial F)}) =
        Ideal.span {infinityChartX F K} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [← hmap]
  exact Ideal.map_isMaximal_of_equiv (infinityPolynomialsAlgEquiv F K)

/-- `(Y)` 是非零理想。 -/
theorem infinityChartX_ideal_ne_bot :
    Ideal.span {infinityChartX F K} ≠
      (⊥ : Ideal (InfinityPolynomialRing F K)) := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact infinityChartX_ne_zero F K

/-- **`p = (Y)` 的局部范数公式**：底理想 `(Y)` 的重数等于所有 `Q | (Y)` 的
`f_Q * v_Q(𝔇∞)` 之和。 -/
theorem infinityMultiplicity_relNorm_differentIdeal_infinityChartX_eq_sum :
    multiplicity (Ideal.span {infinityChartX F K})
        (Ideal.relNorm (InfinityPolynomialRing F K)
          (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))) =
      ∑ Q : (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegerRing F K),
        (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
          (InfinityPolynomialRing F K) *
          infinityDifferentExponent F K
            ⟨(Q : Ideal (InfinityIntegerRing F K)), Q.2.1,
              Ideal.ne_bot_of_mem_primesOver (infinityChartX_ideal_ne_bot F K) Q.2⟩ := by
  letI : (Ideal.span {infinityChartX F K}).IsMaximal :=
    infinityChartX_ideal_isMaximal F K
  exact infinityMultiplicity_relNorm_differentIdeal_eq_sum F K
    (Ideal.span {infinityChartX F K}) (infinityChartX_ideal_ne_bot F K)

/-! ## 与 `infinityDifferentZeroPart` 的次数形式 -/

/-- `(Y)` 上方的 `HeightOneSpectrum` 位置与 `(Y).primesOver B` 的等价。
这只是把同一个非零素理想在两种表示之间转换；`infinityOverZero` 保持为
`Q.asIdeal ∈ (Y).primesOver B`，不额外假设任何几何对应。 -/
def infinityPrimesOverChartXEquivHeightOne :
    (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegerRing F K) ≃
      {Q : InfinityPlace F K // infinityOverZero F K Q} where
  toFun Q :=
    ⟨⟨(Q : Ideal (InfinityIntegerRing F K)), Q.2.1,
        Ideal.ne_bot_of_mem_primesOver (infinityChartX_ideal_ne_bot F K) Q.2⟩, Q.2⟩
  invFun Q := by
    refine ⟨Q.1.asIdeal, Q.1.isPrime, ?_⟩
    exact Q.2.2
  left_inv Q := by
    apply Subtype.ext
    rfl
  right_inv Q := by
    apply Subtype.ext
    exact IsDedekindDomain.HeightOneSpectrum.ext rfl

/-- `(Y)` 上方的惯性次数就是相应无穷远位置的次数（底理想次数为 `1`）。 -/
theorem infinityInertiaDeg_chartX_eq_infinityDegree
    (Q : (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegerRing F K)) :
    (Q : Ideal (InfinityIntegerRing F K)).inertiaDeg (InfinityPolynomialRing F K) =
      infinityDegree F K
        ⟨(Q : Ideal (InfinityIntegerRing F K)), Q.2.1,
          Ideal.ne_bot_of_mem_primesOver (infinityChartX_ideal_ne_bot F K) Q.2⟩ := by
  exact (infinityDegree_eq_inertiaDeg F K
    ⟨(Q : Ideal (InfinityIntegerRing F K)), Q.2.1,
      Ideal.ne_bot_of_mem_primesOver (infinityChartX_ideal_ne_bot F K) Q.2⟩ Q.2).symm

/-- **`(Y)` 处底重数的整数除子次数形式**：它等于
`infinityDivisorDegree infinityDifferentZeroPart`。 -/
theorem int_infinityMultiplicity_relNorm_differentIdeal_chartX_eq_degree_zeroPart :
    (multiplicity (Ideal.span {infinityChartX F K})
        (Ideal.relNorm (InfinityPolynomialRing F K)
          (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) := by
  classical
  let p : Ideal (InfinityPolynomialRing F K) := Ideal.span {infinityChartX F K}
  let e := infinityPrimesOverChartXEquivHeightOne F K
  letI : Fintype {Q : InfinityPlace F K // infinityOverZero F K Q} :=
    Fintype.ofEquiv _ e
  rw [infinityMultiplicity_relNorm_differentIdeal_infinityChartX_eq_sum F K]
  push_cast
  -- 把 `primesOver` 上的有限和改写为满足 `infinityOverZero` 的位置之和。
  have hsum : (∑ Q : p.primesOver (InfinityIntegerRing F K),
        ((Q : Ideal (InfinityIntegerRing F K)).inertiaDeg
          (InfinityPolynomialRing F K) : ℤ) *
          (infinityDifferentExponent F K
            ⟨(Q : Ideal (InfinityIntegerRing F K)), Q.2.1,
              Ideal.ne_bot_of_mem_primesOver (infinityChartX_ideal_ne_bot F K) Q.2⟩ : ℤ)) =
      ∑ Q : {Q : InfinityPlace F K // infinityOverZero F K Q},
        (infinityDegree F K Q.1 : ℤ) *
          (infinityDifferentExponent F K Q.1 : ℤ) := by
    refine Fintype.sum_equiv e _ _ (fun Q => ?_)
    rw [infinityInertiaDeg_chartX_eq_infinityDegree F K Q]
    rfl
  rw [hsum]
  -- `infinityDivisorDegree` 是全位置类型上的有限支撑和；过滤后只在 `Q | (Y)` 非零。
  unfold infinityDivisorDegree
  have hfilter : (infinityDifferentZeroPart F K).sum
      (fun Q c => c * (infinityDegree F K Q : ℤ)) =
      ∑ Q ∈ (infinityDifferentExponentFinsupp F K).support.filter
          (infinityOverZero F K),
        (infinityDifferentExponent F K Q : ℤ) * (infinityDegree F K Q : ℤ) := by
    rw [infinityDifferentZeroPart, Finsupp.sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q ∈ (infinityDifferentExponentFinsupp F K).support ∧
        infinityOverZero F K Q := Finset.mem_filter.mp hQ
    rw [Finsupp.filter_apply_pos _ _ hQ'.2, infinityDifferentExponentFinsupp_apply]
  rw [hfilter]
  -- 两个有限和都可看成 `{Q // infinityOverZero Q}` 上的和；支撑外的项为零。
  let f : {Q : InfinityPlace F K // infinityOverZero F K Q} → ℤ :=
    fun Q => (infinityDegree F K Q.1 : ℤ) *
      (infinityDifferentExponent F K Q.1 : ℤ)
  have hright : ∑ Q ∈ (infinityDifferentExponentFinsupp F K).support.filter
        (infinityOverZero F K),
        (infinityDifferentExponent F K Q : ℤ) * (infinityDegree F K Q : ℤ) =
      ∑ Q : {Q : InfinityPlace F K // infinityOverZero F K Q}, f Q := by
    rw [← Finset.sum_subtype_eq_sum_filter
      (s := (infinityDifferentExponentFinsupp F K).support)
      (p := infinityOverZero F K)
      (f := fun Q => (infinityDifferentExponent F K Q : ℤ) *
        (infinityDegree F K Q : ℤ))]
    trans ∑ Q ∈ (infinityDifferentExponentFinsupp F K).support.subtype
        (infinityOverZero F K), f Q
    · apply Finset.sum_congr rfl
      intro Q _
      simp only [f]
      ring
    · rw [Finset.sum_subset (Finset.subset_univ _)]
      intro Q _ hQnot
      have hQsupport : (Q : InfinityPlace F K) ∉
          (infinityDifferentExponentFinsupp F K).support := by
        intro hmem
        exact hQnot (Finset.mem_subtype.mpr hmem)
      have hzeroExp : infinityDifferentExponent F K Q = 0 := by
        have hzero := Finsupp.notMem_support_iff.mp hQsupport
        rw [infinityDifferentExponentFinsupp_apply] at hzero
        exact Nat.cast_inj.mp hzero
      simp [f, hzeroExp]
  exact hright.symm

/-! ## 公理审计 -/

#print axioms infinityEmultiplicity_relNorm_eq_sum
#print axioms infinityMultiplicity_relNorm_eq_sum
#print axioms infinityMultiplicity_relNorm_differentIdeal_eq_sum
#print axioms infinityMultiplicity_relNorm_differentIdeal_infinityChartX_eq_sum
#print axioms int_infinityMultiplicity_relNorm_differentIdeal_chartX_eq_degree_zeroPart

end

end FormalDerivative
