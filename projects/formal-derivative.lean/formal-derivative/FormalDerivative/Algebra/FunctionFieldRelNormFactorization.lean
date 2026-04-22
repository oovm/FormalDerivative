import FormalDerivative.Algebra.FunctionFieldDifferentDivisor
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# 相对理想范数按素理想分解的指数公式（T37）

设 `A = F[X]`、`B = ringOfIntegers F K`（`K/F(X)` 有限可分）。本文件把相对理想范数
`Ideal.relNorm F[X] : Ideal (ringOfIntegers F K) →*₀ Ideal F[X]` 在给定极大素理想
`p ⊆ F[X]` 处的重数，写成 `p` 之上各素理想 `P` 的分歧数据之和：

* `multiplicity_relNorm_eq_sum`：一般非零理想 `I`，
  `v_p(N(I)) = ∑_{P | p} f_P · v_P(I)`；
* `multiplicity_relNorm_differentIdeal_eq_sum`：取 `I = 𝔇`（分歧理想）的推论，
  `v_p(N(𝔇)) = ∑_{P | p} f_P · e_P`。

证明路线：

1. 用 `UniqueFactorizationMonoid.induction_on_prime` 对 `I` 作素因子归纳（`I = ⊥`
   由 `hI` 排除，`I = ⊤` 时两端皆为 `0`，`I = q · I'` 时利用 `relNorm` 与重数的乘性）；
2. 素理想情形 `I = q`：`relNorm q = p' ^ f_q`（`relNorm_eq_pow_of_isMaximal`，其中
   `p' = q.under F[X]`），于是 `emultiplicity p (relNorm q)` 只在 `p' = p` 时等于 `f_q`；
   右端对 `P ∈ p.primesOver B` 求和，因为 `P` 都是极大理想，只有 `P = q` 一项非零；
3. 由 `emultiplicity = multiplicity`（`relNorm I ≠ ⊥` 与素性给出 `FiniteMultiplicity`）
   回到 `multiplicity` 版本。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-! ## 实例基础设施 -/

/-- 整数环 `O_K` 是 `F[X]` 的整扩张（`IsIntegralClosure` 的实例化）。 -/
instance functionFieldIntegersIsIntegral :
    Algebra.IsIntegral F[X] (ringOfIntegers F K) :=
  IsIntegralClosure.isIntegral_algebra (R := F[X]) (B := K)

/-- `p.primesOver O_K` 的有限性（`p` 无需非零，由 `Module.Finite` 给出的准有限性得到）。 -/
noncomputable instance functionFieldPrimesOverFintype (p : Ideal F[X]) :
    Fintype (p.primesOver (ringOfIntegers F K)) :=
  (Algebra.QuasiFinite.finite_primesOver (R := F[X]) (S := ringOfIntegers F K) p).fintype

/-! ## 素理想情形的局部计算 -/

/-- **素理想情形**：设 `q` 是 `O_K` 中的素理想，则

`v_p(N(q)) = ∑_{P | p} f_P · v_P(q)`。

因 `q`（及每个 `P | p`）都是极大理想，右端只有 `P = q`（当 `q | p`）一项非零。 -/
private theorem emultiplicity_relNorm_prime
    (p : Ideal F[X]) [p.IsMaximal] (hp : p ≠ ⊥)
    (q : Ideal (ringOfIntegers F K)) (hq : Prime q) :
    emultiplicity p (Ideal.relNorm F[X] q) =
      ((∑ P : p.primesOver (ringOfIntegers F K),
          (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
            multiplicity (P : Ideal (ringOfIntegers F K)) q : ℕ) : ℕ∞) := by
  classical
  -- `q` 非零、素、极大
  have hq_ne_bot : q ≠ ⊥ := hq.ne_zero
  have hq_prime : q.IsPrime := Ideal.isPrime_of_prime hq
  have hq_max : q.IsMaximal := Ideal.IsPrime.isMaximal hq_prime hq_ne_bot
  -- `p' = q ∩ F[X]`
  let p' : Ideal F[X] := q.under F[X]
  have hp'_prime : p'.IsPrime := by
    change (q.under F[X]).IsPrime
    infer_instance
  have hp'_ne_bot : p' ≠ ⊥ := by
    change q.under F[X] ≠ ⊥
    exact Ideal.under_ne_bot (A := F[X]) hq_ne_bot
  have hp'_max : p'.IsMaximal := Ideal.IsPrime.isMaximal hp'_prime hp'_ne_bot
  -- `p` 是素理想
  have hp_prime : Prime p := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  -- `relNorm q = p' ^ f_q`
  have : q.IsMaximal := hq_max
  have : p'.IsMaximal := hp'_max
  have : q.LiesOver p' := by
    change q.LiesOver (q.under F[X])
    infer_instance
  have hrelNorm : Ideal.relNorm F[X] q = p' ^ q.inertiaDeg F[X] :=
    Ideal.relNorm_eq_pow_of_isMaximal (R := F[X]) (S := ringOfIntegers F K) q p'
  -- `emultiplicity p p'` 当且仅当 `p' = p` 时为 `1`
  have hemult : emultiplicity p p' = if p' = p then 1 else 0 := by
    by_cases h : p' = p
    · rw [ite_eq_left h, h]
      exact (FiniteMultiplicity.of_prime_left hp_prime hp).emultiplicity_self
    · rw [ite_eq_right h]
      refine emultiplicity_eq_zero.mpr ?_
      intro hdvd
      exact h (hp'_max.eq_of_le (inferInstance : p.IsPrime).ne_top (Ideal.dvd_iff_le.mp hdvd))
  -- 右端求和：只有 `P = q` 一项非零
  have hmemiff : q ∈ p.primesOver (ringOfIntegers F K) ↔ p' = p := by
    constructor
    · intro hmem
      simpa only [p'] using hmem.2.over.symm
    · intro h
      refine ⟨hq_prime, ⟨?over⟩⟩
      simpa only [p'] using h.symm
  have hsum : (∑ P : p.primesOver (ringOfIntegers F K),
      (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
        multiplicity (P : Ideal (ringOfIntegers F K)) q) =
      ((if p' = p then q.inertiaDeg F[X] else 0) : ℕ) := by
    by_cases h : p' = p
    · rw [ite_eq_left h]
      have hmem : q ∈ p.primesOver (ringOfIntegers F K) := hmemiff.mpr h
      rw [Fintype.sum_eq_single (⟨q, hmem⟩ : p.primesOver (ringOfIntegers F K))]
      · dsimp only
        rw [multiplicity_self (FiniteMultiplicity.of_prime_left hq hq_ne_bot), mul_one]
      · intro P hP
        have hPq : (P : Ideal (ringOfIntegers F K)) ≠ q := by
          intro heq
          apply hP
          exact Subtype.ext heq
        rw [multiplicity_eq_zero_of_not_dvd, mul_zero]
        intro hdvd
        have hPmax : (P : Ideal (ringOfIntegers F K)).IsMaximal :=
          Ideal.IsPrime.isMaximal P.2.1 (Ideal.ne_bot_of_mem_primesOver hp P.2)
        exact hPq (hq_max.eq_of_le hPmax.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    · rw [ite_eq_right h]
      apply Fintype.sum_eq_zero
      intro P
      have hPq : (P : Ideal (ringOfIntegers F K)) ≠ q := by
        intro heq
        exact h (hmemiff.mp (heq ▸ P.2))
      rw [multiplicity_eq_zero_of_not_dvd, mul_zero]
      intro hdvd
      have hPmax : (P : Ideal (ringOfIntegers F K)).IsMaximal :=
        Ideal.IsPrime.isMaximal P.2.1 (Ideal.ne_bot_of_mem_primesOver hp P.2)
      exact hPq (hq_max.eq_of_le hPmax.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
  -- 组合
  rw [hrelNorm, emultiplicity_pow hp_prime, hemult, hsum]
  by_cases h : p' = p <;> simp [h]

/-! ## 一般理想的指数公式 -/

/-- **核心定理（`emultiplicity` 形式）**：对任意非零理想 `I ⊆ O_K`，

`emultiplicity p (N(I)) = ∑_{P | p} f_P · v_P(I)`。 -/
theorem emultiplicity_relNorm_eq_sum (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥)
    (p : Ideal F[X]) [p.IsMaximal] (hp : p ≠ ⊥) :
    emultiplicity p (Ideal.relNorm F[X] I) =
      ((∑ P : p.primesOver (ringOfIntegers F K),
          (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
            multiplicity (P : Ideal (ringOfIntegers F K)) I : ℕ) : ℕ∞) := by
  classical
  have hp_prime : Prime p := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  have key : ∀ I : Ideal (ringOfIntegers F K), I ≠ ⊥ →
      emultiplicity p (Ideal.relNorm F[X] I) =
        ((∑ P : p.primesOver (ringOfIntegers F K),
            (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
              multiplicity (P : Ideal (ringOfIntegers F K)) I : ℕ) : ℕ∞) := by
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
          emultiplicity_of_isUnit_right (Ideal.isUnit_iff.not.mpr (inferInstance : p.IsPrime).ne_top)
            (by simp)]
        simp [Ideal.multiplicity_top_right]
    | h₃ a q ha hq ih =>
        intro hqa
        have ha_ne : a ≠ ⊥ := by
          rintro rfl
          exact hqa (by simp)
        have hq_ne : q ≠ ⊥ := hq.ne_zero
        -- 乘性
        rw [map_mul, emultiplicity_mul hp_prime]
        -- 右端求和也按乘法拆分
        have hsum_split :
            (∑ P : p.primesOver (ringOfIntegers F K),
                (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
                  multiplicity (P : Ideal (ringOfIntegers F K)) (q * a)) =
              (∑ P : p.primesOver (ringOfIntegers F K),
                (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
                  multiplicity (P : Ideal (ringOfIntegers F K)) q) +
              (∑ P : p.primesOver (ringOfIntegers F K),
                (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
                  multiplicity (P : Ideal (ringOfIntegers F K)) a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun P _ => ?_
          have hPprime : Prime (P : Ideal (ringOfIntegers F K)) :=
            Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver hp P.2) P.2.1
          have hfin : FiniteMultiplicity (P : Ideal (ringOfIntegers F K)) (q * a) :=
            FiniteMultiplicity.of_prime_left hPprime (mul_ne_zero hq_ne ha_ne)
          rw [multiplicity_mul hPprime hfin, mul_add]
        rw [hsum_split, Nat.cast_add, ih ha_ne,
          emultiplicity_relNorm_prime F K p hp q hq]
  exact key I hI

/-! ## `multiplicity` 形式与分歧理想推论 -/

/-- **核心定理**：对任意非零理想 `I ⊆ O_K` 与极大素理想 `p ⊆ F[X]`（`p ≠ ⊥`），

`multiplicity p (N(I)) = ∑_{P | p} f_P · v_P(I)`。 -/
theorem multiplicity_relNorm_eq_sum (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥)
    (p : Ideal F[X]) [p.IsMaximal] (hp : p ≠ ⊥) :
    multiplicity p (Ideal.relNorm F[X] I) =
      ∑ P : p.primesOver (ringOfIntegers F K),
        (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
          multiplicity (P : Ideal (ringOfIntegers F K)) I := by
  classical
  have hp_prime : Prime p := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  have hrel_ne_bot : Ideal.relNorm F[X] I ≠ ⊥ := by
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact hI
  have hfin : FiniteMultiplicity p (Ideal.relNorm F[X] I) :=
    FiniteMultiplicity.of_prime_left hp_prime hrel_ne_bot
  have h := emultiplicity_relNorm_eq_sum F K I hI p hp
  rw [hfin.emultiplicity_eq_multiplicity] at h
  exact ENat.natCast_inj.mp h

/-- **分歧理想推论**：`v_p(N(𝔇)) = ∑_{P | p} f_P · e_P`，
其中 `e_P = differentExponent F K P = v_P(𝔇)`。 -/
theorem multiplicity_relNorm_differentIdeal_eq_sum
    (p : Ideal F[X]) [p.IsMaximal] (hp : p ≠ ⊥) :
    multiplicity p (Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K))) =
      ∑ P : p.primesOver (ringOfIntegers F K),
        (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
          differentExponent F K
            ⟨(P : Ideal (ringOfIntegers F K)), P.2.1,
              Ideal.ne_bot_of_mem_primesOver hp P.2⟩ := by
  rw [multiplicity_relNorm_eq_sum F K _ (differentIdeal_ne_bot' F K) p hp]
  rfl

end

end FormalDerivative
