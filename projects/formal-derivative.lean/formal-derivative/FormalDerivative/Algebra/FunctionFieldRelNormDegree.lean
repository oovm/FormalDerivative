import FormalDerivative.Algebra.FunctionFieldRelNormFactorization
import FormalDerivative.Algebra.FunctionFieldDifferentDegree
import FormalDerivative.Algebra.FunctionFieldNorm

/-!
# 相对范数的次数与分歧除子的次数（T40）

设 `A = F[X]`、`B = ringOfIntegers F K`（`K/F(X)` 有限可分），`𝔇 = differentIdeal F[X] B`。
本文件证明一般情形下

`natDegree (relNorm 𝔇 的生成元) = deg 𝔇`，

即「分歧理想范数的 `A`-次数 = different 除子的次数」。

证明路线不走 T39 的因子展开与双层求和，而是直接对 `B` 的非零理想作素因子归纳
（`UniqueFactorizationMonoid.induction_on_prime`），把 `relNorm` 的乘性与 `natDegree`
的加性对齐：

* 素理想 `q`：`relNorm q = p ^ e`（`p = q ∩ F[X]`，`e = f_q`），故生成元次数为
  `e · natDegree g`（`g` 为 `p` 的生成元），而剩余域塔公式给出
  `placeDegree q = e · natDegree g`；
* 一般 `I = q * a`：`relNorm` 乘性 + `natDegree_mul` 合并两个生成元，
  重数函数 `idealMultiplicityFinsupp` 对乘法可加，归纳假设收尾。

辅助定理 `placeDegree_eq_inertiaDeg_mul_natDegree` 是剩余域塔公式
`placeDegree P = f_P · deg p`（本文件以 `p` 的主生成元次数表述）。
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

/-! ## 生成元的次数是良定义的 -/

/-- 主理想相等时生成元的次数相等。 -/
private theorem natDegree_eq_of_span_singleton_eq {h k : F[X]}
    (hs : Ideal.span {h} = Ideal.span {k}) :
    h.natDegree = k.natDegree :=
  Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated
      (Ideal.span_singleton_eq_span_singleton.mp hs))

/-! ## 剩余域塔公式 -/

/-- **剩余域塔公式**：有限位置 `P` 的剩余次数等于
`P` 在 `F[X]` 下方素理想 `p` 的惯性次数乘以 `p` 的主生成元的次数。

`p = P ∩ F[X]` 是 `F[X]` 的极大理想，其主生成元记为 `g`；则
`placeDegree P = inertiaDeg · natDegree g`。

（题面中的 `p.natDegree` 指该主生成元的次数；Mathlib 未在 `Ideal (F[X])` 上定义
`natDegree`，故在此以 `Submodule.IsPrincipal.generator` 显式表述。） -/
theorem placeDegree_eq_inertiaDeg_mul_natDegree (P : FinitePlace F K) :
    placeDegree F K P =
      P.asIdeal.inertiaDeg F[X] *
        (Submodule.IsPrincipal.generator
          (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))).natDegree := by
  rw [placeDegree_eq_basePrimeDegree_mul_inertiaDeg F K P, Nat.mul_comm]
  congr 1

/-! ## 理想重数的有限支撑函数 -/

/-- 理想 `I` 在各有限位置处的重数构成的整系数有限支撑函数。 -/
noncomputable def idealMultiplicityFinsupp (I : Ideal (ringOfIntegers F K)) :
    FinitePlace F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => (multiplicity P.asIdeal I : ℤ)) (by
    by_cases hI : I = ⊥
    · refine Set.Finite.subset (Set.finite_empty) ?_
      intro Q hQ
      rw [hI] at hQ
      exact hQ (by simp)
    · have hfin : {Q : FinitePlace F K | multiplicity Q.asIdeal I ≠ 0}.Finite := by
        refine Set.Finite.subset (Ideal.finite_factors hI) ?_
        intro Q hQ
        exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
      refine Set.Finite.subset hfin ?_
      intro Q hQ
      exact fun h => hQ (by simp [h]))

@[simp]
theorem idealMultiplicityFinsupp_apply (I : Ideal (ringOfIntegers F K))
    (P : FinitePlace F K) :
    idealMultiplicityFinsupp F K I P = (multiplicity P.asIdeal I : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 重数函数对理想乘法可加。 -/
theorem idealMultiplicityFinsupp_mul (I J : Ideal (ringOfIntegers F K))
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealMultiplicityFinsupp F K (I * J) =
      idealMultiplicityFinsupp F K I + idealMultiplicityFinsupp F K J := by
  classical
  ext P
  rw [idealMultiplicityFinsupp_apply, Finsupp.add_apply,
    idealMultiplicityFinsupp_apply, idealMultiplicityFinsupp_apply]
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have hfin : FiniteMultiplicity P.asIdeal (I * J) :=
    FiniteMultiplicity.of_prime_left P.prime hIJ
  rw [multiplicity_mul P.prime hfin]
  push_cast
  ring

@[simp]
theorem idealMultiplicityFinsupp_top :
    idealMultiplicityFinsupp F K (⊤ : Ideal (ringOfIntegers F K)) = 0 := by
  classical
  ext P
  rw [idealMultiplicityFinsupp_apply, Finsupp.coe_zero, Pi.zero_apply]
  simp

/-! ## 素理想情形 -/

/-- **素理想情形**：若 `q ⊆ B` 是素理想、`h` 生成 `relNorm q`，则
`natDegree h = ∑_P v_P(q) · placeDegree P`。

右端只有 `P = q` 一项非零（`q` 是极大理想），其值为 `placeDegree q`。 -/
private theorem natDegree_relNorm_prime
    (q : Ideal (ringOfIntegers F K)) (hq : Prime q) (h : F[X])
    (hgen : Ideal.relNorm F[X] q = Ideal.span {h}) :
    (h.natDegree : ℤ) =
      (idealMultiplicityFinsupp F K q).sum
        (fun P c => c * (placeDegree F K P : ℤ)) := by
  classical
  have hq_ne : q ≠ ⊥ := hq.ne_zero
  have hq_prime : q.IsPrime := Ideal.isPrime_of_prime hq
  have hq_max : q.IsMaximal := Ideal.IsPrime.isMaximal hq_prime hq_ne
  let p : Ideal F[X] := q.under F[X]
  have hp_prime : p.IsPrime := by
    change (q.under F[X]).IsPrime
    infer_instance
  have hp_ne : p ≠ ⊥ := by
    change q.under F[X] ≠ ⊥
    exact Ideal.under_ne_bot (A := F[X]) hq_ne
  haveI : p.IsMaximal := Ideal.IsPrime.isMaximal hp_prime hp_ne
  let g : F[X] := Submodule.IsPrincipal.generator p
  have hg_span : Ideal.span {g} = p := Ideal.span_singleton_generator p
  have hrel : Ideal.relNorm F[X] q = p ^ q.inertiaDeg F[X] := by
    haveI : q.LiesOver p := by
      change q.LiesOver (q.under F[X])
      infer_instance
    exact Ideal.relNorm_eq_pow_of_isMaximal (R := F[X])
      (S := ringOfIntegers F K) q p
  have hrel' : Ideal.relNorm F[X] q =
      Ideal.span {g ^ q.inertiaDeg F[X]} := by
    rw [hrel, ← hg_span, Ideal.span_singleton_pow]
  have hspan : Ideal.span {h} = Ideal.span {g ^ q.inertiaDeg F[X]} := by
    rw [← hgen, hrel']
  have hdeg : (h.natDegree : ℤ) =
      (q.inertiaDeg F[X] : ℤ) * (g.natDegree : ℤ) := by
    rw [natDegree_eq_of_span_singleton_eq (F := F) hspan, Polynomial.natDegree_pow]
    push_cast
    ring
  -- 重数函数的支撑只有 `q`
  have hsupp : ∀ P : FinitePlace F K, idealMultiplicityFinsupp F K q P ≠ 0 →
      P = ⟨q, hq_prime, hq_ne⟩ := by
    intro P hP
    rw [idealMultiplicityFinsupp_apply] at hP
    have hpos : 0 < multiplicity P.asIdeal q := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hP (by simp [h0])
    have hdvd : P.asIdeal ∣ q := dvd_of_multiplicity_pos hpos
    have heq : P.asIdeal = q :=
      (hq_max.eq_of_le P.isMaximal.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    exact IsDedekindDomain.HeightOneSpectrum.ext heq
  have hfinQ : FiniteMultiplicity q q := FiniteMultiplicity.of_prime_left hq hq_ne
  have hsum : (idealMultiplicityFinsupp F K q).sum
        (fun P c => c * (placeDegree F K P : ℤ)) =
      (placeDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
    change ∑ P ∈ (idealMultiplicityFinsupp F K q).support,
      idealMultiplicityFinsupp F K q P * (placeDegree F K P : ℤ) = _
    calc
      ∑ P ∈ (idealMultiplicityFinsupp F K q).support,
          idealMultiplicityFinsupp F K q P * (placeDegree F K P : ℤ) =
        idealMultiplicityFinsupp F K q ⟨q, hq_prime, hq_ne⟩ *
          (placeDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
            refine Finset.sum_eq_single (M := ℤ)
              (s := (idealMultiplicityFinsupp F K q).support)
              (f := fun P => idealMultiplicityFinsupp F K q P * (placeDegree F K P : ℤ))
              (⟨q, hq_prime, hq_ne⟩ : FinitePlace F K) ?_ ?_
            · intro P hPmem hPne
              exact absurd (hsupp P (Finsupp.mem_support_iff.mp hPmem)) hPne
            · intro hQ
              exact absurd (Finsupp.mem_support_iff.mpr (by
                rw [idealMultiplicityFinsupp_apply]
                simp [multiplicity_self hfinQ])) hQ
      _ = (placeDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
        rw [idealMultiplicityFinsupp_apply]
        simp [multiplicity_self hfinQ]
  have hplace : (placeDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) =
      (q.inertiaDeg F[X] : ℤ) * (g.natDegree : ℤ) := by
    rw [placeDegree_eq_inertiaDeg_mul_natDegree F K]
    rfl
  rw [hdeg, ← hplace, ← hsum]

/-! ## 一般情形：按素因子归纳 -/

/-- **一般情形**：对任意非零理想 `I ⊆ B` 与 `relNorm I` 的任一生成元 `h`，
`natDegree h = ∑_P v_P(I) · placeDegree P`。 -/
theorem natDegree_relNorm_eq_sum_multiplicity
    (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) (h : F[X])
    (hgen : Ideal.relNorm F[X] I = Ideal.span {h}) :
    (h.natDegree : ℤ) =
      (idealMultiplicityFinsupp F K I).sum
        (fun P c => c * (placeDegree F K P : ℤ)) := by
  classical
  revert hI h
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
      intro hI _
      exact absurd rfl hI
  | h₂ x hx =>
      intro _ h hgen
      have hx_top : x = ⊤ := Ideal.isUnit_iff.mp hx
      subst hx_top
      have hspan : Ideal.span {h} = Ideal.span {(1 : F[X])} := by
        rw [← hgen, Ideal.relNorm_top]
        simp
      have hnat : h.natDegree = 0 := by
        simpa using natDegree_eq_of_span_singleton_eq (F := F) hspan
      rw [hnat]
      simp
  | h₃ a q ha hq ih =>
      intro _ h hgen
      have hq_ne : q ≠ ⊥ := hq.ne_zero
      obtain ⟨hq', hqgen⟩ :=
        (IsPrincipalIdealRing.principal (Ideal.relNorm F[X] q)).principal
      obtain ⟨ha', hagen⟩ :=
        (IsPrincipalIdealRing.principal (Ideal.relNorm F[X] a)).principal
      have hrel_q_ne : Ideal.relNorm F[X] q ≠ ⊥ := by
        rw [Ne, Ideal.relNorm_eq_bot_iff]
        exact hq_ne
      have hrel_a_ne : Ideal.relNorm F[X] a ≠ ⊥ := by
        rw [Ne, Ideal.relNorm_eq_bot_iff]
        exact ha
      have hq'0 : hq' ≠ 0 := by
        intro h0
        apply hrel_q_ne
        rw [hqgen, h0, Ideal.span_singleton_eq_bot]
      have ha'0 : ha' ≠ 0 := by
        intro h0
        apply hrel_a_ne
        rw [hagen, h0, Ideal.span_singleton_eq_bot]
      have hspan : Ideal.span {h} = Ideal.span {hq' * ha'} := by
        rw [← hgen, map_mul, hqgen, hagen, Ideal.span_singleton_mul_span_singleton]
      have hnat : h.natDegree = hq'.natDegree + ha'.natDegree := by
        rw [natDegree_eq_of_span_singleton_eq (F := F) hspan,
          Polynomial.natDegree_mul hq'0 ha'0]
      have hprime : (hq'.natDegree : ℤ) =
          (idealMultiplicityFinsupp F K q).sum
            (fun P c => c * (placeDegree F K P : ℤ)) :=
        natDegree_relNorm_prime F K q hq hq' hqgen
      have hih : (ha'.natDegree : ℤ) =
          (idealMultiplicityFinsupp F K a).sum
            (fun P c => c * (placeDegree F K P : ℤ)) :=
        ih ha ha' hagen
      have hsplit : (idealMultiplicityFinsupp F K (q * a)).sum
            (fun P c => c * (placeDegree F K P : ℤ)) =
          (idealMultiplicityFinsupp F K q).sum
            (fun P c => c * (placeDegree F K P : ℤ)) +
          (idealMultiplicityFinsupp F K a).sum
            (fun P c => c * (placeDegree F K P : ℤ)) := by
        rw [idealMultiplicityFinsupp_mul F K q a hq_ne ha, Finsupp.sum_add_index']
        · intro P
          simp
        · intro P x y
          ring
      rw [hnat]
      push_cast
      rw [hprime, hih, hsplit]

/-! ## 主定理：分歧理想范数的次数 -/

/-- **T40 主定理**：分歧理想 `𝔇` 的相对范数由某个 `h ∈ F[X]` 生成，且其多项式次数
等于 different 除子的次数：

`natDegree h = deg 𝔇 = ∑_P v_P(𝔇) · placeDegree P`。 -/
theorem exists_natDegree_relNorm_differentIdeal :
    ∃ h : F[X], h ≠ 0 ∧
      Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K)) = Ideal.span {h} ∧
      (h.natDegree : ℤ) = fullDivisorDegree F K (differentDivisor F K) := by
  classical
  obtain ⟨h, hgen⟩ := (IsPrincipalIdealRing.principal
    (Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K)))).principal
  refine ⟨h, ?_, hgen, ?_⟩
  · intro h0
    have hbot : Ideal.span {h} = ⊥ := by
      rw [h0, Ideal.span_singleton_eq_bot]
    have hrel_bot : Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K)) = ⊥ := by
      rw [hgen]
      exact hbot
    exact (differentIdeal_ne_bot (A := F[X]) (B := ringOfIntegers F K))
      (Ideal.relNorm_eq_bot_iff.mp hrel_bot)
  · have hfin_eq :
        idealMultiplicityFinsupp F K (differentIdeal F[X] (ringOfIntegers F K)) =
          differentExponentFinsupp F K := by
      ext P
      simp [idealMultiplicityFinsupp_apply, differentExponentFinsupp_apply, differentExponent]
    rw [natDegree_relNorm_eq_sum_multiplicity F K _ (differentIdeal_ne_bot' F K) h hgen,
      fullDivisorDegree_differentDivisor_eq, ← hfin_eq]

end

end FormalDerivative
