import FormalDerivative.Algebra.FunctionFieldRelNormDegree
import FormalDerivative.Algebra.FunctionFieldInfinityDifferentDiscriminantBridge
import FormalDerivative.Algebra.FunctionFieldInfinityNorm

/-!
# 倒数图：相对范数的次数与无穷远分歧除子的次数

设 `A = ↥(infinityPolynomials F K)`（`A ≅ F[Y]`，`Y = X⁻¹`），
`B = InfinityIntegers F K`，`k = ↥(infinityChartField F K)`。
本文件把 T40（`FunctionFieldRelNormDegree.lean`）的素理想因子归纳镜像到倒数图。

这里基环上的次数不是字面的 `Polynomial.natDegree`，而是
`degY F K h = (infinityPolynomialsAlgEquiv F K).symm h |>.natDegree`。
主定理为：若 `relNorm A 𝔇∞ = span {h}`，则 `h ≠ 0` 且

`(degY F K h : ℤ) = infinityDivisorDegree F K infinityDifferentExponentFinsupp`，

等价地，等于把无穷远分歧除子沿 `Sum.inr` 嵌入后的 `fullDivisorDegree`。

证明不使用单原素假设：素理想 `q` 的相对范数是下方素理想 `p = q.under A`
的 `q.inertiaDeg A` 次幂，再用 `infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg`
和 `degY_pow`；一般非零理想由 `UniqueFactorizationMonoid.induction_on_prime`
及 `relNorm`、`degY`、重数函数的乘性完成。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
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

abbrev InfinityPolynomialRing := ↥(infinityPolynomials F K)
abbrev InfinityIntegerRing := InfinityIntegers F K

/-! ## 倒数图分式域实例 -/

/-- `B` 在 `A` 上整；这是 `Algebra.intNorm` 的实例前提之一。 -/
noncomputable local instance infinityRelNormIntegersAlgebraIsIntegral :
    Algebra.IsIntegral (InfinityPolynomialRing F K) (InfinityIntegerRing F K) :=
  IsIntegralClosure.isIntegral_algebra (R := InfinityPolynomialRing F K) (B := K)

-- `FunctionFieldInfinityNorm` 已提供 `FractionRing A → FractionRing B` 的
-- 代数结构与可分性实例 `infinityIntegers_fractionRing_separable`，
-- 素理想范数公式直接复用，避免另造一套可能不 defeq 的分式域实例。

/-! ## `degY` 的相伴不变性 -/

/-- 主理想相等时，两个生成元的 `degY` 相等。 -/
theorem degY_eq_of_span_singleton_eq {h k : InfinityPolynomialRing F K}
    (hs : Ideal.span {h} = Ideal.span {k}) : degY F K h = degY F K k :=
  degY_associated F K (Ideal.span_singleton_eq_span_singleton.mp hs)

/-! ## 无穷远理想重数的有限支撑函数 -/

/-- 理想 `I` 在各无穷远位置的重数构成的整系数有限支撑函数。 -/
noncomputable def infinityIdealMultiplicityFinsupp (I : Ideal (InfinityIntegerRing F K)) :
    InfinityPlace F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun Q => (multiplicity Q.asIdeal I : ℤ)) (by
    by_cases hI : I = ⊥
    · refine Set.Finite.subset (Set.finite_empty) ?_
      intro Q hQ
      rw [hI] at hQ
      exact hQ (by simp)
    · have hfin : {Q : InfinityPlace F K | multiplicity Q.asIdeal I ≠ 0}.Finite := by
        refine Set.Finite.subset (Ideal.finite_factors hI) ?_
        intro Q hQ
        exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
      refine Set.Finite.subset hfin ?_
      intro Q hQ
      exact fun h => hQ (by simp [h]))

@[simp]
theorem infinityIdealMultiplicityFinsupp_apply (I : Ideal (InfinityIntegerRing F K))
    (Q : InfinityPlace F K) :
    infinityIdealMultiplicityFinsupp F K I Q = (multiplicity Q.asIdeal I : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe Q

/-- 重数函数对非零理想乘法可加。 -/
theorem infinityIdealMultiplicityFinsupp_mul (I J : Ideal (InfinityIntegerRing F K))
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    infinityIdealMultiplicityFinsupp F K (I * J) =
      infinityIdealMultiplicityFinsupp F K I + infinityIdealMultiplicityFinsupp F K J := by
  classical
  ext Q
  rw [infinityIdealMultiplicityFinsupp_apply, Finsupp.add_apply,
    infinityIdealMultiplicityFinsupp_apply, infinityIdealMultiplicityFinsupp_apply]
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have hfin : FiniteMultiplicity Q.asIdeal (I * J) :=
    FiniteMultiplicity.of_prime_left Q.prime hIJ
  rw [multiplicity_mul Q.prime hfin]
  push_cast
  ring

@[simp]
theorem infinityIdealMultiplicityFinsupp_top :
    infinityIdealMultiplicityFinsupp F K (⊤ : Ideal (InfinityIntegerRing F K)) = 0 := by
  classical
  ext Q
  rw [infinityIdealMultiplicityFinsupp_apply, Finsupp.coe_zero, Pi.zero_apply]
  simp

/-! ## 素理想情形 -/

/-- **素理想情形**：若 `q ⊆ B` 是素理想、`h` 生成 `relNorm A q`，则
`(degY h : ℤ)` 等于 `q` 的重数函数乘以无穷远位置次数之和。 -/
private theorem degY_relNorm_prime
    (q : Ideal (InfinityIntegerRing F K)) (hq : Prime q)
    (h : InfinityPolynomialRing F K)
    (hgen : Ideal.relNorm (InfinityPolynomialRing F K) q = Ideal.span {h}) :
    (degY F K h : ℤ) =
      (infinityIdealMultiplicityFinsupp F K q).sum
        (fun Q c => c * (infinityDegree F K Q : ℤ)) := by
  classical
  have hq_ne : q ≠ ⊥ := hq.ne_zero
  have hq_prime : q.IsPrime := Ideal.isPrime_of_prime hq
  have hq_max : q.IsMaximal := Ideal.IsPrime.isMaximal hq_prime hq_ne
  let p : Ideal (InfinityPolynomialRing F K) := q.under (InfinityPolynomialRing F K)
  have hp_prime : p.IsPrime := by
    change (q.under (InfinityPolynomialRing F K)).IsPrime
    infer_instance
  have hp_ne : p ≠ ⊥ := by
    change q.under (InfinityPolynomialRing F K) ≠ ⊥
    exact Ideal.under_ne_bot (A := InfinityPolynomialRing F K) hq_ne
  letI : p.IsMaximal := Ideal.IsPrime.isMaximal hp_prime hp_ne
  let g : InfinityPolynomialRing F K := Submodule.IsPrincipal.generator p
  have hg_span : Ideal.span {g} = p := Ideal.span_singleton_generator p
  have hrel : Ideal.relNorm (InfinityPolynomialRing F K) q =
      p ^ q.inertiaDeg (InfinityPolynomialRing F K) := by
    letI : q.LiesOver p := by
      change q.LiesOver (q.under (InfinityPolynomialRing F K))
      infer_instance
    exact Ideal.relNorm_eq_pow_of_isMaximal (R := InfinityPolynomialRing F K)
      (S := InfinityIntegerRing F K) q p
  have hrel' : Ideal.relNorm (InfinityPolynomialRing F K) q =
      Ideal.span {g ^ q.inertiaDeg (InfinityPolynomialRing F K)} := by
    rw [hrel, ← hg_span, Ideal.span_singleton_pow]
  have hspan : Ideal.span {h} =
      Ideal.span {g ^ q.inertiaDeg (InfinityPolynomialRing F K)} := by
    rw [← hgen, hrel']
  have hdeg : degY F K h = q.inertiaDeg (InfinityPolynomialRing F K) * degY F K g := by
    rw [degY_eq_of_span_singleton_eq F K hspan, degY_pow]
  have hsupp : ∀ Q : InfinityPlace F K, infinityIdealMultiplicityFinsupp F K q Q ≠ 0 →
      Q = ⟨q, hq_prime, hq_ne⟩ := by
    intro Q hQ
    rw [infinityIdealMultiplicityFinsupp_apply] at hQ
    have hpos : 0 < multiplicity Q.asIdeal q := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hQ (by simp [h0])
    have hdvd : Q.asIdeal ∣ q := dvd_of_multiplicity_pos hpos
    have heq : Q.asIdeal = q :=
      (hq_max.eq_of_le Q.isMaximal.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    exact IsDedekindDomain.HeightOneSpectrum.ext heq
  have hfinQ : FiniteMultiplicity q q := FiniteMultiplicity.of_prime_left hq hq_ne
  have hsum : (infinityIdealMultiplicityFinsupp F K q).sum
        (fun Q c => c * (infinityDegree F K Q : ℤ)) =
      (infinityDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
    change ∑ Q ∈ (infinityIdealMultiplicityFinsupp F K q).support,
      infinityIdealMultiplicityFinsupp F K q Q * (infinityDegree F K Q : ℤ) = _
    calc
      ∑ Q ∈ (infinityIdealMultiplicityFinsupp F K q).support,
          infinityIdealMultiplicityFinsupp F K q Q * (infinityDegree F K Q : ℤ) =
        infinityIdealMultiplicityFinsupp F K q ⟨q, hq_prime, hq_ne⟩ *
          (infinityDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
            refine Finset.sum_eq_single (M := ℤ)
              (s := (infinityIdealMultiplicityFinsupp F K q).support)
              (f := fun Q => infinityIdealMultiplicityFinsupp F K q Q *
                (infinityDegree F K Q : ℤ)) (⟨q, hq_prime, hq_ne⟩ : InfinityPlace F K) ?_ ?_
            · intro Q hQmem hQne
              exact absurd (hsupp Q (Finsupp.mem_support_iff.mp hQmem)) hQne
            · intro hQ
              exact absurd (Finsupp.mem_support_iff.mpr (by
                rw [infinityIdealMultiplicityFinsupp_apply]
                simp [multiplicity_self hfinQ])) hQ
      _ = (infinityDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
        rw [infinityIdealMultiplicityFinsupp_apply]
        simp [multiplicity_self hfinQ]
  have hplace : infinityDegree F K ⟨q, hq_prime, hq_ne⟩ =
      basePrimeDegreeY F K p * q.inertiaDeg (InfinityPolynomialRing F K) := by
    exact infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg F K ⟨q, hq_prime, hq_ne⟩
  have hpdeg : basePrimeDegreeY F K p = degY F K g := rfl
  rw [hdeg]
  push_cast
  calc
    (q.inertiaDeg (InfinityPolynomialRing F K) : ℤ) * (degY F K g : ℤ) =
        (infinityDegree F K ⟨q, hq_prime, hq_ne⟩ : ℤ) := by
      rw [hplace, hpdeg]
      push_cast
      ring
    _ = (infinityIdealMultiplicityFinsupp F K q).sum
        (fun Q c => c * (infinityDegree F K Q : ℤ)) := hsum.symm

/-! ## 一般非零理想：素因子归纳 -/

/-- **一般理想次数公式**：对任意非零理想 `I ⊆ B` 与 `relNorm A I` 的任一生成元 `h`，
`(degY h : ℤ) = ∑_Q v_Q(I) · infinityDegree Q`。 -/
theorem degY_relNorm_eq_sum_infinityMultiplicity
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥)
    (h : InfinityPolynomialRing F K)
    (hgen : Ideal.relNorm (InfinityPolynomialRing F K) I = Ideal.span {h}) :
    (degY F K h : ℤ) =
      (infinityIdealMultiplicityFinsupp F K I).sum
        (fun Q c => c * (infinityDegree F K Q : ℤ)) := by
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
      have hspan : Ideal.span {h} = Ideal.span {(1 : InfinityPolynomialRing F K)} := by
        rw [← hgen, Ideal.relNorm_top]
        simp
      have hdeg : degY F K h = 0 := by
        simpa [degY] using degY_eq_of_span_singleton_eq F K hspan
      rw [hdeg]
      simp
  | h₃ a q ha hq ih =>
      intro _ h hgen
      have hq_ne : q ≠ ⊥ := hq.ne_zero
      obtain ⟨hq', hqgen⟩ :=
        (IsPrincipalIdealRing.principal (Ideal.relNorm (InfinityPolynomialRing F K) q)).principal
      obtain ⟨ha', hagen⟩ :=
        (IsPrincipalIdealRing.principal (Ideal.relNorm (InfinityPolynomialRing F K) a)).principal
      have hrel_q_ne : Ideal.relNorm (InfinityPolynomialRing F K) q ≠ ⊥ := by
        rw [Ne, Ideal.relNorm_eq_bot_iff]
        exact hq_ne
      have hrel_a_ne : Ideal.relNorm (InfinityPolynomialRing F K) a ≠ ⊥ := by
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
      have hq'_symm_ne : (infinityPolynomialsAlgEquiv F K).symm hq' ≠ 0 := by
        simpa using (infinityPolynomialsAlgEquiv F K).symm.injective.ne hq'0
      have ha'_symm_ne : (infinityPolynomialsAlgEquiv F K).symm ha' ≠ 0 := by
        simpa using (infinityPolynomialsAlgEquiv F K).symm.injective.ne ha'0
      have hdeg : degY F K h = degY F K hq' + degY F K ha' := by
        rw [degY_eq_of_span_singleton_eq F K hspan, degY, map_mul,
          Polynomial.natDegree_mul hq'_symm_ne ha'_symm_ne]
        rfl
      have hprime : (degY F K hq' : ℤ) =
          (infinityIdealMultiplicityFinsupp F K q).sum
            (fun Q c => c * (infinityDegree F K Q : ℤ)) :=
        degY_relNorm_prime F K q hq hq' hqgen
      have hih : (degY F K ha' : ℤ) =
          (infinityIdealMultiplicityFinsupp F K a).sum
            (fun Q c => c * (infinityDegree F K Q : ℤ)) :=
        ih ha ha' hagen
      have hsplit : (infinityIdealMultiplicityFinsupp F K (q * a)).sum
            (fun Q c => c * (infinityDegree F K Q : ℤ)) =
          (infinityIdealMultiplicityFinsupp F K q).sum
            (fun Q c => c * (infinityDegree F K Q : ℤ)) +
          (infinityIdealMultiplicityFinsupp F K a).sum
            (fun Q c => c * (infinityDegree F K Q : ℤ)) := by
        rw [infinityIdealMultiplicityFinsupp_mul F K q a hq_ne ha, Finsupp.sum_add_index']
        · intro Q
          simp
        · intro Q x y
          ring
      rw [hdeg]
      push_cast
      rw [hprime, hih, hsplit]

/-! ## 无穷远分歧指数的有限支撑函数与主定理 -/

/-- 无穷远分歧理想在各位置的重数组成的整系数有限支撑函数。 -/
noncomputable def infinityDifferentExponentFinsupp : InfinityPlace F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun Q => (infinityDifferentExponent F K Q : ℤ)) (by
    have hD_ne : differentIdeal (InfinityPolynomialRing F K)
        (InfinityIntegerRing F K) ≠ ⊥ := infinityDifferentIdeal_ne_bot' F K
    have hfin : {Q : InfinityPlace F K | infinityDifferentExponent F K Q ≠ 0}.Finite := by
      refine Set.Finite.subset (Ideal.finite_factors hD_ne) ?_
      intro Q hQ
      exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
    refine Set.Finite.subset hfin ?_
    intro Q hQ
    exact fun h => hQ (by simp [h]))

@[simp]
theorem infinityDifferentExponentFinsupp_apply (Q : InfinityPlace F K) :
    infinityDifferentExponentFinsupp F K Q = (infinityDifferentExponent F K Q : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe Q

/-- **无穷远分歧理想范数的次数**：存在非零 `h : A` 生成 `relNorm A 𝔇∞`，
其 `degY` 等于无穷远分歧除子的加权次数。 -/
theorem exists_degY_relNorm_infinityDifferentIdeal_eq_infinityDivisorDegree :
    ∃ h : InfinityPolynomialRing F K, h ≠ 0 ∧
      Ideal.relNorm (InfinityPolynomialRing F K)
        (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
        Ideal.span {h} ∧
      (degY F K h : ℤ) = infinityDivisorDegree F K
        (infinityDifferentExponentFinsupp F K) := by
  classical
  obtain ⟨h, hgen⟩ := (IsPrincipalIdealRing.principal
    (Ideal.relNorm (InfinityPolynomialRing F K)
      (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)))).principal
  refine ⟨h, ?_, hgen, ?_⟩
  · intro h0
    have hbot : Ideal.span {h} = ⊥ := by
      rw [h0, Ideal.span_singleton_eq_bot]
    have hrel_bot : Ideal.relNorm (InfinityPolynomialRing F K)
        (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) = ⊥ := by
      rw [hgen]
      exact hbot
    exact (infinityDifferentIdeal_ne_bot' F K) (Ideal.relNorm_eq_bot_iff.mp hrel_bot)
  · have hfin_eq : infinityIdealMultiplicityFinsupp F K
        (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
        infinityDifferentExponentFinsupp F K := by
      ext Q
      simp [infinityIdealMultiplicityFinsupp_apply, infinityDifferentExponentFinsupp_apply,
        infinityDifferentExponent]
    rw [degY_relNorm_eq_sum_infinityMultiplicity F K _ (infinityDifferentIdeal_ne_bot' F K)
      h hgen, infinityDivisorDegree, ← hfin_eq]

/-- 用完整位置集上的 `fullDivisorDegree` 表示同一结论：分歧除子沿 `Sum.inr` 嵌入。 -/
theorem exists_degY_relNorm_infinityDifferentIdeal_eq_fullDivisorDegree_embDomain_inr :
    ∃ h : InfinityPolynomialRing F K, h ≠ 0 ∧
      Ideal.relNorm (InfinityPolynomialRing F K)
        (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
        Ideal.span {h} ∧
      (degY F K h : ℤ) = fullDivisorDegree F K
        ((infinityDifferentExponentFinsupp F K).embDomain Function.Embedding.inr) := by
  obtain ⟨h, hh, hgen, hdeg⟩ :=
    exists_degY_relNorm_infinityDifferentIdeal_eq_infinityDivisorDegree F K
  refine ⟨h, hh, hgen, ?_⟩
  rw [hdeg, fullDivisorDegree, infinityDivisorDegree, Finsupp.sum_embDomain]
  rfl

/-! ## 回拉为 `Polynomial F` 的次数 -/

/-- 经 `infinityPolynomialsAlgEquiv` 回拉到 `Polynomial F` 后，生成元的通常
`natDegree` 与 `degY` 相同。 -/
theorem natDegree_infinityPolynomialsAlgEquiv_symm (h : InfinityPolynomialRing F K) :
    ((infinityPolynomialsAlgEquiv F K).symm h).natDegree = degY F K h := rfl

/-- 主定理的 `Polynomial F` 次数版本：`h` 经图表等价回拉后的 `natDegree`
等于 `deg 𝔇∞`。 -/
theorem exists_natDegree_pullback_relNorm_infinityDifferentIdeal :
    ∃ h : InfinityPolynomialRing F K, h ≠ 0 ∧
      Ideal.relNorm (InfinityPolynomialRing F K)
        (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
        Ideal.span {h} ∧
      (((infinityPolynomialsAlgEquiv F K).symm h).natDegree : ℤ) =
        infinityDivisorDegree F K (infinityDifferentExponentFinsupp F K) := by
  obtain ⟨h, hh, hgen, hdeg⟩ :=
    exists_degY_relNorm_infinityDifferentIdeal_eq_infinityDivisorDegree F K
  exact ⟨h, hh, hgen, by rw [natDegree_infinityPolynomialsAlgEquiv_symm, hdeg]⟩

/-! ## 公理审计 -/

#print axioms degY_relNorm_eq_sum_infinityMultiplicity
#print axioms exists_degY_relNorm_infinityDifferentIdeal_eq_infinityDivisorDegree
#print axioms exists_degY_relNorm_infinityDifferentIdeal_eq_fullDivisorDegree_embDomain_inr
#print axioms exists_natDegree_pullback_relNorm_infinityDifferentIdeal

end

end FormalDerivative
