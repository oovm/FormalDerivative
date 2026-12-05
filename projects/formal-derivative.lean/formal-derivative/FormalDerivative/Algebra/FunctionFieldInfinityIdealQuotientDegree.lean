import FormalDerivative.Algebra.FunctionFieldInfinityRelNormDegree
import FormalDerivative.Algebra.FunctionFieldDiscriminantDegree
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Submodule.Map

/-!
# 倒数图：整数环理想商的维数、余不同与判别式次数

设 `A = infinityPolynomials F K ≅ F[Y]`，`B = InfinityIntegers F K`。
本文件把有限图 `FunctionFieldIdealQuotientDegree.lean` 的局部长度论证和
`FunctionFieldDiscriminantDegree.lean` 的分式理想三向等长搬到倒数图。

主要结论：

* 对任意非零理想 `I : Ideal B`，
  `Module.finrank F (B ⧸ I) = degY F K h`，其中 `relNorm A I = span {h}`；
* `Module.finrank F (𝔇∞⁻¹ / B) = Module.finrank F (B / 𝔇∞)`；
* 对任意 `A`-整基 `b`，`degY (infinityDiscA F K ι b)` 的整数嵌入等于
  `infinityDivisorDegree infinityDifferentExponentFinsupp`。

证明不使用幂基或单原素假设。倒数图的隐性代数实例及 `infinityChart_tower`
只在默认透明度下 defeq，因此沿用其他无穷图文件的透明度设置。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors Matrix IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField Module

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- `F → A → B` 与 `F → B` 一致。 -/
local instance infinityIdealQuotientPolynomialTower :
    IsScalarTower F (InfinityPolynomialRing F K) (InfinityIntegerRing F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `F → B → K` 与 `F → K` 一致。 -/
local instance infinityIdealQuotientIntegersKTower :
    IsScalarTower F (InfinityIntegerRing F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (InfinityIntegerRing F K) c =
      algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)
        (algebraMap F (InfinityPolynomialRing F K) c) from rfl,
    ← IsScalarTower.algebraMap_apply (InfinityPolynomialRing F K)
      (InfinityIntegerRing F K) K,
    ← IsScalarTower.algebraMap_apply F (InfinityPolynomialRing F K) K c]

/-! ## 任意非零理想商的有限维性 -/

/-- 非零理想 `I` 在 `A` 下的收缩非零。 -/
theorem infinityIdealUnderPolynomial_ne_bot
    {I : Ideal (InfinityIntegerRing F K)} (hI : I ≠ ⊥) :
    I.under (InfinityPolynomialRing F K) ≠ ⊥ :=
  Ideal.under_ne_bot (A := InfinityPolynomialRing F K) hI

/-- `A/p` 在 `F` 上有限维，只要 `p` 非零。 -/
theorem infinityPolynomialQuotient_finiteDimensional
    {p : Ideal (InfinityPolynomialRing F K)} (hp : p ≠ ⊥) :
    Module.Finite F (InfinityPolynomialRing F K ⧸ p) := by
  classical
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal p).principal
  have hg0 : g ≠ 0 := by
    intro h0
    apply hp
    rw [hg, h0, Ideal.span_singleton_eq_bot]
  let e := infinityPolynomialsAlgEquiv F K
  let p' : Ideal (Polynomial F) := p.map e.symm
  have hg0' : e.symm g ≠ 0 := by
    simpa using e.symm.injective.ne hg0
  have hp' : p' = Ideal.span {e.symm g} := by
    rw [show p' = p.map e.symm from rfl, hg, Ideal.map_span, Set.image_singleton]
  have hfin' : Module.Finite F (Polynomial F ⧸ p') := by
    rw [hp']
    exact (AdjoinRoot.powerBasis hg0').finite
  letI : p'.IsPrincipal := inferInstance
  let eQ : (InfinityPolynomialRing F K ⧸ p) ≃ₐ[F] (Polynomial F ⧸ p') :=
    Ideal.quotientEquivAlg (I := p) (J := p') e.symm rfl
  exact Module.Finite.equiv eQ.symm.toLinearEquiv

/-- 任意非零理想的商都是 `F` 上的有限维向量空间。 -/
theorem infinityIdealQuotient_finiteDimensional
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥) :
    Module.Finite F (InfinityIntegerRing F K ⧸ I) := by
  let A := InfinityPolynomialRing F K
  let B := InfinityIntegerRing F K
  let p : Ideal A := I.under A
  have hp : p ≠ ⊥ := infinityIdealUnderPolynomial_ne_bot F K hI
  have hAB : Module.Finite A B := inferInstance
  have hAIB : Module.Finite A (B ⧸ I) := Module.Finite.quotient A I
  letI : I.LiesOver p := inferInstance
  letI : Algebra (A ⧸ p) (B ⧸ I) := inferInstance
  have hpB : Module.Finite (A ⧸ p) (B ⧸ I) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ I)
  have hFAp : Module.Finite F (A ⧸ p) :=
    infinityPolynomialQuotient_finiteDimensional F K hp
  have hFApB : IsScalarTower F (A ⧸ p) (B ⧸ I) :=
    Ideal.Quotient.isScalarTower_of_liesOver (R := F) (P := I) (p := p)
  exact Module.Finite.trans (R := F) (A := A ⧸ p) (M := B ⧸ I)

/-! ## 素理想幂的相邻层 -/

section InfinityPrimePow

variable {F K}
variable {P : Ideal (InfinityIntegerRing F K)} [P.IsPrime]

private def infinityPrimePowMkQ (P : Ideal (InfinityIntegerRing F K)) (i : ℕ) :
    InfinityIntegerRing F K →ₗ[F]
      (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
  (P ^ (i + 1)).mkQ.restrictScalars F

private def infinityPrimePowLayerMap (a : InfinityIntegerRing F K) (i : ℕ) :
    InfinityIntegerRing F K →ₗ[F]
      (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
  infinityPrimePowMkQ (P := P) i ∘ₗ LinearMap.mulLeft F a

private def infinityPrimePowLayerSubmodule
    (P : Ideal (InfinityIntegerRing F K)) (i : ℕ) :
    Submodule F (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
  ((P ^ i).restrictScalars F).map (infinityPrimePowMkQ P i)

private theorem infinityPrimePowLayerMap_apply
    (a b : InfinityIntegerRing F K) (i : ℕ) :
    infinityPrimePowLayerMap (P := P) a i b =
      Ideal.Quotient.mk (P ^ (i + 1)) (a * b) := rfl

private theorem infinityPrimePowLayerMap_ker (hP : P ≠ ⊥) {i : ℕ}
    {a : InfinityIntegerRing F K}
    (ha : a ∈ P ^ i) (ha_not : a ∉ P ^ (i + 1)) :
    LinearMap.ker (infinityPrimePowLayerMap (P := P) a i) = P.restrictScalars F := by
  ext b
  simp only [LinearMap.mem_ker]
  change Submodule.Quotient.mk (a * b) = 0 ↔ b ∈ P.restrictScalars F
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hab
    exact Ideal.mem_prime_of_mul_mem_pow hP ha_not hab
  · intro hb
    have hbP : b ∈ P := hb
    have hmul : a * b ∈ P ^ i * P := Ideal.mul_mem_mul ha hbP
    have hpow : P ^ i * P = P ^ (i + 1) := by rw [pow_succ]
    rwa [hpow] at hmul

private theorem infinityPrimePowLayerMap_range (hP : P ≠ ⊥) {i : ℕ}
    {a : InfinityIntegerRing F K}
    (ha : a ∈ P ^ i) (ha_not : a ∉ P ^ (i + 1)) :
    LinearMap.range (infinityPrimePowLayerMap (P := P) a i) =
      infinityPrimePowLayerSubmodule P i := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨a * b, Ideal.mul_mem_right b (P ^ i) ha, ?_⟩
    rfl
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, e, he, hc_eq⟩ :=
      Ideal.exists_mul_add_mem_pow_succ hP a c ha ha_not hc
    refine ⟨b, ?_⟩
    change (P ^ (i + 1)).mkQ (a * b) = (P ^ (i + 1)).mkQ c
    rw [← hc_eq]
    exact (Submodule.Quotient.eq _).mpr (by
      have hdiff : a * b - (a * b + e) = -e := by ring
      rw [hdiff]
      exact (P ^ (i + 1)).neg_mem he)

/-- `P^i/P^(i+1)` 与 `B/P` 的 `F`-线性等价。 -/
def infinityPrimePowLayerLinearEquiv (hP : P ≠ ⊥) {i : ℕ}
    {a : InfinityIntegerRing F K}
    (ha : a ∈ P ^ i) (ha_not : a ∉ P ^ (i + 1)) :
    (InfinityIntegerRing F K ⧸ P) ≃ₗ[F] infinityPrimePowLayerSubmodule P i := by
  let φ := infinityPrimePowLayerMap (P := P) a i
  let P_F : Submodule F (InfinityIntegerRing F K) := P.restrictScalars F
  have hker : LinearMap.ker φ = P_F := infinityPrimePowLayerMap_ker hP ha ha_not
  have hrange : LinearMap.range φ = infinityPrimePowLayerSubmodule P i :=
    infinityPrimePowLayerMap_range hP ha ha_not
  have e : (InfinityIntegerRing F K ⧸ P_F) ≃ₗ[F] φ.range :=
    (Submodule.quotEquivOfEq P_F φ.ker hker.symm).trans φ.quotKerEquivRange
  exact e.trans (LinearEquiv.ofEq φ.range (infinityPrimePowLayerSubmodule P i) hrange)

end InfinityPrimePow

/-- 素理想幂商的有限维性。 -/
theorem infinityIdealQuotient_primePow_finiteDimensional
    (P : Ideal (InfinityIntegerRing F K)) [P.IsPrime] (hP : P ≠ ⊥) (e : ℕ) :
    Module.Finite F (InfinityIntegerRing F K ⧸ P ^ e) := by
  induction e with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Module.Finite.of_surjective
        (0 : F →ₗ[F] (InfinityIntegerRing F K ⧸ ⊤))
        (fun x => ⟨0, Subsingleton.elim _ _⟩)
  | succ i ih =>
      haveI : Module.Finite F (InfinityIntegerRing F K ⧸ P) :=
        infinityIdealQuotient_finiteDimensional F K P hP
      have hlt : P ^ (i + 1) < P ^ i := Ideal.pow_succ_lt_pow hP i
      obtain ⟨a, ha, ha_not⟩ := IsConcreteLE.exists_of_lt hlt
      let N : Submodule F (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
        infinityPrimePowLayerSubmodule P i
      have hlayer : Module.Finite F N :=
        Module.Finite.equiv (infinityPrimePowLayerLinearEquiv hP ha ha_not)
      let N_B : Submodule (InfinityIntegerRing F K)
          (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
        Submodule.map (P ^ (i + 1)).mkQ
          (P ^ i : Submodule (InfinityIntegerRing F K) (InfinityIntegerRing F K))
      have hN : N_B.restrictScalars F = N := rfl
      let eThirdB : ((InfinityIntegerRing F K ⧸ P ^ (i + 1)) ⧸ N_B) ≃ₗ[InfinityIntegerRing F K]
          (InfinityIntegerRing F K ⧸ P ^ i) :=
        Submodule.quotientQuotientEquivQuotient (P ^ (i + 1)) (P ^ i) hlt.le
      let eThird : ((InfinityIntegerRing F K ⧸ P ^ (i + 1)) ⧸ N) ≃ₗ[F]
          (InfinityIntegerRing F K ⧸ P ^ i) := by
        rw [← hN]
        exact eThirdB.restrictScalars F
      have hquot : Module.Finite F
          ((InfinityIntegerRing F K ⧸ P ^ (i + 1)) ⧸ N) :=
        Module.Finite.equiv eThird.symm
      exact Module.Finite.of_submodule_quotient N

/-- **素理想幂公式**：
`finrank F (B/P^e) = e * finrank F (B/P) = e * infinityDegree P0`。 -/
theorem infinity_finrank_quotient_primePow
    (P : Ideal (InfinityIntegerRing F K)) [P.IsPrime] (hP : P ≠ ⊥) (e : ℕ) :
    Module.finrank F (InfinityIntegerRing F K ⧸ P ^ e) =
      e * Module.finrank F (InfinityIntegerRing F K ⧸ P) := by
  have hPfin : Module.Finite F (InfinityIntegerRing F K ⧸ P) :=
    infinityIdealQuotient_finiteDimensional F K P hP
  induction e with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      simp only [Nat.zero_mul]
      exact @Module.finrank_zero_of_subsingleton F
        (InfinityIntegerRing F K ⧸ (⊤ : Ideal _)) _ _ _ _
        (Ideal.Quotient.subsingleton_iff.mpr rfl)
  | succ i ih =>
      have hfinSucc : Module.Finite F (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
        infinityIdealQuotient_primePow_finiteDimensional F K P hP (i + 1)
      have hfinI : Module.Finite F (InfinityIntegerRing F K ⧸ P ^ i) :=
        infinityIdealQuotient_primePow_finiteDimensional F K P hP i
      letI := hfinSucc
      letI := hfinI
      have hlt : P ^ (i + 1) < P ^ i := Ideal.pow_succ_lt_pow hP i
      obtain ⟨a, ha, ha_not⟩ := IsConcreteLE.exists_of_lt hlt
      let N : Submodule F (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
        infinityPrimePowLayerSubmodule P i
      let eLayer : (InfinityIntegerRing F K ⧸ P) ≃ₗ[F] N :=
        infinityPrimePowLayerLinearEquiv hP ha ha_not
      have hNrank : Module.finrank F N =
          Module.finrank F (InfinityIntegerRing F K ⧸ P) :=
        LinearEquiv.finrank_eq eLayer.symm
      let N_B : Submodule (InfinityIntegerRing F K)
          (InfinityIntegerRing F K ⧸ P ^ (i + 1)) :=
        Submodule.map (P ^ (i + 1)).mkQ
          (P ^ i : Submodule (InfinityIntegerRing F K) (InfinityIntegerRing F K))
      have hN : N_B.restrictScalars F = N := rfl
      let eThirdB : ((InfinityIntegerRing F K ⧸ P ^ (i + 1)) ⧸ N_B) ≃ₗ[InfinityIntegerRing F K]
          (InfinityIntegerRing F K ⧸ P ^ i) :=
        Submodule.quotientQuotientEquivQuotient (P ^ (i + 1)) (P ^ i) hlt.le
      let eThird : ((InfinityIntegerRing F K ⧸ P ^ (i + 1)) ⧸ N) ≃ₗ[F]
          (InfinityIntegerRing F K ⧸ P ^ i) := by
        rw [← hN]
        exact eThirdB.restrictScalars F
      have hThirdRank : Module.finrank F
          ((InfinityIntegerRing F K ⧸ P ^ (i + 1)) ⧸ N) =
          Module.finrank F (InfinityIntegerRing F K ⧸ P ^ i) :=
        LinearEquiv.finrank_eq eThird
      have hrank := N.finrank_quotient_add_finrank
      rw [hThirdRank, hNrank] at hrank
      rw [Nat.succ_mul]
      omega

/-! ## 互素理想与 CRT -/

/-- 互素理想乘积的商维数等于两个商维数之和。 -/
theorem infinity_finrank_quotient_mul_of_isCoprime
    {I J : Ideal (InfinityIntegerRing F K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : IsCoprime I J) :
    Module.finrank F (InfinityIntegerRing F K ⧸ (I * J)) =
      Module.finrank F (InfinityIntegerRing F K ⧸ I) +
        Module.finrank F (InfinityIntegerRing F K ⧸ J) := by
  haveI := infinityIdealQuotient_finiteDimensional F K I hI
  haveI := infinityIdealQuotient_finiteDimensional F K J hJ
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  haveI := infinityIdealQuotient_finiteDimensional F K (I * J) hIJ
  let eRing := Ideal.quotientMulEquivQuotientProd I J hcop
  let eAlg : (InfinityIntegerRing F K ⧸ (I * J)) ≃ₐ[F]
      ((InfinityIntegerRing F K ⧸ I) × (InfinityIntegerRing F K ⧸ J)) :=
    AlgEquiv.ofRingEquiv (f := eRing) fun r => by
      change eRing (Ideal.Quotient.mk (I * J) (algebraMap F (InfinityIntegerRing F K) r)) =
        (algebraMap F (InfinityIntegerRing F K ⧸ I) r,
          algebraMap F (InfinityIntegerRing F K ⧸ J) r)
      rfl
  rw [LinearEquiv.finrank_eq eAlg.toLinearEquiv, Module.finrank_prod]

/-- 两个互不相同的非零素理想的幂互素。 -/
theorem infinity_ideal_isCoprime_pow_of_ne
    {P Q : Ideal (InfinityIntegerRing F K)}
    (hP : Prime P) (hQ : Prime Q) (hne : P ≠ Q) (i j : ℕ) :
    IsCoprime (P ^ i) (Q ^ j) := by
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hP.ne_zero
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQprime hQ.ne_zero
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top
    (Ideal.IsMaximal.coprime_of_ne hPmax hQmax hne))

private theorem infinity_multiplicity_primePow_eq_zero_of_ne
    {P Q : Ideal (InfinityIntegerRing F K)} (hP : Prime P) (hQ : Prime Q)
    (hne : P ≠ Q) (e : ℕ) : multiplicity Q (P ^ e) = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro hdvd
  have hPQdvd : Q ∣ P := hQ.dvd_of_dvd_pow hdvd
  have hPQ : P ≤ Q := Ideal.le_of_dvd hPQdvd
  have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  exact hne ((Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hP) hP.ne_zero).eq_of_le
    hQprime.ne_top hPQ)

/-- 素理想幂的局部长度公式。 -/
theorem infinity_finrank_quotient_primePow_eq_sum_multiplicity
    {P : Ideal (InfinityIntegerRing F K)} (hP : Prime P) (e : ℕ) :
    (Module.finrank F (InfinityIntegerRing F K ⧸ P ^ e) : ℤ) =
      (infinityIdealMultiplicityFinsupp F K (P ^ e)).sum
        (fun Q c => c * (infinityDegree F K Q : ℤ)) := by
  classical
  have hPne : P ≠ ⊥ := hP.ne_zero
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hPne
  let P0 : InfinityPlace F K := ⟨P, hPprime, hPne⟩
  rw [infinity_finrank_quotient_primePow F K P hPne e]
  have hmultP : multiplicity P (P ^ e) = e := by
    rw [multiplicity_pow hP]
    have hfin : FiniteMultiplicity P P := FiniteMultiplicity.of_prime_left hP hPne
    rw [multiplicity_self hfin, mul_one]
  have hsupp : ∀ Q : InfinityPlace F K, Q ≠ P0 →
      multiplicity Q.asIdeal (P ^ e) = 0 := by
    intro Q hQ
    exact infinity_multiplicity_primePow_eq_zero_of_ne F K (P := P) (Q := Q.asIdeal) hP
      (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime)
      (fun heq => hQ (IsDedekindDomain.HeightOneSpectrum.ext heq.symm)) e
  have hfin_eq : infinityIdealMultiplicityFinsupp F K (P ^ e) =
      Finsupp.single P0 (e : ℤ) := by
    ext Q
    rw [infinityIdealMultiplicityFinsupp_apply]
    by_cases hQ : Q = P0
    · subst Q
      rw [Finsupp.single_eq_same, hmultP]
    · rw [Finsupp.single_eq_of_ne hQ, hsupp Q hQ, Nat.cast_zero]
  rw [hfin_eq, Finsupp.sum_single_index (by simp)]
  simp [P0, infinityDegree]

/-! ## 一般非零理想 -/

/-- **一般理想的商维数局部长度公式**：
`(finrank F (B/I) : ℤ) = ∑_Q v_Q(I) · infinityDegree Q`。 -/
theorem infinity_finrank_quotient_eq_sum_multiplicity
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥) :
    (Module.finrank F (InfinityIntegerRing F K ⧸ I) : ℤ) =
      (infinityIdealMultiplicityFinsupp F K I).sum
        (fun Q c => c * (infinityDegree F K Q : ℤ)) := by
  classical
  let Q : Ideal (InfinityIntegerRing F K) → Prop := fun J => J ≠ ⊥ →
    (Module.finrank F (InfinityIntegerRing F K ⧸ J) : ℤ) =
      (infinityIdealMultiplicityFinsupp F K J).sum
        (fun P c => c * (infinityDegree F K P : ℤ))
  have h0 : Q ⊥ := fun h => absurd rfl h
  have h1 : ∀ {x : Ideal (InfinityIntegerRing F K)}, IsUnit x → Q x := by
    intro x hx hx_ne
    have hx_top : x = (⊤ : Ideal (InfinityIntegerRing F K)) := Ideal.isUnit_iff.mp hx
    subst x
    have hzero : Module.finrank F
        (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) = 0 := by
      exact @Module.finrank_zero_of_subsingleton F
        (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) _ _ _ _
        (Ideal.Quotient.subsingleton_iff.mpr rfl)
    rw [hzero]
    simp
  have hpr : ∀ {p : Ideal (InfinityIntegerRing F K)} (e : ℕ), Prime p → Q (p ^ e) := by
    intro p e hp _
    exact infinity_finrank_quotient_primePow_eq_sum_multiplicity F K hp e
  have hcp : ∀ {x y : Ideal (InfinityIntegerRing F K)},
      IsRelPrime x y → Q x → Q y → Q (x * y) := by
    intro x y hrel hx hy hxy
    have hx_ne : x ≠ ⊥ := by
      rintro rfl
      exact hxy (by simp)
    have hy_ne : y ≠ ⊥ := by
      rintro rfl
      exact hxy (by simp)
    have hcop : IsCoprime x y := ideal_isCoprime_of_isRelPrime hrel
    have hdim := infinity_finrank_quotient_mul_of_isCoprime F K hx_ne hy_ne hcop
    have hsum : (infinityIdealMultiplicityFinsupp F K (x * y)).sum
        (fun P c => c * (infinityDegree F K P : ℤ)) =
        (infinityIdealMultiplicityFinsupp F K x).sum
          (fun P c => c * (infinityDegree F K P : ℤ)) +
        (infinityIdealMultiplicityFinsupp F K y).sum
          (fun P c => c * (infinityDegree F K P : ℤ)) := by
      rw [infinityIdealMultiplicityFinsupp_mul F K x y hx_ne hy_ne,
        Finsupp.sum_add_index']
      · intro P
        simp
      · intro P a b
        ring
    rw [hdim, Nat.cast_add, hx hx_ne, hy hy_ne, hsum]
  exact UniqueFactorizationMonoid.induction_on_coprime I h0 h1 hpr hcp hI

/-- **商维数等于相对范数生成元的 `degY`**。 -/
theorem infinity_finrank_quotient_eq_degY_relNorm
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥)
    (h : InfinityPolynomialRing F K)
    (hgen : Ideal.relNorm (InfinityPolynomialRing F K) I = Ideal.span {h}) :
    Module.finrank F (InfinityIntegerRing F K ⧸ I) = degY F K h := by
  have hdim := infinity_finrank_quotient_eq_sum_multiplicity F K I hI
  have hnorm := degY_relNorm_eq_sum_infinityMultiplicity F K I hI h hgen
  exact Nat.cast_inj.mp (hdim.trans hnorm.symm)

/-- 任意非零理想的相对范数都有非零生成元，其 `degY` 就是商的维数。 -/
theorem infinity_exists_degY_relNorm_eq_finrank_quotient
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥) :
    ∃ h : InfinityPolynomialRing F K, h ≠ 0 ∧
      Ideal.relNorm (InfinityPolynomialRing F K) I = Ideal.span {h} ∧
      Module.finrank F (InfinityIntegerRing F K ⧸ I) = degY F K h := by
  classical
  obtain ⟨h, hgen⟩ :=
    (IsPrincipalIdealRing.principal
      (Ideal.relNorm (InfinityPolynomialRing F K) I)).principal
  have hrel_ne : Ideal.relNorm (InfinityPolynomialRing F K) I ≠ ⊥ := by
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact hI
  have hh0 : h ≠ 0 := by
    intro h0
    apply hrel_ne
    rw [hgen, h0, Ideal.span_singleton_eq_bot]
  exact ⟨h, hh0, hgen, infinity_finrank_quotient_eq_degY_relNorm F K I hI h hgen⟩

/-! ## 余不同与分歧理想的等长 -/

/-- `𝔇∞⁻¹` 作为 `K` 的 `A`-子模。 -/
noncomputable def infinityDifferentInverseA :
    Submodule (InfinityPolynomialRing F K) K :=
  let Df : FractionalIdeal (InfinityIntegerRing F K)⁰ K :=
    differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)
  ((Df⁻¹ : FractionalIdeal (InfinityIntegerRing F K)⁰ K) :
    Submodule (InfinityIntegerRing F K) K).restrictScalars
      (InfinityPolynomialRing F K)

/-- `B` 在 `𝔇∞⁻¹` 中作为 `A`-子模的嵌入。 -/
noncomputable def infinityIntegralInDifferentInverse :
    Submodule (InfinityPolynomialRing F K) (infinityDifferentInverseA F K) :=
  ((1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
    (InfinityPolynomialRing F K)).comap (infinityDifferentInverseA F K).subtype

/-- **余不同商与分歧理想商等维数**：
`finrank F (𝔇∞⁻¹/B) = finrank F (B/𝔇∞)`。 -/
theorem infinity_finrank_differentInverse_quotient_eq_differentIdeal_quotient :
    Module.finrank F
        (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K) =
      Module.finrank F
        (InfinityIntegerRing F K ⧸
          differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) := by
  let A := InfinityPolynomialRing F K
  let B := InfinityIntegerRing F K
  let D : Ideal B := differentIdeal A B
  let Df : FractionalIdeal B⁰ K := D
  let Di : FractionalIdeal B⁰ K := Df⁻¹
  have hD0 : Df ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero' (by simp)]
    exact infinityDifferentIdeal_ne_bot' F K
  have h1inv : (1 : FractionalIdeal B⁰ K) ≤ Di := by
    have h := (FractionalIdeal.le_inv_comm (A := B) (K := K)
      (I := Df) (J := 1) hD0
      (one_ne_zero : (1 : FractionalIdeal B⁰ K) ≠ 0)).mp
        (by simpa using (FractionalIdeal.coeIdeal_le_one (I := D) : Df ≤ 1))
    simpa [Di] using h
  have hH : (1 : FractionalIdeal B⁰ K) * 1 = Di * Df := by
    rw [one_mul, mul_comm, mul_inv_cancel₀ hD0]
  let e := FractionalIdeal.quotientEquiv (R := B) (K := K)
    1 Df Di 1 hH FractionalIdeal.coeIdeal_le_one h1inv one_ne_zero one_ne_zero
  let M1 : Submodule B K := (1 : FractionalIdeal B⁰ K)
  let qD : Submodule B M1 := (Df : Submodule B K).comap M1.subtype
  let p : Submodule B K := (Di : Submodule B K)
  let q1 : Submodule B p :=
    ((1 : FractionalIdeal B⁰ K) : Submodule B K).comap p.subtype
  have hefin := (e.restrictScalars F).finrank_eq
  have hefin' : Module.finrank F (M1 ⧸ qD) = Module.finrank F (p ⧸ q1) := hefin

  let f : B →ₗ[B] K := Algebra.linearMap B K
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective B K
  let e0 : B ≃ₗ[B] f.range := LinearEquiv.ofInjective f hf
  have hrange : f.range = M1 :=
    Submodule.one_eq_range.symm.trans FractionalIdeal.coeToSubmodule_one.symm
  let eB : B ≃ₗ[B] M1 := e0.trans (LinearEquiv.ofEq f.range M1 hrange)
  have hmapD : Submodule.map (eB : B →ₗ[B] M1) D = qD := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change algebraMap B K x ∈ (Df : Submodule B K)
      exact (FractionalIdeal.mem_coeIdeal B⁰).mpr ⟨x, hx, rfl⟩
    · intro hy
      have hy' : (y : K) ∈ (Df : Submodule B K) := hy
      obtain ⟨x, hx, hxy⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hy'
      refine ⟨x, hx, ?_⟩
      apply Subtype.ext
      change algebraMap B K x = (y : K)
      exact hxy
  let eLeftQ := Submodule.Quotient.equiv D qD eB hmapD
  have hdimLeft : Module.finrank F (B ⧸ D) = Module.finrank F (M1 ⧸ qD) :=
    (eLeftQ.restrictScalars F).finrank_eq

  let q1r : Submodule A p := q1.restrictScalars A
  let eRestr : (p ⧸ q1r) ≃ₗ[A] (p ⧸ q1) :=
    Submodule.Quotient.restrictScalarsEquiv A q1
  have hdimRight1 : Module.finrank F (p ⧸ q1r) = Module.finrank F (p ⧸ q1) :=
    (eRestr.restrictScalars F).finrank_eq

  let pA : Submodule A K := p.restrictScalars A
  let qA : Submodule A pA :=
    (((1 : FractionalIdeal B⁰ K) : Submodule B K).restrictScalars A).comap pA.subtype
  let eDA : pA ≃ₗ[B] p := Submodule.restrictScalarsEquiv A B K p
  have hmapA : Submodule.map (eDA.restrictScalars A : pA →ₗ[A] p) qA = q1r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨eDA.symm y, hy, ?_⟩
      exact eDA.apply_symm_apply y
  let eRightQ := Submodule.Quotient.equiv qA q1r (eDA.restrictScalars A) hmapA
  have hdimRight2 : Module.finrank F (pA ⧸ qA) = Module.finrank F (p ⧸ q1r) :=
    (eRightQ.restrictScalars F).finrank_eq

  have hfinal : Module.finrank F (pA ⧸ qA) = Module.finrank F (B ⧸ D) :=
    hdimRight2.trans (hdimRight1.trans hefin'.symm) |>.trans hdimLeft.symm
  have hone : ((1 : FractionalIdeal B⁰ K) : Submodule B K) = 1 :=
    FractionalIdeal.coeToSubmodule_one
  have hqA : qA = ((1 : Submodule B K).restrictScalars A).comap pA.subtype := by
    simp only [qA, hone]
  rw [hqA] at hfinal
  convert hfinal using 2; simp only [infinityDifferentInverseA,
    infinityIntegralInDifferentInverse, pA, p, Di, Df, D, B, A]


/-- 非零主理想 `(d) ⊆ A` 的商的 `F`-维数等于 `degY d`。 -/
theorem infinity_finrank_quotient_span_singleton
    (d : InfinityPolynomialRing F K) (_hd : d ≠ 0) :
    Module.finrank F
      (InfinityPolynomialRing F K ⧸ Ideal.span ({d} : Set (InfinityPolynomialRing F K))) =
      degY F K d := by
  let e := infinityPolynomialsAlgEquiv F K
  let p' : Ideal (Polynomial F) := Ideal.span {e.symm d}
  have hmap : Ideal.map e.symm (Ideal.span {d}) = p' := by
    rw [Ideal.map_span, Set.image_singleton]
  let eQ : (InfinityPolynomialRing F K ⧸ Ideal.span {d}) ≃ₐ[F]
      (Polynomial F ⧸ p') :=
    Ideal.quotientEquivAlg (I := Ideal.span {d}) (J := p') e.symm hmap.symm
  rw [LinearEquiv.finrank_eq eQ.toLinearEquiv]
  change Module.finrank F (Polynomial F ⧸ Ideal.span {e.symm d}) = degY F K d
  rw [finrank_quotient_span_eq_natDegree]
  rfl

/-! ## 自由多项式格的行列式次数公式（倒数图） -/

section InfinityLatticeIndex

variable {M : Type*} [AddCommGroup M] [Module (InfinityPolynomialRing F K) M]
  [Module F M] [IsScalarTower F (InfinityPolynomialRing F K) M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι (InfinityPolynomialRing F K) M)
  (c : ι → M) (T : Matrix ι ι (InfinityPolynomialRing F K))

private def infinityLatticeMap : M →ₗ[InfinityPolynomialRing F K] M :=
  Matrix.toLin b b T

private theorem infinityLatticeMap_basis (j : ι) :
    infinityLatticeMap F K b T (b j) = ∑ i, T i j • b i := by
  simp [infinityLatticeMap, Matrix.toLin_self]

private theorem infinityLatticeMap_range_eq_span
    (hT : ∀ j, c j = ∑ i, T i j • b i) :
    LinearMap.range (infinityLatticeMap F K b T) =
      Submodule.span (InfinityPolynomialRing F K) (Set.range c) := by
  have hf : c = fun j => ∑ i, T i j • b i := funext hT
  rw [infinityLatticeMap, ← b.constr_range (S := InfinityPolynomialRing F K) (f := c)]
  congr 1
  apply LinearMap.ext_on b.span_eq
  intro x hx
  obtain ⟨j, rfl⟩ := Set.mem_range.mp hx
  change infinityLatticeMap F K b T (b j) =
    (b.constr (InfinityPolynomialRing F K)) c (b j)
  rw [infinityLatticeMap_basis, Module.Basis.constr_basis, hf]

private theorem infinityLatticeMap_injective (hdet : T.det ≠ 0) :
    Function.Injective (infinityLatticeMap F K b T) := by
  have hv : Function.Injective (Matrix.mulVec T) :=
    Matrix.mulVec_injective_of_det_ne_zero hdet
  intro x y hxy
  have hrepr : T.mulVec (b.repr x) = T.mulVec (b.repr y) := by
    have h := congrArg (fun z => (b.repr z : ι → InfinityPolynomialRing F K)) hxy
    change (b.repr (infinityLatticeMap F K b T x) : ι → InfinityPolynomialRing F K) =
      (b.repr (infinityLatticeMap F K b T y) : ι → InfinityPolynomialRing F K) at h
    rw [infinityLatticeMap, Matrix.repr_toLin, Matrix.repr_toLin] at h
    exact h
  have hrep := hv hrepr
  exact b.ext_elem fun i => congrFun hrep i

private theorem infinityLattice_finrank_eq (hdet : T.det ≠ 0)
    (N : Submodule (InfinityPolynomialRing F K) M)
    (hN : N = LinearMap.range (infinityLatticeMap F K b T)) :
    Module.finrank (InfinityPolynomialRing F K) N =
      Module.finrank (InfinityPolynomialRing F K) M := by
  rw [hN, LinearMap.finrank_range_of_inj (infinityLatticeMap_injective F K b T hdet),
    Module.finrank_eq_card_basis b]

/-- 非零行列式坐标矩阵给出的格商在 `F` 上有限维。
这是 Smith 标准形分解的直接推论，包括行列式次数为 `0` 的情形。 -/
theorem infinity_quotient_finiteDimensional_of_det_ne_zero
    (N : Submodule (InfinityPolynomialRing F K) M)
    (hN : N = Submodule.span (InfinityPolynomialRing F K) (Set.range c))
    (hc : ∀ j, c j = ∑ i, T i j • b i) (hdet : T.det ≠ 0) :
    FiniteDimensional F (M ⧸ N) := by
  have hNrange : N = LinearMap.range (infinityLatticeMap F K b T) := by
    rw [hN, infinityLatticeMap_range_eq_span F K b c T hc]
  have hrank := infinityLattice_finrank_eq F K b T hdet N hNrange
  classical
  let d : ι → InfinityPolynomialRing F K := Submodule.smithNormalFormCoeffs b hrank
  have hd0 : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b hrank
  have hfin (i : ι) : Module.Finite F
      (InfinityPolynomialRing F K ⧸
        Ideal.span ({d i} : Set (InfinityPolynomialRing F K))) := by
    have hbot : Ideal.span ({d i} : Set (InfinityPolynomialRing F K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hd0 i
    exact infinityPolynomialQuotient_finiteDimensional F K hbot
  haveI hfinI (i : ι) := hfin i
  let e := N.quotientEquivDirectSum F b hrank
  have hsum : Module.Finite F (DirectSum ι (fun i =>
      InfinityPolynomialRing F K ⧸ Ideal.span ({Submodule.smithNormalFormCoeffs b hrank i} :
        Set (InfinityPolynomialRing F K)))) := by
    infer_instance
  exact Module.Finite.equiv e.symm

/-- 一般格指数公式：坐标矩阵 `T` 的行列式次数等于 `M/N` 的 `F`-维数。 -/
theorem infinity_finrank_quotient_eq_degY_det
    (N : Submodule (InfinityPolynomialRing F K) M)
    (hN : N = Submodule.span (InfinityPolynomialRing F K) (Set.range c))
    (hc : ∀ j, c j = ∑ i, T i j • b i) (hdet : T.det ≠ 0) :
    Module.finrank F (M ⧸ N) = degY F K T.det := by
  have hNrange : N = LinearMap.range (infinityLatticeMap F K b T) := by
    rw [hN, infinityLatticeMap_range_eq_span F K b c T hc]
  have hrank := infinityLattice_finrank_eq F K b T hdet N hNrange
  classical
  let d : ι → InfinityPolynomialRing F K := Submodule.smithNormalFormCoeffs b hrank
  have hd0 : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b hrank
  have hfin (i : ι) : Module.Finite F
      (InfinityPolynomialRing F K ⧸
        Ideal.span ({d i} : Set (InfinityPolynomialRing F K))) := by
    have hbot : Ideal.span ({d i} : Set (InfinityPolynomialRing F K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hd0 i
    exact infinityPolynomialQuotient_finiteDimensional F K hbot
  haveI hfinI (i : ι) := hfin i
  have hsum := LinearEquiv.finrank_eq
    (N.quotientEquivDirectSum F b hrank)
  rw [Module.finrank_directSum] at hsum
  rw [hsum]
  have hdiag : ∀ i, Module.finrank F
      (InfinityPolynomialRing F K ⧸
        Ideal.span ({Submodule.smithNormalFormCoeffs b hrank i} :
          Set (InfinityPolynomialRing F K))) =
      degY F K (Submodule.smithNormalFormCoeffs b hrank i) := by
    intro i
    exact infinity_finrank_quotient_span_singleton F K _ (hd0 i)
  simp_rw [hdiag]
  have hassoc : Associated T.det (∏ i, d i) := by
    let b' : Module.Basis ι (InfinityPolynomialRing F K) M :=
      Submodule.smithNormalFormTopBasis b hrank
    let ab' : Module.Basis ι (InfinityPolynomialRing F K) N :=
      Submodule.smithNormalFormBotBasis b hrank
    let g : M →ₗ[InfinityPolynomialRing F K] M :=
      infinityLatticeMap F K b' (Matrix.diagonal d)
    have hdetd : (Matrix.diagonal d).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i
    have hginj : Function.Injective g := infinityLatticeMap_injective F K b' (Matrix.diagonal d) hdetd
    have hg_basis (i : ι) : g (b' i) = (ab' i : M) := by
      rw [infinityLatticeMap_basis]
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact (Submodule.smithNormalFormBotBasis_def b hrank i).symm
    have hg_range : LinearMap.range g = N := by
      have hconstr : g = b'.constr (InfinityPolynomialRing F K) (fun i => (ab' i : M)) := by
        apply LinearMap.ext_on b'.span_eq
        intro x hx
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hx
        rw [Module.Basis.constr_basis, hg_basis]
      rw [hconstr, b'.constr_range]
      have hspan : Submodule.span (InfinityPolynomialRing F K)
          (Set.range (fun i => (ab' i : M))) = N := by
        have hmap := congrArg (Submodule.map N.subtype) ab'.span_eq
        rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap
        have hrange : Set.range (N.subtype ∘ ab') =
            Set.range (fun i => (ab' i : M)) := rfl
        rw [hrange] at hmap
        exact hmap
      exact hspan
    have hfinj : Function.Injective (infinityLatticeMap F K b T) :=
      infinityLatticeMap_injective F K b T hdet
    let ef : M ≃ₗ[InfinityPolynomialRing F K] N :=
      (LinearEquiv.ofInjective (infinityLatticeMap F K b T) hfinj).trans
        (LinearEquiv.ofEq _ _ hNrange.symm)
    let eg : M ≃ₗ[InfinityPolynomialRing F K] N :=
      (LinearEquiv.ofInjective g hginj).trans (LinearEquiv.ofEq _ _ hg_range)
    let e : M ≃ₗ[InfinityPolynomialRing F K] M := eg.trans ef.symm
    have hcomp : ∀ x, g x = infinityLatticeMap F K b T (e x) := by
      intro x
      have h := congrArg Subtype.val (ef.apply_symm_apply (eg x))
      exact h.symm
    have hassoc' := LinearMap.associated_det_of_eq_comp e g (infinityLatticeMap F K b T) hcomp
    change Associated (LinearMap.det g) (LinearMap.det (infinityLatticeMap F K b T)) at hassoc'
    have hdetg : LinearMap.det g = ∏ i, d i := by
      change LinearMap.det (Matrix.toLin b' b' (Matrix.diagonal d)) = ∏ i, d i
      rw [LinearMap.det_toLin, Matrix.det_diagonal]
    have hdetf : LinearMap.det (infinityLatticeMap F K b T) = T.det := by
      change LinearMap.det (Matrix.toLin b b T) = T.det
      rw [LinearMap.det_toLin]
    rw [hdetg, hdetf] at hassoc'
    exact hassoc'.symm
  rw [degY_associated F K hassoc, degY_prod F K Finset.univ d (fun i _ => hd0 i)]

end InfinityLatticeIndex

/-! ## 无穷图迹对偶格与任意整基判别式 -/

section InfinityTraceDual

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι (InfinityPolynomialRing F K) (InfinityIntegerRing F K))

/-- `B` 的整基提升为 `k∞=F(Y)` 的基。 -/
noncomputable def infinityIdealFieldBasis :
    Module.Basis ι ↥(infinityChartField F K) K :=
  infinityBasisBase F K ι b

theorem infinityIdealFieldBasis_apply (i : ι) :
    infinityIdealFieldBasis F K ι b i = (b i : K) :=
  infinityBasisBase_apply F K ι b i

/-- 迹对偶 `1ᵛ`，显式使用 `infinityChart_tower`。 -/
noncomputable def infinityIdealTraceDualSubmodule :
    Submodule (InfinityIntegerRing F K) K :=
  @Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
    (InfinityIntegers F K)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (infinityChart_tower F K) inferInstance
    (1 : Submodule (InfinityIntegers F K) K)

/-- 迹对偶格限制为 `A`-子模。 -/
noncomputable def infinityTraceDualA :
    Submodule (InfinityPolynomialRing F K) K :=
  (infinityIdealTraceDualSubmodule F K : Submodule (InfinityIntegerRing F K) K).restrictScalars
    (InfinityPolynomialRing F K)

private theorem infinityTraceDualA_eq_span :
    infinityTraceDualA F K = Submodule.span (InfinityPolynomialRing F K)
      (Set.range (infinityIdealFieldBasis F K ι b).traceDual) := by
  have hone : (1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
      (InfinityPolynomialRing F K) =
      Submodule.span (InfinityPolynomialRing F K)
        (Set.range (fun i => (b i : K))) := by
    have hone' : (1 : Submodule (InfinityIntegerRing F K) K) =
        LinearMap.range (Algebra.linearMap (InfinityIntegerRing F K) K) :=
      Submodule.one_eq_range
    rw [hone']
    have hmap : LinearMap.range
        ((Algebra.linearMap (InfinityIntegerRing F K) K).restrictScalars
          (InfinityPolynomialRing F K)) =
        Submodule.span (InfinityPolynomialRing F K)
          (Set.range (fun i => (b i : K))) := by
      have hbspan : (⊤ : Submodule (InfinityPolynomialRing F K)
          (InfinityIntegerRing F K)) =
          Submodule.span (InfinityPolynomialRing F K) (Set.range b) := b.span_eq.symm
      rw [← Submodule.map_top
        ((Algebra.linearMap (InfinityIntegerRing F K) K).restrictScalars
          (InfinityPolynomialRing F K)),
        hbspan, Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩
    exact hmap
  have hrange : Set.range (fun i => (b i : K)) =
      Set.range (infinityIdealFieldBasis F K ι b) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, infinityIdealFieldBasis_apply F K ι b i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (infinityIdealFieldBasis_apply F K ι b i).symm⟩
  have hb : (1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
      (InfinityPolynomialRing F K) =
      Submodule.span (InfinityPolynomialRing F K)
        (Set.range (infinityIdealFieldBasis F K ι b)) := by
    rw [hone, hrange]
  exact Submodule.traceDual_span_of_basis (InfinityPolynomialRing F K)
    (1 : Submodule (InfinityIntegerRing F K) K)
    (infinityIdealFieldBasis F K ι b) hb

/-- 迹对偶基元素，附带属于 `infinityTraceDualA` 的证明。 -/
private noncomputable def infinityTraceDualElement (j : ι) : infinityTraceDualA F K :=
  ⟨(infinityIdealFieldBasis F K ι b).traceDual j, by
    rw [infinityTraceDualA_eq_span F K ι b]
    exact Submodule.subset_span (Set.mem_range_self j)⟩

private theorem infinityTraceDualElement_val (j : ι) :
    (infinityTraceDualElement F K ι b j : K) =
      (infinityIdealFieldBasis F K ι b).traceDual j := rfl

/-- 迹对偶格的 `A`-基。 -/
noncomputable def infinityTraceDualBasis :
    Module.Basis ι (InfinityPolynomialRing F K) (infinityTraceDualA F K) := by
  apply Basis.mk (v := infinityTraceDualElement F K ι b)
  · have hli : LinearIndependent (InfinityPolynomialRing F K)
        (fun j => (infinityTraceDualElement F K ι b j : K)) :=
      (infinityIdealFieldBasis F K ι b).traceDual.linearIndependent.restrict_scalars'
        (R := InfinityPolynomialRing F K)
    exact LinearIndependent.of_comp (infinityTraceDualA F K).subtype hli
  · have hspan : Submodule.span (InfinityPolynomialRing F K)
        (Set.range (fun j => (infinityTraceDualElement F K ι b j : K))) =
        infinityTraceDualA F K := by
      have hrange : Set.range (fun j => (infinityTraceDualElement F K ι b j : K)) =
          Set.range (infinityIdealFieldBasis F K ι b).traceDual := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j, infinityTraceDualElement_val F K ι b j⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j, (infinityTraceDualElement_val F K ι b j).symm⟩
      rw [hrange, infinityTraceDualA_eq_span F K ι b]
    have ht := (Submodule.span_range_subtype_eq_top_iff (infinityTraceDualA F K)
      (fun j => (infinityTraceDualElement F K ι b j).property)).mpr hspan
    exact top_le_iff.mpr ht

private theorem infinityCoe_b_mem_traceDualA (y : InfinityIntegerRing F K) :
    (y : K) ∈ infinityTraceDualA F K := by
  exact Submodule.one_le_traceDual_one
    (Submodule.mem_one.mpr ⟨y, rfl⟩)

/-- 整元素在迹对偶格中的嵌入。 -/
noncomputable def infinityBInTraceDual (y : InfinityIntegerRing F K) :
    infinityTraceDualA F K :=
  ⟨(y : K), infinityCoe_b_mem_traceDualA F K y⟩

private theorem infinityTraceDualBasis_apply (j : ι) :
    infinityTraceDualBasis F K ι b j = infinityTraceDualElement F K ι b j :=
  Basis.mk_apply _ _ j

/-- `b j` 在迹对偶基下的坐标是迹矩阵第 `j` 行（此处矩阵对称）。 -/
private theorem infinityTraceDualBasis_repr_b_val (j i : ι) :
    (infinityTraceDualBasis F K ι b).repr
        (infinityBInTraceDual F K (b j)) i =
      infinityTraceCoeff F K ι b j i := by
  classical
  let z := infinityBInTraceDual F K (b j)
  let c : ι → InfinityPolynomialRing F K := (infinityTraceDualBasis F K ι b).repr z
  let db := (infinityIdealFieldBasis F K ι b).traceDual
  have hzsum : z = ∑ k, c k • infinityTraceDualBasis F K ι b k :=
    (infinityTraceDualBasis F K ι b).sum_repr z |>.symm
  have hzK : (b j : K) = ∑ k,
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K) (c k) • db k := by
    have h := congrArg Subtype.val hzsum
    calc
      (b j : K) = Subtype.val z := rfl
      _ = Subtype.val (∑ k, c k • infinityTraceDualBasis F K ι b k) := h
      _ = ∑ k, Subtype.val (c k • infinityTraceDualBasis F K ι b k) := by
        exact map_sum (infinityTraceDualA F K).subtype _ Finset.univ
      _ = ∑ k, c k • (infinityTraceDualBasis F K ι b k : K) := by
        exact Finset.sum_congr rfl (fun k _ =>
          Submodule.coe_smul_of_tower (S := InfinityPolynomialRing F K)
            (c k) (infinityTraceDualBasis F K ι b k))
      _ = ∑ k, algebraMap (InfinityPolynomialRing F K)
          ↥(infinityChartField F K) (c k) • db k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [infinityTraceDualBasis_apply, infinityTraceDualElement_val,
          IsScalarTower.algebraMap_smul ↥(infinityChartField F K)]
  have hcoord : db.repr (b j : K) = fun k =>
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K) (c k) := by
    rw [hzK]
    exact Basis.repr_sum_self db (fun k =>
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K) (c k))
  have hK : db.repr (b j : K) i =
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K)
        (infinityTraceCoeff F K ι b j i) := by
    rw [Module.Basis.traceDual_repr_apply]
    rw [show (infinityIdealFieldBasis F K ι b) i = (b i : K) from
      infinityIdealFieldBasis_apply F K ι b i]
    change Algebra.traceForm ↥(infinityChartField F K) K (b j : K) (b i : K) = _
    rw [Algebra.traceForm_apply]
    exact (infinityTraceCoeff_spec F K ι b j i).symm
  have hmap : algebraMap (InfinityPolynomialRing F K)
      ↥(infinityChartField F K) (c i) =
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K)
        (infinityTraceCoeff F K ι b j i) := by
    rw [← congrFun hcoord i, hK]
  exact IsFractionRing.injective (InfinityPolynomialRing F K)
    ↥(infinityChartField F K) hmap

/-- `B` 嵌入迹对偶格后形成的 `A`-子模。 -/
noncomputable def infinityIntegralInTraceDual :
    Submodule (InfinityPolynomialRing F K) (infinityTraceDualA F K) :=
  ((1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
    (InfinityPolynomialRing F K)).comap (infinityTraceDualA F K).subtype

private theorem infinityIntegralInTraceDual_eq_span :
    infinityIntegralInTraceDual F K =
      Submodule.span (InfinityPolynomialRing F K)
        (Set.range (fun j => infinityBInTraceDual F K (b j))) := by
  apply le_antisymm
  · intro z hz
    rw [infinityIntegralInTraceDual, Submodule.mem_comap] at hz
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp hz
    have hzy : z = infinityBInTraceDual F K y := Subtype.coe_injective hy.symm
    rw [hzy]
    have hsum : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
    have hlin : infinityBInTraceDual F K y =
        ∑ j, b.repr y j • infinityBInTraceDual F K (b j) := by
      apply Subtype.coe_injective
      change (infinityTraceDualA F K).subtype (infinityBInTraceDual F K y) =
        (infinityTraceDualA F K).subtype
          (∑ j, b.repr y j • infinityBInTraceDual F K (b j))
      rw [map_sum (infinityTraceDualA F K).subtype _ Finset.univ]
      change (y : K) = ∑ j, (((b.repr y j •
        infinityBInTraceDual F K (b j)) : infinityTraceDualA F K) : K)
      simp_rw [Submodule.coe_smul_of_tower]
      let p : ι → InfinityPolynomialRing F K := fun j => b.repr y j
      calc
        (y : K) = ((∑ j, p j • b j : InfinityIntegerRing F K) : K) := congrArg _ hsum
        _ = ∑ j, algebraMap (InfinityPolynomialRing F K)
            ↥(infinityChartField F K) (p j) • (b j : K) :=
          infinityCoe_sum_expansion F K ι b p
        _ = ∑ j, p j • (b j : K) := by
          exact Finset.sum_congr rfl (fun j _ =>
            IsScalarTower.algebraMap_smul ↥(infinityChartField F K) (p j) (b j : K))
    rw [hlin]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j)))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change infinityBInTraceDual F K (b j) ∈ infinityIntegralInTraceDual F K
    rw [infinityIntegralInTraceDual, Submodule.mem_comap]
    exact Submodule.mem_one.mpr ⟨b j, rfl⟩

/-- **无穷图迹对偶格的格指数**：商维数等于 `degY infinityDiscA`。 -/
theorem infinity_finrank_traceDual_quotient_eq_degY_discA :
    Module.finrank F (infinityTraceDualA F K ⧸ infinityIntegralInTraceDual F K) =
      degY F K (infinityDiscA F K ι b) := by
  classical
  have hc : ∀ j, infinityBInTraceDual F K (b j) =
      ∑ i, infinityTraceCoeff F K ι b j i • infinityTraceDualBasis F K ι b i := by
    intro j
    exact (infinityTraceDualBasis F K ι b).sum_repr
      (infinityBInTraceDual F K (b j)) |>.symm.trans
      (Finset.sum_congr rfl (fun i _ => by
        rw [infinityTraceDualBasis_repr_b_val F K ι b j i]))
  have hdet : (infinityTraceMatrixPoly F K ι b).det ≠ 0 :=
    infinityDiscA_ne_zero F K ι b
  have hmain := infinity_finrank_quotient_eq_degY_det F K
    (b := infinityTraceDualBasis F K ι b)
    (c := fun j => infinityBInTraceDual F K (b j))
    (T := (infinityTraceMatrixPoly F K ι b)ᵀ)
    (N := infinityIntegralInTraceDual F K)
    (hN := infinityIntegralInTraceDual_eq_span F K ι b)
    (hc := by
      intro j
      rw [hc j]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.transpose_apply]
      rfl)
    (hdet := by
      rw [Matrix.det_transpose]
      exact hdet)
  rw [hmain, Matrix.det_transpose]
  rfl

/-- `𝔇∞⁻¹` 与迹对偶格作为 `A`-子模相同。 -/
theorem infinityDifferentInverseA_eq_traceDualA :
    infinityDifferentInverseA F K = infinityTraceDualA F K := by
  let Df : FractionalIdeal (InfinityIntegerRing F K)⁰ K :=
    differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)
  have hD : ((Df⁻¹ : FractionalIdeal (InfinityIntegerRing F K)⁰ K) :
      Submodule (InfinityIntegerRing F K) K) =
      infinityIdealTraceDualSubmodule F K := by
    rw [← infinity_dual_one_eq_differentIdeal_inv F K]
    exact FractionalIdeal.coeToSubmodule_dual_one
      ↥(infinityPolynomials F K) ↥(infinityChartField F K) K (InfinityIntegers F K)
  exact congrArg
    (fun p : Submodule (InfinityIntegerRing F K) K =>
      p.restrictScalars (InfinityPolynomialRing F K)) hD

/-- **`𝔇∞⁻¹/B` 的维数等于 `degY infinityDiscA`**。 -/
theorem infinity_finrank_differentInverse_quotient_eq_degY_discA :
    Module.finrank F
        (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K) =
      degY F K (infinityDiscA F K ι b) := by
  have hDA := infinityDifferentInverseA_eq_traceDualA F K
  let e : infinityDifferentInverseA F K ≃ₗ[InfinityPolynomialRing F K]
      infinityTraceDualA F K := LinearEquiv.ofEq _ _ hDA
  have hmap : Submodule.map (e : infinityDifferentInverseA F K →ₗ[InfinityPolynomialRing F K]
      infinityTraceDualA F K) (infinityIntegralInDifferentInverse F K) =
      infinityIntegralInTraceDual F K := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ((e x : infinityTraceDualA F K) : K) ∈
        (1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
          (InfinityPolynomialRing F K)
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change ((e.symm y : infinityDifferentInverseA F K) : K) ∈
        (1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
          (InfinityPolynomialRing F K)
      exact hy
  let qe := Submodule.Quotient.equiv (infinityIntegralInDifferentInverse F K)
    (infinityIntegralInTraceDual F K) e hmap
  have hfin := (qe.restrictScalars F).finrank_eq
  rw [hfin]
  exact infinity_finrank_traceDual_quotient_eq_degY_discA F K ι b

/-- **分歧理想商的维数等于任意整基判别式的 `degY`**。 -/
theorem infinity_finrank_differentIdeal_quotient_eq_degY_discA :
    Module.finrank F (InfinityIntegerRing F K ⧸
      differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
      degY F K (infinityDiscA F K ι b) :=
  (infinity_finrank_differentInverse_quotient_eq_differentIdeal_quotient F K).symm.trans
    (infinity_finrank_differentInverse_quotient_eq_degY_discA F K ι b)

/-- **无穷图判别式次数桥（整数形式）**：任意整基的 `degY infinityDiscA`
等于无穷远分歧除子的加权次数。 -/
theorem natCast_degY_infinityDiscA_eq_infinityDivisorDegree :
    (degY F K (infinityDiscA F K ι b) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentExponentFinsupp F K) := by
  have hDne := infinityDifferentIdeal_ne_bot' F K
  have hdim := infinity_finrank_quotient_eq_sum_multiplicity F K
    (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) hDne
  have hdisc := infinity_finrank_differentIdeal_quotient_eq_degY_discA F K ι b
  have hfin_eq : infinityIdealMultiplicityFinsupp F K
      (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
      infinityDifferentExponentFinsupp F K := by
    ext Q
    simp [infinityIdealMultiplicityFinsupp_apply,
      infinityDifferentExponentFinsupp_apply, infinityDifferentExponent]
  calc
    (degY F K (infinityDiscA F K ι b) : ℤ) =
        (Module.finrank F (InfinityIntegerRing F K ⧸
          differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) : ℤ) := by
      rw [hdisc]
    _ = (infinityIdealMultiplicityFinsupp F K
          (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))).sum
          (fun Q c => c * (infinityDegree F K Q : ℤ)) := hdim
    _ = infinityDivisorDegree F K (infinityDifferentExponentFinsupp F K) := by
      rw [infinityDivisorDegree, ← hfin_eq]

/-- `toNat` 形式：无穷远分歧除子次数是非负整数，故直接等于 `degY`。 -/
theorem degY_infinityDiscA_eq_infinityDivisorDegree_toNat :
    degY F K (infinityDiscA F K ι b) =
      (infinityDivisorDegree F K (infinityDifferentExponentFinsupp F K)).toNat := by
  rw [← natCast_degY_infinityDiscA_eq_infinityDivisorDegree F K ι b,
    Int.toNat_natCast]

end InfinityTraceDual

end

end FormalDerivative
