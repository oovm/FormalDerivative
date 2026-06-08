import FormalDerivative.Algebra.FunctionFieldRelNormDegree
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Submodule.Map

/-!
# 整数环理想商的常数域维数与相对范数次数

设 `A = F[X]`、`B = ringOfIntegers F K`。本文件证明非零理想 `I ⊆ B` 的商是有限维
`F`-向量空间，并且

`Module.finrank F (B ⧸ I) = h.natDegree`，

其中 `h` 生成 `Ideal.relNorm A I`。证明不使用幂基，也不要求 `F` 有限：

* 对素理想 `P`，取 `a ∈ P^i \ P^(i+1)`，用乘法映射构造
  `P^i / P^(i+1) ≃ₗ[F] B/P`；
* 由第三同构定理与维数秩零定理逐层相加，得到
  `finrank F (B/P^e) = e * finrank F (B/P)`；
* 用 Dedekind 域的中国剩余定理处理互素理想的乘积；
* 最后与 `natDegree_relNorm_eq_sum_multiplicity` 的位置求和公式比较。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- 整数环在 `F[X]` 上有限。 -/
noncomputable local instance functionFieldIdealQuotientIntegersFinite :
    Module.Finite F[X] (ringOfIntegers F K) :=
  IsIntegralClosure.finite F[X] F⟮X⟯ K (ringOfIntegers F K)

/-- `F → F[X] → B` 与已定义的 `F → B` 一致。 -/
local instance functionFieldIdealQuotientPolynomialTower :
    IsScalarTower F F[X] (ringOfIntegers F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

abbrev IdealQuotientRing := ringOfIntegers F K

/-! ## 任意非零理想商的有限维性 -/

/-- 非零理想 `I` 在 `F[X]` 下的收缩非零。 -/
theorem idealUnderPolynomial_ne_bot {I : Ideal (ringOfIntegers F K)} (hI : I ≠ ⊥) :
    I.under F[X] ≠ ⊥ :=
  Ideal.under_ne_bot (A := F[X]) hI

/-- 商 `F[X]/p` 在 `F` 上有限维，只要 `p` 非零。 -/
theorem polynomialQuotient_finiteDimensional {p : Ideal F[X]} (hp : p ≠ ⊥) :
    Module.Finite F (F[X] ⧸ p) := by
  classical
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal p).principal
  have hg0 : g ≠ 0 := by
    intro h0
    apply hp
    rw [hg, h0, Ideal.span_singleton_eq_bot]
  rw [hg]
  exact (AdjoinRoot.powerBasis hg0).finite

/-- 任意非零理想的商都是 `F` 上的有限维向量空间。 -/
theorem idealQuotient_finiteDimensional (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) :
    Module.Finite F (ringOfIntegers F K ⧸ I) := by
  let A := F[X]
  let B := ringOfIntegers F K
  let p : Ideal A := I.under A
  have hp : p ≠ ⊥ := idealUnderPolynomial_ne_bot F K hI
  have hAB : Module.Finite A B := functionFieldIdealQuotientIntegersFinite F K
  have hAIB : Module.Finite A (B ⧸ I) := Module.Finite.quotient A I
  letI : I.LiesOver p := inferInstance
  letI : Algebra (A ⧸ p) (B ⧸ I) := inferInstance
  have hApB : IsScalarTower A (A ⧸ p) (B ⧸ I) := inferInstance
  have hpB : Module.Finite (A ⧸ p) (B ⧸ I) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ I)
  have hFAp : Module.Finite F (A ⧸ p) := polynomialQuotient_finiteDimensional F hp
  have hFApB : IsScalarTower F (A ⧸ p) (B ⧸ I) :=
    Ideal.Quotient.isScalarTower_of_liesOver (R := F) (P := I) (p := p)
  exact Module.Finite.trans (R := F) (A := A ⧸ p) (M := B ⧸ I)

/-! ## 素理想幂的相邻层 -/

section PrimePow

variable {F K}
variable {P : Ideal (ringOfIntegers F K)} [P.IsPrime]

/-- 乘以 `a` 并投影到 `P^(i+1)` 的 `F`-线性映射。 -/
private def primePowMkQ (P : Ideal (ringOfIntegers F K)) (i : ℕ) :
    ringOfIntegers F K →ₗ[F] (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
  (P ^ (i + 1)).mkQ.restrictScalars F

private def primePowLayerMap (a : ringOfIntegers F K) (i : ℕ) :
    ringOfIntegers F K →ₗ[F] (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
  primePowMkQ (P := P) i ∘ₗ LinearMap.mulLeft F a

/-- `P^i` 在 `B/P^(i+1)` 中的 `F`-子模块像。 -/
private def primePowLayerSubmodule (P : Ideal (ringOfIntegers F K)) (i : ℕ) :
    Submodule F (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
  ((P ^ i).restrictScalars F).map (primePowMkQ P i)

private theorem primePowLayerMap_apply (a b : ringOfIntegers F K) (i : ℕ) :
    primePowLayerMap (P := P) a i b = Ideal.Quotient.mk (P ^ (i + 1)) (a * b) :=
  rfl

/-- 上述乘法映射的核恰为 `P`。 -/
private theorem primePowLayerMap_ker (hP : P ≠ ⊥) {i : ℕ} {a : ringOfIntegers F K}
    (ha : a ∈ P ^ i) (ha_not : a ∉ P ^ (i + 1)) :
    LinearMap.ker (primePowLayerMap (P := P) a i) = P.restrictScalars F := by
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
    have hpow : P ^ i * P = P ^ (i + 1) := by
      rw [pow_succ]
    rwa [hpow] at hmul

/-- 上述乘法映射的像恰为 `P^i` 在 `B/P^(i+1)` 中的像。 -/
private theorem primePowLayerMap_range (hP : P ≠ ⊥) {i : ℕ} {a : ringOfIntegers F K}
    (ha : a ∈ P ^ i) (ha_not : a ∉ P ^ (i + 1)) :
    LinearMap.range (primePowLayerMap (P := P) a i) =
      primePowLayerSubmodule P i := by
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

/-- 素理想幂的相邻层与剩余域 `B/P` 作为 `F`-向量空间同构：
`P^i / P^(i+1) ≃ₗ[F] B/P`（以 `P^i` 在 `B/P^(i+1)` 中的像实现）。 -/
def primePowLayerLinearEquiv (hP : P ≠ ⊥) {i : ℕ} {a : ringOfIntegers F K}
    (ha : a ∈ P ^ i) (ha_not : a ∉ P ^ (i + 1)) :
    (ringOfIntegers F K ⧸ P) ≃ₗ[F] primePowLayerSubmodule P i := by
  let φ := primePowLayerMap (P := P) a i
  let P_F : Submodule F (ringOfIntegers F K) := P.restrictScalars F
  have hker : LinearMap.ker φ = P_F := primePowLayerMap_ker hP ha ha_not
  have hrange : LinearMap.range φ = primePowLayerSubmodule P i :=
    primePowLayerMap_range hP ha ha_not
  have e : (ringOfIntegers F K ⧸ P_F) ≃ₗ[F] φ.range :=
    (Submodule.quotEquivOfEq P_F φ.ker hker.symm).trans φ.quotKerEquivRange
  exact e.trans (LinearEquiv.ofEq φ.range (primePowLayerSubmodule P i) hrange)

end PrimePow

/-- 素理想幂商的有限维性。 -/
theorem idealQuotient_primePow_finiteDimensional
    (P : Ideal (ringOfIntegers F K)) [P.IsPrime] (hP : P ≠ ⊥) (e : ℕ) :
    Module.Finite F (ringOfIntegers F K ⧸ P ^ e) := by
  induction e with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Module.Finite.of_surjective (0 : F →ₗ[F] (ringOfIntegers F K ⧸ ⊤))
        (fun x => ⟨0, Subsingleton.elim _ _⟩)
  | succ i ih =>
      haveI : Module.Finite F (ringOfIntegers F K ⧸ P) :=
        idealQuotient_finiteDimensional F K P hP
      have hlt : P ^ (i + 1) < P ^ i := Ideal.pow_succ_lt_pow hP i
      obtain ⟨a, ha, ha_not⟩ := IsConcreteLE.exists_of_lt hlt
      let N : Submodule F (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
        primePowLayerSubmodule P i
      have hlayer : Module.Finite F N :=
        Module.Finite.equiv (primePowLayerLinearEquiv hP ha ha_not)
      let N_B : Submodule (ringOfIntegers F K) (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
        Submodule.map (P ^ (i + 1)).mkQ (P ^ i : Submodule (ringOfIntegers F K) (ringOfIntegers F K))
      have hN : N_B.restrictScalars F = N := rfl
      let eThirdB : ((ringOfIntegers F K ⧸ P ^ (i + 1)) ⧸ N_B) ≃ₗ[ringOfIntegers F K]
          (ringOfIntegers F K ⧸ P ^ i) :=
        Submodule.quotientQuotientEquivQuotient (P ^ (i + 1)) (P ^ i) hlt.le
      let eThird : ((ringOfIntegers F K ⧸ P ^ (i + 1)) ⧸ N) ≃ₗ[F]
          (ringOfIntegers F K ⧸ P ^ i) := by
        rw [← hN]
        exact eThirdB.restrictScalars F
      have hquot : Module.Finite F ((ringOfIntegers F K ⧸ P ^ (i + 1)) ⧸ N) :=
        Module.Finite.equiv eThird.symm
      exact Module.Finite.of_submodule_quotient N

/-- **素理想幂公式**：`finrank F (B/P^e) = e * finrank F (B/P)`。 -/
theorem finrank_quotient_primePow
    (P : Ideal (ringOfIntegers F K)) [P.IsPrime] (hP : P ≠ ⊥) (e : ℕ) :
    Module.finrank F (ringOfIntegers F K ⧸ P ^ e) =
      e * Module.finrank F (ringOfIntegers F K ⧸ P) := by
  have hPfin : Module.Finite F (ringOfIntegers F K ⧸ P) :=
    idealQuotient_finiteDimensional F K P hP
  induction e with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      simp only [Nat.zero_mul]
      exact @Module.finrank_zero_of_subsingleton F (ringOfIntegers F K ⧸ (⊤ : Ideal _)) _ _ _ _
        (Ideal.Quotient.subsingleton_iff.mpr rfl)
  | succ i ih =>
      have hfinSucc : Module.Finite F (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
        idealQuotient_primePow_finiteDimensional F K P hP (i + 1)
      have hfinI : Module.Finite F (ringOfIntegers F K ⧸ P ^ i) :=
        idealQuotient_primePow_finiteDimensional F K P hP i
      letI := hfinSucc
      letI := hfinI
      have hlt : P ^ (i + 1) < P ^ i := Ideal.pow_succ_lt_pow hP i
      obtain ⟨a, ha, ha_not⟩ := IsConcreteLE.exists_of_lt hlt
      let N : Submodule F (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
        primePowLayerSubmodule P i
      let eLayer : (ringOfIntegers F K ⧸ P) ≃ₗ[F] N :=
        primePowLayerLinearEquiv hP ha ha_not
      have hNrank : Module.finrank F N = Module.finrank F (ringOfIntegers F K ⧸ P) :=
        LinearEquiv.finrank_eq eLayer.symm
      let N_B : Submodule (ringOfIntegers F K) (ringOfIntegers F K ⧸ P ^ (i + 1)) :=
        Submodule.map (P ^ (i + 1)).mkQ (P ^ i : Submodule (ringOfIntegers F K) (ringOfIntegers F K))
      have hN : N_B.restrictScalars F = N := rfl
      let eThirdB : ((ringOfIntegers F K ⧸ P ^ (i + 1)) ⧸ N_B) ≃ₗ[ringOfIntegers F K]
          (ringOfIntegers F K ⧸ P ^ i) :=
        Submodule.quotientQuotientEquivQuotient (P ^ (i + 1)) (P ^ i) hlt.le
      let eThird : ((ringOfIntegers F K ⧸ P ^ (i + 1)) ⧸ N) ≃ₗ[F]
          (ringOfIntegers F K ⧸ P ^ i) := by
        rw [← hN]
        exact eThirdB.restrictScalars F
      have hThirdRank : Module.finrank F
          ((ringOfIntegers F K ⧸ P ^ (i + 1)) ⧸ N) =
          Module.finrank F (ringOfIntegers F K ⧸ P ^ i) :=
        LinearEquiv.finrank_eq eThird
      have hrank := N.finrank_quotient_add_finrank
      rw [hThirdRank, hNrank] at hrank
      rw [Nat.succ_mul]
      omega

/-! ## 互素理想与 CRT -/

/-- 在交换环的理想幺半群中，`IsRelPrime` 推出理想互素（极大理想包含论证）。 -/
theorem ideal_isCoprime_of_isRelPrime {B : Type*} [CommRing B] [IsDedekindDomain B]
    {I J : Ideal B} (h : IsRelPrime I J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hsup
  obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal (I ⊔ J) hsup
  have hIM : M ∣ I := (Ideal.dvd_iff_le (I := M) (J := I)).mpr
    (le_trans le_sup_left hMle)
  have hJM : M ∣ J := (Ideal.dvd_iff_le (I := M) (J := J)).mpr
    (le_trans le_sup_right hMle)
  exact hMmax.ne_top (Ideal.isUnit_iff.mp (h hIM hJM))

/-- 互素理想乘积的商维数等于两个商维数之和。 -/
theorem finrank_quotient_mul_of_isCoprime
    {I J : Ideal (ringOfIntegers F K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : IsCoprime I J) :
    Module.finrank F (ringOfIntegers F K ⧸ (I * J)) =
      Module.finrank F (ringOfIntegers F K ⧸ I) +
        Module.finrank F (ringOfIntegers F K ⧸ J) := by
  haveI := idealQuotient_finiteDimensional F K I hI
  haveI := idealQuotient_finiteDimensional F K J hJ
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  haveI := idealQuotient_finiteDimensional F K (I * J) hIJ
  let eRing := Ideal.quotientMulEquivQuotientProd I J hcop
  let eAlg : (ringOfIntegers F K ⧸ (I * J)) ≃ₐ[F]
      ((ringOfIntegers F K ⧸ I) × (ringOfIntegers F K ⧸ J)) :=
    AlgEquiv.ofRingEquiv (f := eRing) fun r => by
      change eRing (Ideal.Quotient.mk (I * J) (algebraMap F (ringOfIntegers F K) r)) =
        (algebraMap F (ringOfIntegers F K ⧸ I) r,
          algebraMap F (ringOfIntegers F K ⧸ J) r)
      rfl
  rw [LinearEquiv.finrank_eq eAlg.toLinearEquiv, Module.finrank_prod]

/-! ## 任意非零理想的局部长度求和 -/

/-- 两个互不相同的非零素理想的幂互素。 -/
theorem ideal_isCoprime_pow_of_ne {P Q : Ideal (ringOfIntegers F K)}
    (hP : Prime P) (hQ : Prime Q) (hne : P ≠ Q) (i j : ℕ) :
    IsCoprime (P ^ i) (Q ^ j) := by
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hP.ne_zero
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQprime hQ.ne_zero
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top
    (Ideal.IsMaximal.coprime_of_ne hPmax hQmax hne))

/-- 素理想幂的重数支撑只有对应位置。 -/
private theorem multiplicity_primePow_eq_zero_of_ne
    {P Q : Ideal (ringOfIntegers F K)} (hP : Prime P) (hQ : Prime Q)
    (hne : P ≠ Q) (e : ℕ) : multiplicity Q (P ^ e) = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro hdvd
  have hPQdvd : Q ∣ P := hQ.dvd_of_dvd_pow hdvd
  have hPQ : P ≤ Q := Ideal.le_of_dvd hPQdvd
  have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  exact hne ((Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hP) hP.ne_zero).eq_of_le
    hQprime.ne_top hPQ)

/-- 素理想幂的局部长度公式：
`(finrank F (B/P^e) : ℤ) = ∑_Q v_Q(P^e) · placeDegree Q`。 -/
theorem finrank_quotient_primePow_eq_sum_multiplicity
    {P : Ideal (ringOfIntegers F K)} (hP : Prime P) (e : ℕ) :
    (Module.finrank F (ringOfIntegers F K ⧸ P ^ e) : ℤ) =
      (idealMultiplicityFinsupp F K (P ^ e)).sum
        (fun Q c => c * (placeDegree F K Q : ℤ)) := by
  classical
  have hPne : P ≠ ⊥ := hP.ne_zero
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hPne
  let P0 : FinitePlace F K := ⟨P, hPprime, hPne⟩
  rw [finrank_quotient_primePow F K P hPne e]
  have hmultP : multiplicity P (P ^ e) = e := by
    rw [multiplicity_pow hP]
    have hfin : FiniteMultiplicity P P := FiniteMultiplicity.of_prime_left hP hPne
    rw [multiplicity_self hfin, mul_one]
  have hsupp : ∀ Q : FinitePlace F K, Q ≠ P0 → multiplicity Q.asIdeal (P ^ e) = 0 := by
    intro Q hQ
    exact multiplicity_primePow_eq_zero_of_ne F K (P := P) (Q := Q.asIdeal) hP
      (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime)
      (fun heq => hQ (IsDedekindDomain.HeightOneSpectrum.ext heq.symm)) e
  have hfin_eq : idealMultiplicityFinsupp F K (P ^ e) =
      Finsupp.single P0 (e : ℤ) := by
    ext Q
    rw [idealMultiplicityFinsupp_apply]
    by_cases hQ : Q = P0
    · subst Q
      rw [Finsupp.single_eq_same, hmultP]
    · rw [Finsupp.single_eq_of_ne hQ, hsupp Q hQ, Nat.cast_zero]
  rw [hfin_eq, Finsupp.sum_single_index (by simp)]
  simp [P0, placeDegree]

/-! ## 一般非零理想 -/

/-- **一般理想的商维数局部长度公式**：
`(finrank F (B/I) : ℤ) = ∑_P v_P(I) · placeDegree P`。 -/
theorem finrank_quotient_eq_sum_multiplicity
    (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) :
    (Module.finrank F (ringOfIntegers F K ⧸ I) : ℤ) =
      (idealMultiplicityFinsupp F K I).sum
        (fun P c => c * (placeDegree F K P : ℤ)) := by
  classical
  let Q : Ideal (ringOfIntegers F K) → Prop := fun J => J ≠ ⊥ →
    (Module.finrank F (ringOfIntegers F K ⧸ J) : ℤ) =
      (idealMultiplicityFinsupp F K J).sum
        (fun P c => c * (placeDegree F K P : ℤ))
  have h0 : Q ⊥ := fun h => absurd rfl h
  have h1 : ∀ {x : Ideal (ringOfIntegers F K)}, IsUnit x → Q x := by
    intro x hx hx_ne
    have hx_top : x = (⊤ : Ideal (ringOfIntegers F K)) := Ideal.isUnit_iff.mp hx
    subst x
    have hzero : Module.finrank F
        (ringOfIntegers F K ⧸ (⊤ : Ideal (ringOfIntegers F K))) = 0 := by
      exact @Module.finrank_zero_of_subsingleton F
        (ringOfIntegers F K ⧸ (⊤ : Ideal (ringOfIntegers F K))) _ _ _ _
        (Ideal.Quotient.subsingleton_iff.mpr rfl)
    rw [hzero]
    simp
  have hpr : ∀ {p : Ideal (ringOfIntegers F K)} (e : ℕ), Prime p → Q (p ^ e) := by
    intro p e hp _
    exact finrank_quotient_primePow_eq_sum_multiplicity F K hp e
  have hcp : ∀ {x y : Ideal (ringOfIntegers F K)}, IsRelPrime x y → Q x → Q y → Q (x * y) := by
    intro x y hrel hx hy hxy
    have hx_ne : x ≠ ⊥ := by
      rintro rfl
      exact hxy (by simp)
    have hy_ne : y ≠ ⊥ := by
      rintro rfl
      exact hxy (by simp)
    have hcop : IsCoprime x y := ideal_isCoprime_of_isRelPrime hrel
    have hdim := finrank_quotient_mul_of_isCoprime F K hx_ne hy_ne hcop
    have hsum : (idealMultiplicityFinsupp F K (x * y)).sum
        (fun P c => c * (placeDegree F K P : ℤ)) =
        (idealMultiplicityFinsupp F K x).sum (fun P c => c * (placeDegree F K P : ℤ)) +
        (idealMultiplicityFinsupp F K y).sum
          (fun P c => c * (placeDegree F K P : ℤ)) := by
      rw [idealMultiplicityFinsupp_mul F K x y hx_ne hy_ne, Finsupp.sum_add_index']
      · intro P
        simp
      · intro P a b
        ring
    rw [hdim, Nat.cast_add, hx hx_ne, hy hy_ne, hsum]
  exact UniqueFactorizationMonoid.induction_on_coprime I h0 h1 hpr hcp hI

/-- **商维数等于相对范数生成元的次数**：对任意非零理想 `I` 及 `relNorm I` 的任一生成元
`h`，有 `Module.finrank F (B/I) = h.natDegree`。 -/
theorem finrank_quotient_eq_natDegree_relNorm
    (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) (h : F[X])
    (hgen : Ideal.relNorm F[X] I = Ideal.span {h}) :
    Module.finrank F (ringOfIntegers F K ⧸ I) = h.natDegree := by
  have hdim := finrank_quotient_eq_sum_multiplicity F K I hI
  have hnorm := natDegree_relNorm_eq_sum_multiplicity F K I hI h hgen
  exact Nat.cast_inj.mp (hdim.trans hnorm.symm)

/-- 任意非零理想的相对范数都有非零生成元，且其多项式次数就是商的 `F`-维数。 -/
theorem exists_natDegree_relNorm_eq_finrank_quotient
    (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) :
    ∃ h : F[X], h ≠ 0 ∧ Ideal.relNorm F[X] I = Ideal.span {h} ∧
      Module.finrank F (ringOfIntegers F K ⧸ I) = h.natDegree := by
  classical
  obtain ⟨h, hgen⟩ := (IsPrincipalIdealRing.principal (Ideal.relNorm F[X] I)).principal
  have hrel_ne : Ideal.relNorm F[X] I ≠ ⊥ := by
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact hI
  have hh0 : h ≠ 0 := by
    intro h0
    apply hrel_ne
    rw [hgen, h0, Ideal.span_singleton_eq_bot]
  exact ⟨h, hh0, hgen, finrank_quotient_eq_natDegree_relNorm F K I hI h hgen⟩

/-- 分歧理想的商维数等于其相对范数生成元的次数。 -/
theorem finrank_differentIdeal_quotient_eq_natDegree_relNorm (h : F[X])
    (hgen : Ideal.relNorm F[X]
      (differentIdeal F[X] (ringOfIntegers F K)) = Ideal.span {h}) :
    Module.finrank F
        (ringOfIntegers F K ⧸ differentIdeal F[X] (ringOfIntegers F K)) =
      h.natDegree :=
  finrank_quotient_eq_natDegree_relNorm F K _ (differentIdeal_ne_bot' F K) h hgen

/-- 分歧理想的商维数等于分歧除子的次数（作为自然数）。 -/
theorem finrank_differentIdeal_quotient_eq_fullDivisorDegree :
    (Module.finrank F
      (ringOfIntegers F K ⧸ differentIdeal F[X] (ringOfIntegers F K)) : ℤ) =
      fullDivisorDegree F K (differentDivisor F K) := by
  have hfin_eq : idealMultiplicityFinsupp F K
      (differentIdeal F[X] (ringOfIntegers F K)) = differentExponentFinsupp F K := by
    ext P
    simp [idealMultiplicityFinsupp_apply, differentExponentFinsupp_apply, differentExponent]
  rw [finrank_quotient_eq_sum_multiplicity F K _ (differentIdeal_ne_bot' F K),
    fullDivisorDegree_differentDivisor_eq, ← hfin_eq]

/-- 分歧理想的商维数由 `relNorm` 的任一生成元实现；同时等于分歧除子次数。 -/
theorem exists_finrank_differentIdeal_quotient_eq_natDegree_relNorm :
    ∃ h : F[X], h ≠ 0 ∧
      Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K)) = Ideal.span {h} ∧
      Module.finrank F
          (ringOfIntegers F K ⧸ differentIdeal F[X] (ringOfIntegers F K)) =
        h.natDegree := by
  obtain ⟨h, hh0, hgen, hdeg⟩ := exists_natDegree_relNorm_differentIdeal F K
  exact ⟨h, hh0, hgen,
    finrank_differentIdeal_quotient_eq_natDegree_relNorm F K h hgen⟩

end

end FormalDerivative
