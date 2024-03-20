import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

import FormalDerivative.Foundation.UniversalLog

/-!
# 共同分解接口：有限支撑指数与权重延拓

整数与函数域共享的乘法结构：一个交换乘法对象 `M` 通过指数同态
`e : M →* Multiplicative (σ →₀ ℕ)` 分解到不可约因子索引 `σ` 的有限支撑指数，
再由权重 `w : σ → A` 得到对数形式映射
`ℓ(a) = Σ_i v_i(a) • w_i`。

本文件给出通用构造与两个实例：

* 正整数：索引取自然数，指数取 `Nat.factorization`，与既有 `primeExtension` 一致；
* 首一多项式：索引取全部多项式，指数取唯一分解的 `factorization`，
  其支撑是首一不可约多项式。

单位需要单独处理：`NatPos` 的单位只有 `1`；多项式取首一代表元，把非零常数
单位商掉。一般数域元素的唯一分解可能失效，届时需改用理想/除子对象，本文件不涉及。
-/

namespace FormalDerivative

open Polynomial

/-! ## 通用构造 -/

/-- 权重和：`v ↦ Σ_i v_i • w_i`。 -/
noncomputable def weightSum {σ A : Type*} [AddCommMonoid A] (w : σ → A) :
    (σ →₀ ℕ) →+ A where
  toFun v := v.sum fun i e => e • w i
  map_zero' := by simp
  map_add' v₁ v₂ := by
    rw [Finsupp.sum_add_index']
    · intro i
      simp
    · intro i e₁ e₂
      simp [add_smul]

/-- 由指数同态与权重得到的对数形式映射。 -/
noncomputable def factorizationLog {M σ A : Type*} [CommMonoid M] [AddCommMonoid A]
    (e : M →* Multiplicative (σ →₀ ℕ)) (w : σ → A) : LogMap M A :=
  (AddMonoidHom.toMultiplicative (weightSum w)).comp e

/-- 分解对数的展开形式。 -/
theorem factorizationLog_apply {M σ A : Type*} [CommMonoid M] [AddCommMonoid A]
    (e : M →* Multiplicative (σ →₀ ℕ)) (w : σ → A) (a : M) :
    Multiplicative.toAdd (factorizationLog e w a) =
      (Multiplicative.toAdd (e a)).sum (fun i r => r • w i) :=
  rfl

/-! ## 整数实例 -/

/-- 正整数按素因子指数的分解。 -/
noncomputable def natPosFactorization : NatPos →* Multiplicative (ℕ →₀ ℕ) where
  toFun n := Multiplicative.ofAdd n.1.factorization
  map_one' := by
    change Multiplicative.ofAdd (1 : ℕ).factorization = Multiplicative.ofAdd 0
    rw [Nat.factorization_one]
  map_mul' a b := by
    change Multiplicative.ofAdd (a.1 * b.1).factorization =
      Multiplicative.ofAdd (a.1.factorization + b.1.factorization)
    rw [Nat.factorization_mul a.2 b.2]

/-- 整数侧的通用分解对数与既有素数权重延拓一致。 -/
theorem factorizationLog_natPos_eq_primeExtension {A : Type*} [AddCommMonoid A]
    (f : PrimeIndex → A) :
    factorizationLog natPosFactorization (extendPrimeWeight f) = primeExtension f := by
  apply MonoidHom.ext
  intro n
  apply Multiplicative.ext
  rfl

/-! ## 多项式实例 -/

/-- 首一多项式乘法幺半群。 -/
abbrev MonicPolynomial (K : Type*) [Semiring K] : Type _ :=
  { p : Polynomial K // p.Monic }

noncomputable instance monicPolynomialCommMonoid (K : Type*) [CommSemiring K] :
    CommMonoid (MonicPolynomial K) where
  mul p q := ⟨p.1 * q.1, p.2.mul q.2⟩
  one := ⟨1, monic_one⟩
  mul_assoc p q r := Subtype.ext (mul_assoc p.1 q.1 r.1)
  mul_comm p q := Subtype.ext (mul_comm p.1 q.1)
  one_mul p := Subtype.ext (one_mul p.1)
  mul_one p := Subtype.ext (mul_one p.1)

/-- 首一不可约多项式的索引。 -/
abbrev MonicIrreducible (K : Type*) [Semiring K] : Type _ :=
  { P : Polynomial K // P.Monic ∧ Irreducible P }

/-- 首一多项式按不可约因子指数的分解。 -/
noncomputable def monicFactorization (K : Type*) [Field K] [DecidableEq K] :
    MonicPolynomial K →* Multiplicative (Polynomial K →₀ ℕ) where
  toFun p := Multiplicative.ofAdd (factorization p.1)
  map_one' := by
    change Multiplicative.ofAdd (factorization (1 : Polynomial K)) = Multiplicative.ofAdd 0
    rw [factorization_one]
  map_mul' p q := by
    change Multiplicative.ofAdd (factorization (p.1 * q.1)) =
      Multiplicative.ofAdd (factorization p.1 + factorization q.1)
    rw [factorization_mul p.2.ne_zero q.2.ne_zero]

/-- 把首一不可约多项式上的权重延拓到全部多项式：其他位置取零。 -/
noncomputable def extendMonicWeight (K : Type*) [Semiring K] {A : Type*} [Zero A]
    (f : MonicIrreducible K → A) (P : Polynomial K) : A := by
  classical
  exact if h : P.Monic ∧ Irreducible P then f ⟨P, h⟩ else 0

/-- 多项式侧的分解对数。 -/
noncomputable def monicFactorizationLog (K : Type*) [Field K] [DecidableEq K]
    (A : Type*) [AddCommMonoid A] (f : MonicIrreducible K → A) :
    LogMap (MonicPolynomial K) A :=
  factorizationLog (monicFactorization K) (extendMonicWeight K f)

/-- 首一不可约多项式处的权重就是给定权重，对应整数侧 `primeExtension_apply_prime`。 -/
theorem monicFactorizationLog_apply_irreducible (K : Type*) [Field K] [DecidableEq K]
    {A : Type*} [AddCommMonoid A] (f : MonicIrreducible K → A) (P : MonicIrreducible K) :
    Multiplicative.toAdd
        (monicFactorizationLog K A f ⟨P.1, P.2.1⟩) = f P := by
  rw [monicFactorizationLog, factorizationLog_apply]
  change (factorization P.1).sum (fun i r => r • extendMonicWeight K f i) = f P
  have hnorm : normalize P.1 = P.1 := P.2.1.normalize_eq_self
  have hfac : factorization P.1 = Finsupp.single P.1 1 := by
    rw [factorization, UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, hnorm]
    simp
  rw [hfac, Finsupp.sum_single_index (by simp)]
  classical
  simp [extendMonicWeight, P.2]

/-! ## 幂判定的共同乘法部分

若 `a = b ^ k`，则在任何有限支撑指数分解下，`a` 的每个指数都被 `k` 整除。
这条推理只用乘法结构，不需要加法、特征或大小信息；反向命题需要单位与实现性，
按对象单独处理。
-/

/-- 幂的指数整除性：只依赖共同乘法结构。 -/
theorem factorization_pow_dvd {M σ : Type*} [CommMonoid M]
    (e : M →* Multiplicative (σ →₀ ℕ)) {a b : M} {k : ℕ}
    (h : a = b ^ k) (i : σ) :
    k ∣ (Multiplicative.toAdd (e a)) i := by
  rw [h, map_pow, toAdd_pow, Finsupp.smul_apply]
  exact dvd_mul_right k _

/-- 整数侧：幂的素因子指数被幂次整除。 -/
theorem natPos_pow_factorization_dvd {a b : NatPos} {k : ℕ} (h : a = b ^ k) (p : ℕ) :
    k ∣ a.1.factorization p := by
  have hpow := factorization_pow_dvd natPosFactorization (a := a) (b := b) (k := k) h p
  simpa [natPosFactorization] using hpow

/-- 多项式侧：首一多项式幂的不可约因子重数被幂次整除。 -/
theorem monicPolynomial_pow_factorization_dvd {K : Type*} [Field K] [DecidableEq K]
    {P Q : MonicPolynomial K} {k : ℕ} (h : P = Q ^ k) (R : Polynomial K) :
    k ∣ factorization P.1 R := by
  have hpow := factorization_pow_dvd (monicFactorization K) (a := P) (b := Q) (k := k) h R
  simpa [monicFactorization] using hpow

/-! ## 支撑与根基

分解的支撑就是指数非零的位置。整数侧它恰为素因子，多项式侧恰为首一不可约因子，
这正是根基（radical）所需的局部支撑数据。
-/

/-- 共同接口：支撑就是指数非零的位置。 -/
theorem factorization_mem_support_iff {M σ : Type*} [CommMonoid M]
    (e : M →* Multiplicative (σ →₀ ℕ)) (a : M) (i : σ) :
    i ∈ (Multiplicative.toAdd (e a)).support ↔ Multiplicative.toAdd (e a) i ≠ 0 :=
  Finsupp.mem_support_iff

/-- 整数侧：分解支撑恰为素因子。 -/
theorem natPos_mem_support_factorization {a : NatPos} {p : ℕ} :
    p ∈ a.1.factorization.support ↔ p.Prime ∧ p ∣ a.1 := by
  rw [Nat.support_factorization, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, a.2⟩⟩

/-- 多项式侧：分解支撑恰为首一不可约因子。 -/
theorem monicPolynomial_mem_support_factorization {K : Type*} [Field K] [DecidableEq K]
    {P : MonicPolynomial K} {R : Polynomial K} :
    R ∈ (factorization P.1).support ↔ R.Monic ∧ Irreducible R ∧ R ∣ P.1 := by
  rw [support_factorization, Multiset.mem_toFinset,
    UniqueFactorizationMonoid.mem_normalizedFactors_iff' P.2.ne_zero]
  constructor
  · rintro ⟨hirr, hnorm, hdvd⟩
    have hR0 : R ≠ 0 := by
      rintro rfl
      exact P.2.ne_zero (zero_dvd_iff.mp hdvd)
    have hmonic : R.Monic := by
      have h := Polynomial.monic_normalize (R := K) hR0
      rwa [hnorm] at h
    exact ⟨hmonic, hirr, hdvd⟩
  · rintro ⟨hmonic, hirr, hdvd⟩
    exact ⟨hirr, Monic.normalize_eq_self hmonic, hdvd⟩

end FormalDerivative
