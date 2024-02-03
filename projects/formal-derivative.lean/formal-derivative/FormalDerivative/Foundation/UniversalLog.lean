import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Nat.Factorization.Basic

import FormalDerivative.Foundation.LogMap
import FormalDerivative.Foundation.PrimeMonoid

/-!
# 万有值域与素数权重的唯一延拓

以素数索引上的整数有限支撑函数作为万有加法群，承载任意素数权重的取值：
`ℓ n = Σ_p v_p(n) • ℓ p`。

两类对象需要区分：定义域指数 `v_p(n)` 取值于非负整数；
万有值域允许负系数，因而是整数有限支撑函数，而非非负指数向量。

本文件同时证明素数权重的万有性质：任意素数取值唯一延拓为 `NatPos` 上的
对数形式映射，且任意对数形式映射都由其在素数上的取值决定。
-/

namespace FormalDerivative

/-- 万有加法群：下标集合 `σ` 上的整数有限支撑函数。 -/
abbrev UniversalValue (σ : Type*) : Type _ := σ →₀ ℤ

/-- 单个素数权重向量：只在 `p` 处取 `w`。 -/
noncomputable def primeWeight {σ : Type*} (p : σ) (w : ℤ) : UniversalValue σ :=
  Finsupp.single p w

/-! ### 素数权重到正整数上的延拓 -/

/-- 把素数索引上的权重延拓到全部自然数：非素数处取零。 -/
noncomputable def extendPrimeWeight {A : Type*} [Zero A] (f : PrimeIndex → A) (p : ℕ) : A :=
  if h : p.Prime then f ⟨p, h⟩ else 0

/-- 素数处延拓值就是原权重。 -/
theorem extendPrimeWeight_of_prime {A : Type*} [Zero A] (f : PrimeIndex → A) {p : ℕ}
    (hp : p.Prime) : extendPrimeWeight f p = f ⟨p, hp⟩ :=
  dite_eq_left hp

/-- 非素数处延拓值为零。 -/
theorem extendPrimeWeight_of_not_prime {A : Type*} [Zero A] (f : PrimeIndex → A) {p : ℕ}
    (hp : ¬ p.Prime) : extendPrimeWeight f p = 0 :=
  dite_eq_right hp

/-- 由素数权重生成的加法取值：`Σ_p v_p(n) • f p`。

非素数下标在素因子分解中的指数为零，因而延拓值不影响结果。 -/
noncomputable def primeExtensionAdd {A : Type*} [AddCommMonoid A] (f : PrimeIndex → A)
    (n : NatPos) : A :=
  n.1.factorization.sum fun p e => e • extendPrimeWeight f p

/-- 素数权重的唯一延拓：正整数上的对数形式映射。 -/
noncomputable def primeExtension {A : Type*} [AddCommMonoid A] (f : PrimeIndex → A) :
    LogMap NatPos A where
  toFun n := Multiplicative.ofAdd (primeExtensionAdd f n)
  map_one' := by
    show Multiplicative.ofAdd (primeExtensionAdd f 1) = Multiplicative.ofAdd 0
    change Multiplicative.ofAdd
      ((1 : ℕ).factorization.sum (fun p e => e • extendPrimeWeight f p)) =
        Multiplicative.ofAdd 0
    rw [Nat.factorization_one]
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd (primeExtensionAdd f (a * b)) =
      Multiplicative.ofAdd (primeExtensionAdd f a) *
        Multiplicative.ofAdd (primeExtensionAdd f b)
    rw [show Multiplicative.ofAdd (primeExtensionAdd f a) *
        Multiplicative.ofAdd (primeExtensionAdd f b) =
        Multiplicative.ofAdd (primeExtensionAdd f a + primeExtensionAdd f b) from rfl]
    congr 1
    rw [primeExtensionAdd, primeExtensionAdd, primeExtensionAdd,
      show (a * b).1 = a.1 * b.1 from rfl, Nat.factorization_mul a.2 b.2,
      Finsupp.sum_add_index']
    · intro p
      simp
    · intro p e₁ e₂
      simp [add_smul]

/-- 延拓在素数上的取值就是给定的权重。 -/
@[simp]
theorem primeExtension_apply_prime {A : Type*} [AddCommMonoid A] (f : PrimeIndex → A)
    (p : PrimeIndex) :
    Multiplicative.toAdd (primeExtension f ⟨p.1, p.2.ne_zero⟩) = f p := by
  show primeExtensionAdd f ⟨p.1, p.2.ne_zero⟩ = f p
  rw [primeExtensionAdd, Nat.Prime.factorization p.2]
  show (Finsupp.single p.1 1).sum (fun q e => e • extendPrimeWeight f q) = f p
  rw [Finsupp.sum_single_index (by simp)]
  simp [extendPrimeWeight_of_prime _ p.2]

/-- 正整数幂的底层自然数是其底数底层自然数的幂。 -/
theorem NatPos.val_pow (a : NatPos) (k : ℕ) :
    ((a ^ k : NatPos) : ℕ) = (a : ℕ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', pow_succ']
      change (a : ℕ) * ((a ^ k : NatPos) : ℕ) = (a : ℕ) * (a : ℕ) ^ k
      rw [ih]

/-- 正整数有限乘积的底层自然数是各因子底层自然数的乘积。 -/
theorem NatPos.val_prod {ι : Type*} (s : Finset ι) (f : ι → NatPos) :
    ((s.prod f : NatPos) : ℕ) = s.prod fun i => (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      change (f a : ℕ) * ((s.prod f : NatPos) : ℕ) =
        (f a : ℕ) * s.prod (fun i => (f i : ℕ))
      rw [ih]

/-- 任意对数形式映射都由其在素数上的取值决定：`ℓ n = Σ_p v_p(n) • ℓ p`。 -/
theorem logMap_eq_sum_prime {A : Type*} [AddCommMonoid A] (ℓ : LogMap NatPos A)
    (n : NatPos) :
    Multiplicative.toAdd (ℓ n) =
      n.1.factorization.sum
        (fun p e => e • extendPrimeWeight
          (fun q => Multiplicative.toAdd (ℓ ⟨q.1, q.2.ne_zero⟩)) p) := by
  classical
  let s := n.1.factorization.support
  have hprime : ∀ p ∈ s, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (by simpa [s, Nat.support_factorization] using hp)
  let g : ℕ → NatPos := fun p =>
    if hp : p ∈ s then (⟨p, (hprime p hp).ne_zero⟩ : NatPos) ^ n.1.factorization p else 1
  have hg_val : ∀ p ∈ s, (g p : ℕ) = p ^ n.1.factorization p := by
    intro p hp
    unfold g
    rw [dite_eq_left hp, NatPos.val_pow]
  have hprod : s.prod g = n := by
    apply Subtype.ext
    rw [NatPos.val_prod]
    rw [Finset.prod_congr rfl hg_val]
    simpa [s, Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self n.2
  calc
    Multiplicative.toAdd (ℓ n) = Multiplicative.toAdd (ℓ (s.prod g)) := by
      rw [hprod]
    _ = ∑ p ∈ s, Multiplicative.toAdd (ℓ (g p)) := by
      rw [map_prod, toAdd_prod]
    _ = n.1.factorization.sum
          (fun p e =>
            e • extendPrimeWeight
              (fun q => Multiplicative.toAdd (ℓ ⟨q.1, q.2.ne_zero⟩)) p) := by
      rw [Finsupp.sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [extendPrimeWeight_of_prime _ (hprime p hp)]
      have hgp : g p = (⟨p, (hprime p hp).ne_zero⟩ : NatPos) ^ n.1.factorization p := by
        unfold g
        rw [dite_eq_left hp]
      rw [hgp, map_pow, toAdd_pow]

/-- 若 `ℓ` 与 `f` 在素数上一致，则 `ℓ n` 的展开与 `f` 的延拓一致。 -/
theorem primeExtensionAdd_congr {A : Type*} [AddCommMonoid A] (f : PrimeIndex → A)
    (ℓ : LogMap NatPos A)
    (h : ∀ p : PrimeIndex, Multiplicative.toAdd (ℓ ⟨p.1, p.2.ne_zero⟩) = f p)
    (n : NatPos) :
    n.1.factorization.sum
        (fun p e => e • extendPrimeWeight
          (fun q => Multiplicative.toAdd (ℓ ⟨q.1, q.2.ne_zero⟩)) p) =
      primeExtensionAdd f n := by
  unfold primeExtensionAdd
  simp only [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  by_cases hpp : p.Prime
  · rw [extendPrimeWeight_of_prime _ hpp, extendPrimeWeight_of_prime _ hpp, h ⟨p, hpp⟩]
  · exact absurd
      (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)) hpp

/-- 素数权重的万有性质：若两个映射在素数上一致，则它们在整个 `NatPos` 上一致。

这条定理同时给出唯一延拓的存在性与唯一性。 -/
theorem primeExtension_unique {A : Type*} [AddCommMonoid A] (f : PrimeIndex → A)
    (ℓ : LogMap NatPos A)
    (h : ∀ p : PrimeIndex, Multiplicative.toAdd (ℓ ⟨p.1, p.2.ne_zero⟩) = f p) :
    ℓ = primeExtension f := by
  apply MonoidHom.ext
  intro n
  apply Multiplicative.ext
  rw [logMap_eq_sum_prime ℓ n]
  change _ = primeExtensionAdd f n
  exact primeExtensionAdd_congr f ℓ h n

end FormalDerivative
