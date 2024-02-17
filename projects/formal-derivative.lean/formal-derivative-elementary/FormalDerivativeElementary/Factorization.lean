import FormalDerivative

/-!
# 唯一分解与素数权重延拓

素数上的取值唯一决定正整数上的对数形式映射：
`ℓ n = Σ_p v_p(n) • ℓ p`。

基础算术部分引用 mathlib 既有定理，本模块给出到 `LogMap` 的桥接与万有性质。
-/

namespace FormalDerivativeElementary

open FormalDerivative

/-- 素数权重存在唯一延拓为 `NatPos` 上的对数形式映射。 -/
theorem exists_unique_prime_extension {A : Type*} [AddCommMonoid A]
    (f : PrimeIndex → A) :
    ∃! ℓ : LogMap NatPos A,
      ∀ p : PrimeIndex, Multiplicative.toAdd (ℓ ⟨p.1, p.2.ne_zero⟩) = f p := by
  refine ⟨primeExtension f, primeExtension_apply_prime f, ?_⟩
  intro ℓ hℓ
  exact primeExtension_unique f ℓ hℓ

/-- 两个对数形式映射若在全部素数上一致，则它们相等。 -/
theorem logMap_ext_of_prime {A : Type*} [AddCommMonoid A] (ℓ₁ ℓ₂ : LogMap NatPos A)
    (h : ∀ p : PrimeIndex,
      Multiplicative.toAdd (ℓ₁ ⟨p.1, p.2.ne_zero⟩) =
        Multiplicative.toAdd (ℓ₂ ⟨p.1, p.2.ne_zero⟩)) :
    ℓ₁ = ℓ₂ := by
  let f : PrimeIndex → A := fun p =>
    Multiplicative.toAdd (ℓ₂ ⟨p.1, p.2.ne_zero⟩)
  calc
    ℓ₁ = primeExtension f := primeExtension_unique f ℓ₁ (fun p => h p)
    _ = ℓ₂ := (primeExtension_unique f ℓ₂ (fun p => rfl)).symm

/-- 正整数对数形式映射的展开：`ℓ n = Σ_p v_p(n) • ℓ p`。 -/
theorem logMap_apply_eq_sum {A : Type*} [AddCommMonoid A] (ℓ : LogMap NatPos A)
    (n : NatPos) :
    Multiplicative.toAdd (ℓ n) =
      n.1.factorization.sum
        (fun p e => e • extendPrimeWeight
          (fun q => Multiplicative.toAdd (ℓ ⟨q.1, q.2.ne_zero⟩)) p) :=
  logMap_eq_sum_prime ℓ n

end FormalDerivativeElementary
