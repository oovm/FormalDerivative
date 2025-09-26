import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import FormalDerivativeSchanuel.ConstantField

/-!
# 正特征下的导子障碍（25 号 · 第 1 步·上）

正特征 `p` 下任意导子杀死 `p` 次幂：`D(x^p) = 0`，故 `K^p ⊆ ker D`。
于是每个 `x ∈ K` 是 `X^p − x^p ∈ (ker D)[X]` 的根，整个域在常数域上代数，
`trdeg (ker D) K = 0`。

这说明微分版 Ax–Schanuel 的超越次数下界在正特征下退化为 `0 ≥ n`，
对任何 `n ≥ 1` 都是空话。按 25 号要求：不把换用高阶算子当作超越性证明；
Hasse 导数的独立信息在 `Positive.Hasse` 单独建立，其超越性应用另有专门化步骤。
-/

namespace FormalDerivative
namespace IsDerivation

/-- 导子的幂法则：`D(x^n) = n · x^(n-1) · D x`。 -/
theorem map_pow {A : Type*} [CommRing A] {D : A → A} (hD : IsDerivation D)
    (x : A) (n : ℕ) : D (x ^ n) = (n : A) * x ^ (n - 1) * D x := by
  induction n with
  | zero => rw [pow_zero, hD.map_one, Nat.cast_zero]; simp
  | succ n ih =>
      rw [pow_succ', hD.map_mul, ih]
      cases n with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hx : x * ((↑m + 1) * x ^ m * D x) = (↑m + 1) * x ^ (m + 1) * D x := by
            simp only [mul_assoc, mul_comm, mul_left_comm, pow_succ]
          rw [hx]
          ring

/-- 特征 `q`（含 `p` 的幂）下导子杀死 `q` 次幂：`D(x^q) = 0`。 -/
theorem pow_eq_zero_of_charP {K : Type*} [Field K] {q : ℕ} [CharP K q] {D : K → K}
    (hD : IsDerivation D) (x : K) : D (x ^ q) = 0 := by
  rw [map_pow hD x q, CharP.cast_eq_zero]; simp

end IsDerivation
end FormalDerivative

namespace FormalDerivativeSchanuel
namespace Positive

open FormalDerivative Polynomial

/-- `K^q ⊆ ker D`：`q` 次幂属于常数子域。 -/
theorem pow_mem_constantSubfield {K : Type*} [Field K] {q : ℕ} [CharP K q]
    (D : K → K) (hD : IsDerivation D) (x : K) : x ^ q ∈ constantSubfield D hD := by
  rw [mem_constantSubfield]
  exact hD.pow_eq_zero_of_charP x

/-- 正特征下每个元素在常数域上代数：`X^p − x^p` 是非零消没多项式。 -/
theorem isAlgebraic_over_constantSubfield {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : 0 < p)
    (D : K → K) (hD : IsDerivation D) (x : K) :
    IsAlgebraic (constantSubfield D hD) x := by
  refine ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, pow_mem_constantSubfield D hD x⟩, ?_, ?_⟩
  · have hmonic : (Polynomial.X ^ p
      - Polynomial.C (⟨x ^ p, pow_mem_constantSubfield D hD x⟩ : constantSubfield D hD)).Monic :=
      Polynomial.monic_X_pow_sub_C _ (Nat.pos_iff_ne_zero.mp hp)
    exact hmonic.ne_zero
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    rfl

/-- 整个域在常数域上代数：`trdeg (ker D) K = 0`。微分 Ax 的下界在此失效。 -/
theorem trdeg_constantSubfield_eq_zero {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : 0 < p)
    (D : K → K) (hD : IsDerivation D) :
    Algebra.trdeg ↥(constantSubfield D hD) K = 0 := by
  rw [trdeg_eq_zero_iff, Algebra.isAlgebraic_def]
  exact fun x => isAlgebraic_over_constantSubfield hp D hD x

end Positive
end FormalDerivativeSchanuel
