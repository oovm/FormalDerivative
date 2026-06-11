import FormalDerivativeElementary.SquarefreePairsExamples
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# 有限域上多项式环的有限商

有限域上的一元多项式环是主理想环。每个非零理想都由一个首一多项式生成，
而首一多项式给出有限维自由商模，因此商环在有限系数域上有限。

本文件只提供具名定理，不注册全局实例，以免与 Dedekind 域的实例搜索形成循环。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain Ideal Polynomial

/-- 对任意有限域 `F`，`F[X]` 的每个非零理想都有有限商环。 -/
theorem polynomial_hasFiniteQuotients (F : Type*) [Field F] [Finite F] :
    Ring.HasFiniteQuotients F[X] := by
  classical
  refine ⟨fun {I} hI => ?_⟩
  obtain ⟨g, hg, rfl⟩ := Polynomial.exists_monic_span I hI
  haveI : Module.Finite F (F[X] ⧸ Ideal.span {g}) := hg.finite_quotient
  exact Module.finite_of_finite F

section F2Example

/-- `F₂[X]` 中的素理想 `(X)`，即题目中的素位 `(T)`。 -/
noncomputable def f2XPrimeIdeal : Ideal (ZMod 2)[X] :=
  Ideal.span {Polynomial.X}

theorem f2XPrimeIdeal_prime : Prime f2XPrimeIdeal := by
  apply Ideal.prime_of_isPrime
  · intro h
    rw [f2XPrimeIdeal] at h
    exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)
  · rw [f2XPrimeIdeal, Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X

/-- 由素元 `X` 得到的 `F₂[X]` 的素位。 -/
noncomputable def f2XSpectrum : HeightOneSpectrum (ZMod 2)[X] :=
  HeightOneSpectrum.ofPrime f2XPrimeIdeal_prime

@[simp]
theorem f2XSpectrum_asIdeal : f2XSpectrum.asIdeal = Ideal.span {Polynomial.X} := rfl

/-- 模 `(X)` 就是在 `0` 处求值，故剩余域为 `F₂`。 -/
noncomputable def f2QuotientXEquivZModTwo :
    (ZMod 2)[X] ⧸ f2XSpectrum.asIdeal ≃+* ZMod 2 := by
  have h : Ideal.span {Polynomial.X} =
      Ideal.span {Polynomial.X - Polynomial.C (0 : ZMod 2)} := by simp
  rw [f2XSpectrum_asIdeal, h]
  exact (Polynomial.quotientSpanXSubCAlgEquiv (0 : ZMod 2)).toRingEquiv

theorem f2NatCard_quotient_X :
    Nat.card ((ZMod 2)[X] ⧸ f2XSpectrum.asIdeal) = 2 :=
  (Nat.card_congr f2QuotientXEquivZModTwo.toEquiv).trans (Nat.card_zmod 2)

/-- 常数多项式 `1` 不可能被 `X²` 整除，因此 `1 ∉ (X)²`。 -/
theorem one_not_mem_f2XSpectrum_sq : (1 : (ZMod 2)[X]) ∉ f2XSpectrum.asIdeal ^ 2 := by
  rw [f2XSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
  have heval := congrArg (Polynomial.eval (0 : ZMod 2)) hk
  simp at heval

/-- `Q = 2`、`h = 1 ∉ (X)²`，所以 E2 局部好类数为 `2² - 2 = 2`。 -/
theorem f2_card_squarefreePairLocal_X_one :
    Nat.card (SquarefreePairLocal f2XSpectrum.asIdeal 1) = 2 := by
  letI : Ring.HasFiniteQuotients (ZMod 2)[X] :=
    polynomial_hasFiniteQuotients (ZMod 2)
  rw [card_squarefreePairLocal_eq, f2NatCard_quotient_X,
    ite_eq_right one_not_mem_f2XSpectrum_sq]
  norm_num

/-- `X ∈ (X)`。 -/
theorem X_mem_f2XSpectrum : Polynomial.X ∈ f2XSpectrum.asIdeal := by
  rw [f2XSpectrum_asIdeal]
  exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩

/-- `X ∉ (X)²`，否则比较一次系数即得 `1=0`。 -/
theorem X_not_mem_f2XSpectrum_sq : Polynomial.X ∉ f2XSpectrum.asIdeal ^ 2 := by
  rw [f2XSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  have hdvd : Polynomial.X ^ 2 ∣ Polynomial.X := Ideal.mem_span_singleton.mp h
  have hcoeff := Polynomial.X_pow_dvd_iff.mp hdvd 1 (by norm_num)
  simp at hcoeff

/-- `X² ∈ (X)²`。 -/
theorem X_sq_mem_f2XSpectrum_sq : Polynomial.X ^ 2 ∈ f2XSpectrum.asIdeal ^ 2 := by
  rw [f2XSpectrum_asIdeal, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩

/-- `h=X∈(X)\(X)²`：坏类不同，好类有 `2` 个。 -/
theorem f2_card_squarefreePairLocal_X :
    Nat.card (SquarefreePairLocal f2XSpectrum.asIdeal Polynomial.X) = 2 := by
  letI : Ring.HasFiniteQuotients (ZMod 2)[X] :=
    polynomial_hasFiniteQuotients (ZMod 2)
  rw [card_squarefreePairLocal_eq_sq_sub_two_of_mem_not_mem_sq
    f2XSpectrum X_mem_f2XSpectrum X_not_mem_f2XSpectrum_sq,
    f2NatCard_quotient_X]
  norm_num

/-- `h=X²∈(X)²`：坏类重合，好类有 `3` 个。 -/
theorem f2_card_squarefreePairLocal_X_sq :
    Nat.card (SquarefreePairLocal f2XSpectrum.asIdeal (Polynomial.X ^ 2)) = 3 := by
  letI : Ring.HasFiniteQuotients (ZMod 2)[X] :=
    polynomial_hasFiniteQuotients (ZMod 2)
  rw [card_squarefreePairLocal_eq_sq_sub_one_of_mem_sq
    f2XSpectrum X_sq_mem_f2XSpectrum_sq, f2NatCard_quotient_X]
  norm_num

end F2Example

end FormalDerivativeElementary
