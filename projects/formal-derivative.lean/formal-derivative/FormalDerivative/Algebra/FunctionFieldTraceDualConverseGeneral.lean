import FormalDerivative.Algebra.FunctionFieldTraceDualGeneral
import FormalDerivative.Algebra.FunctionFieldTraceIntegralityConverse
import FormalDerivative.Algebra.FunctionFieldMasonClassical

/-!
# 逆向桥：逐位置锐局部界 ⇒ 迹积分性（一般交换环版本与两张图特化）

`FunctionFieldTraceIntegralityConverse` 在有限图上给出逆向桥；本文件把
「逐位置锐局部界 ⇒ 迹积分性」一般化到任意交换环 `A ⊆ B`（`K = Frac A`、
`L = Frac B`、`B` Dedekind 整闭、`L/K` 有限可分），并特化到有限图与倒数图。

一般桥的证明与正向桥 `TraceDual.ord_ge_neg_differentExponent_of_trace_integral`
互逆：

1. `dual 1 = 1ᵛ`，且由 `coeIdeal_differentIdeal` 得 `dual 1 = (𝔇_{B/A})⁻¹`；
2. 对 `y ∈ 𝔇`（写成 `algebraMap b`），用 `ord (x) ≥ −v_P(𝔇)` 与
   `v_P(b) ≥ v_P(𝔇)` 得 `ord (x · b) ≥ 0`；
3. 全局阶非负 ⇒ `x · b` 整，故 `x · 𝔇 ⊆ 1`，即 `x ∈ 𝔇⁻¹ = dual 1`。

两张图的特化分别取 `(A, K, B, L) = (F[X], F⟮X⟯, O_K, K)` 与
`(F[X⁻¹], F(X), O_{K,∞}, K)`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

namespace TraceDual

/-- **逆向桥（一般交换环版本）**：若 `ord x ≥ −v_P(𝔇_{B/A})` 对所有
height-one 位置 `P` 成立，则 `x` 与 `B` 的迹积全落在 `A` 中（即 `x ∈ 1ᵛ`）。 -/
theorem trace_form_integral_of_ord_ge
    {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    (towerAK : IsScalarTower A K L) (towerAB : IsScalarTower A B L)
    [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsIntegrallyClosed A]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
    [IsFractionRing B L]
    (hD0 : (differentIdeal A B : FractionalIdeal B⁰ L) ≠ 0)
    (ord : IsDedekindDomain.HeightOneSpectrum B → L → ℤ)
    (hord_zero : ∀ P, ord P 0 = 0)
    (hord_mul : ∀ P {x y : L}, x ≠ 0 → y ≠ 0 → ord P (x * y) = ord P x + ord P y)
    (hord_algebraMap : ∀ P {b : B}, b ≠ 0 →
      ord P (algebraMap B L b) = (multiplicity P.asIdeal (Ideal.span {b}) : ℤ))
    (hintegral : ∀ {y : L}, (∀ P, 0 ≤ ord P y) → ∃ b : B, algebraMap B L b = y)
    {x : L}
    (hx : ∀ P : IsDedekindDomain.HeightOneSpectrum B,
      ord P x ≥ -(multiplicity P.asIdeal (differentIdeal A B) : ℤ)) :
    ∀ a ∈ (1 : Submodule B L), Algebra.traceForm K L x a ∈ (algebraMap A K).range := by
  classical
  haveI := towerAK
  haveI := towerAB
  -- `dual 1 = (𝔇)⁻¹`
  have hdual_eq : FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) =
      (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ := by
    calc FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)
        = ((FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L))⁻¹)⁻¹ := (inv_inv _).symm
      _ = (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ := by
          rw [← coeIdeal_differentIdeal A K L B]
  have hxdual : x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    rw [hdual_eq, FractionalIdeal.mem_inv_iff hD0]
    intro y hy
    rw [FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨b, hbmem, rfl⟩ := hy
    by_cases hb0 : b = 0
    · rw [hb0, map_zero, mul_zero]
      exact Submodule.zero_mem _
    have hbK : algebraMap B L b ≠ 0 := fun h =>
      hb0 (IsFractionRing.injective B L (by simpa using h))
    refine (FractionalIdeal.mem_one_iff B⁰).mpr ?_
    refine hintegral (y := x * algebraMap B L b) (fun P => ?_)
    rw [hord_mul P hx0 hbK, hord_algebraMap P hb0]
    -- `v_P(𝔇) ≤ v_P(b)`，因为 `b ∈ 𝔇`
    have hmult : (multiplicity P.asIdeal (differentIdeal A B) : ℤ) ≤
        (multiplicity P.asIdeal (Ideal.span {b}) : ℤ) := by
      have hvdvd : P.asIdeal ^ multiplicity P.asIdeal (differentIdeal A B) ∣
          differentIdeal A B := pow_multiplicity_dvd P.asIdeal _
      have hbP : b ∈ P.asIdeal ^ multiplicity P.asIdeal (differentIdeal A B) :=
        (Ideal.dvd_iff_le.mp hvdvd) hbmem
      have hspan : P.asIdeal ^ multiplicity P.asIdeal (differentIdeal A B) ∣
          Ideal.span {b} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hbP)
      have hspan_ne : Ideal.span {b} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb0
      have hfin : FiniteMultiplicity P.asIdeal (Ideal.span {b}) :=
        FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr P.isPrime.ne_top) hspan_ne
      exact Nat.cast_le.mpr (hfin.le_multiplicity_of_pow_dvd hspan)
    have h1 := hx P
    linarith
  have hxsub : x ∈ (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :
      Submodule B L) := FractionalIdeal.mem_coeToSubmodule.mpr hxdual
  rw [FractionalIdeal.coeToSubmodule_dual_one] at hxsub
  exact Submodule.mem_traceDual.mp hxsub

end TraceDual

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 有限图特化 -/

/-- **有限图：逐位置锐局部界 ⇒ 迹积分性**。 -/
theorem trace_integral_of_placeOrder_ge_of_ord (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z : ringOfIntegers F K)
    (hint : ∀ P : FinitePlace F K,
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ)) :
    ∀ b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range := by
  classical
  haveI hTorsion : Module.IsTorsionFree F[X] (ringOfIntegers F K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (ringOfIntegers.algebraMap_injective F K)
  haveI hFinite : Module.Finite F[X] (ringOfIntegers F K) :=
    IsIntegralClosure.finite F[X] F⟮X⟯ K (ringOfIntegers F K)
  have h := TraceDual.trace_form_integral_of_ord_ge
    (A := F[X]) (K := F⟮X⟯) (B := ringOfIntegers F K) (L := K)
    (inferInstance : IsScalarTower F[X] F⟮X⟯ K)
    (inferInstance : IsScalarTower F[X] (ringOfIntegers F K) K)
    (differentIdeal_coe_ne_zero F K)
    (fun P y => placeOrder F K P y)
    (fun P => placeOrder_zero F K P)
    (fun P {x y} hx hy => placeOrder_mul F K P hx hy)
    (fun P {b} hb => placeOrder_algebraMap_eq_multiplicity F K P hb)
    (fun {y} hy =>
      (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers F K)).mp
        (isIntegral_of_forall_placeOrder_nonneg F K hy))
    (x := D (z : K))
    (fun P => hint P)
  intro b
  have hb1 : (b : K) ∈ (1 : Submodule (ringOfIntegers F K) K) :=
    Submodule.mem_one.mpr ⟨b, rfl⟩
  have htr := h (b : K) hb1
  rwa [Algebra.traceForm_apply] at htr

/-! ## 倒数图特化 -/

/-- **无极点 ⇒ 整（倒数图）**：若 `y` 在每个无穷远位置处的阶非负，
则 `y` 落在 `algebraMap O_{K,∞} K` 的像中。 -/
theorem isIntegral_of_forall_infinityOrder_nonneg {y : K}
    (h : ∀ Q : InfinityPlace F K, 0 ≤ infinityOrder F K Q y) :
    ∃ b : InfinityIntegers F K, algebraMap (InfinityIntegers F K) K b = y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, map_zero _⟩
  · simpa only [RingHom.mem_range] using
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K y
        (fun Q => (infinityOrder_nonneg_iff_valuation_le_one F K Q hy).mp (h Q))

/-- **倒数图：逐位置锐无穷远局部界 ⇒ 迹积分性**。 -/
theorem infinity_trace_integral_of_infinityOrder_ge
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z : InfinityIntegers F K)
    (hint : ∀ Q : InfinityPlace F K,
      infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
        -(infinityDifferentExponent F K Q : ℤ)) :
    ∀ b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range := by
  classical
  have h := TraceDual.trace_form_integral_of_ord_ge
    (A := ↥(infinityPolynomials F K)) (K := ↥(infinityChartField F K))
    (B := InfinityIntegers F K) (L := K)
    (infinityChart_tower F K)
    (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr
      (differentIdeal_ne_bot (A := ↥(infinityPolynomials F K))
        (B := InfinityIntegers F K)))
    (fun Q y => infinityOrder F K Q y)
    (fun Q => infinityOrder_zero F K Q)
    (fun Q {x y} hx hy => infinityOrder_mul F K Q hx hy)
    (fun Q {b} hb => infinityOrder_algebraMap_eq_multiplicity F K Q hb)
    (fun {y} hy => isIntegral_of_forall_infinityOrder_nonneg F K hy)
    (x := reciprocalDerivation F K D (z : K))
    (fun Q => hint Q)
  intro b
  have hb1 : (b : K) ∈ (1 : Submodule (InfinityIntegers F K) K) :=
    Submodule.mem_one.mpr ⟨b, rfl⟩
  have htr := h (b : K) hb1
  rwa [Algebra.traceForm_apply] at htr

/-- **经典形式（两图逐位置局部界版本）**：有限图与倒数图的锐局部界 + 典范次数
⇒ `2 − 2g ≤ minDeg(a,b,c) + #S`。 -/
theorem mason_classical_of_local_bounds_both
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint_fin : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (hint_inf : ∀ (z : InfinityIntegers F K) (Q : InfinityPlace F K),
      infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
        -(infinityDifferentExponent F K Q : ℤ))
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (g : ℤ)
    (hdeg : fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_classical_of_trace_integral_both F K D hD hDmap
    (fun z b => trace_integral_of_placeOrder_ge_of_ord F K D hD hDmap z (hint_fin z) b)
    (fun z b => infinity_trace_integral_of_infinityOrder_ge F K D hD hDmap z (hint_inf z) b)
    ha hb hc hab hW hW0 g hdeg

end

end FormalDerivative
