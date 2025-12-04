import FormalDerivative.Algebra.FunctionFieldInfinityTraceDerivation
import FormalDerivative.Algebra.FunctionFieldInfinityLocalBound
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# 迹对偶 ⇒ 锐局部界：一般交换环版本与倒数图特化（去 conductor 损失：无穷远第二块）

有限图的 `FunctionFieldDifferentTrace` 与一般环上的局部界链已把 `D(B) ⊆ B^∨`
（迹积分性）化为锐局部界。本文件：

1. 给出**一般交换环版本**的桥：在 `A ⊆ B`、`K = Frac A`、`L = Frac B`、
   `B` 为 Dedekind 整闭、`L/K` 有限可分、以及一个满足
   `ord (algebraMap b) = mult_P (b)`、`ord (xy) = ord x + ord y` 的阶函数下，
   迹积分性推出 `ord x ≥ −mult_P(𝔇_{B/A})`；
2. 用**显式钉住塔实例**（`infinityChart_tower` 与
   `IsScalarTower ↥(infinityPolynomials) (InfinityIntegers) K`）特化到倒数图，
   得到 `infinityOrder_reciprocalDerivation_ge_neg_of_trace_integral`：
   倒数图迹积分性 `∀ b ∈ O_{K,∞}, Tr(Δz·b) ∈ F[Y]` ⇒
   `ord_Q(Δ z) ≥ −v_Q(𝔇_∞)`，无 conductor 损失。

一般化是为了绕开无穷远图 `IsScalarTower` 隐式参数与 `infinityChart_tower` 携带的
`Algebra` 实例不一致的问题：在一般版本中塔实例是显式参数，特化时直接传入。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

namespace TraceDual

/-- **迹积分性 ⇒ 锐局部界（一般交换环版本）**。

`ord` 是 `L` 上的阶函数（例如 `placeOrder`、`infinityOrder`），满足
`ord (algebraMap b) = mult_P (b)`、`ord 0 = 0`、乘法可加、非负元素非负阶。
若 `x` 与 `B` 的迹积全在 `A` 中（即 `x ∈ 1ᵛ`），则
`ord x ≥ − mult_P (𝔇_{B/A})`。 -/
theorem ord_ge_neg_differentExponent_of_trace_integral
    {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    (towerAK : IsScalarTower A K L) (towerAB : IsScalarTower A B L)
    [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsIntegrallyClosed A]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
    [IsFractionRing B L]
    (hD0 : (differentIdeal A B : FractionalIdeal B⁰ L) ≠ 0)
    (P : IsDedekindDomain.HeightOneSpectrum B)
    (ord : L → ℤ)
    (hord_zero : ord 0 = 0)
    (hord_mul : ∀ {x y : L}, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y)
    (hord_algebraMap : ∀ {b : B}, b ≠ 0 →
      ord (algebraMap B L b) = (multiplicity P.asIdeal (Ideal.span {b}) : ℤ))
    (hord_nonneg : ∀ {b : B}, b ≠ 0 → 0 ≤ ord (algebraMap B L b))
    {x : L} (hx0 : x ≠ 0)
    (h : ∀ a ∈ (1 : Submodule B L), Algebra.traceForm K L x a ∈ (algebraMap A K).range) :
    ord x ≥ -(multiplicity P.asIdeal (differentIdeal A B) : ℤ) := by
  classical
  haveI := towerAK
  haveI := towerAB
  -- `x ∈ 1ᵛ = dual 1`
  have hxdual_sub : x ∈ (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :
      Submodule B L) := by
    rw [FractionalIdeal.coeToSubmodule_dual_one]
    exact Submodule.mem_traceDual.mpr h
  have hxdual : x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :=
    FractionalIdeal.mem_coeToSubmodule.mp hxdual_sub
  have hdual_eq : FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) =
      (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ := by
    calc FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)
        = ((FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L))⁻¹)⁻¹ := (inv_inv _).symm
      _ = (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ := by
          rw [← coeIdeal_differentIdeal A K L B]
  rw [hdual_eq] at hxdual
  have hmem : ∀ y ∈ (differentIdeal A B : FractionalIdeal B⁰ L),
      x * y ∈ (1 : FractionalIdeal B⁰ L) :=
    (FractionalIdeal.mem_inv_iff hD0).mp hxdual
  -- 精确重数生成元
  have hfin : FiniteMultiplicity P.asIdeal (differentIdeal A B) :=
    FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr P.isPrime.ne_top)
      (fun hbot => hD0 (by rw [hbot]; exact FractionalIdeal.coeIdeal_eq_zero.mpr rfl))
  have hlt : multiplicity P.asIdeal (differentIdeal A B) <
      multiplicity P.asIdeal (differentIdeal A B) + 1 := Nat.lt_succ_self _
  have hnot : ¬ P.asIdeal ^ (multiplicity P.asIdeal (differentIdeal A B) + 1) ∣
      differentIdeal A B :=
    hfin.multiplicity_lt_iff_not_dvd.mp hlt
  have hnotle : ¬ differentIdeal A B ≤
      P.asIdeal ^ (multiplicity P.asIdeal (differentIdeal A B) + 1) := by
    rwa [Ideal.dvd_iff_le] at hnot
  obtain ⟨δ, hδmem, hδnot⟩ := Set.not_subset.mp hnotle
  have hδ0 : δ ≠ 0 := fun hzero => hδnot (hzero ▸ Ideal.zero_mem _)
  have hvdvd : P.asIdeal ^ multiplicity P.asIdeal (differentIdeal A B) ∣
      differentIdeal A B := pow_multiplicity_dvd P.asIdeal _
  have hδP : δ ∈ P.asIdeal ^ multiplicity P.asIdeal (differentIdeal A B) :=
    (Ideal.dvd_iff_le.mp hvdvd) hδmem
  have hpow : P.asIdeal ^ multiplicity P.asIdeal (differentIdeal A B) ∣ Ideal.span {δ} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hδP)
  have hpow' : ¬ P.asIdeal ^ (multiplicity P.asIdeal (differentIdeal A B) + 1) ∣
      Ideal.span {δ} :=
    fun hdiv => hδnot ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdiv))
  have hmult : multiplicity P.asIdeal (Ideal.span {δ}) =
      multiplicity P.asIdeal (differentIdeal A B) :=
    multiplicity_eq_of_dvd_of_not_dvd hpow hpow'
  have hδord : ord (algebraMap B L δ) = (multiplicity P.asIdeal (differentIdeal A B) : ℤ) := by
    rw [hord_algebraMap hδ0, hmult]
  -- `x·δ` 整
  have hδfrac : algebraMap B L δ ∈ (differentIdeal A B : FractionalIdeal B⁰ L) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨δ, hδmem, rfl⟩
  have hprod : x * (algebraMap B L δ) ∈ (1 : FractionalIdeal B⁰ L) := hmem _ hδfrac
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff B⁰).mp hprod
  have hδK : algebraMap B L δ ≠ 0 := fun hh =>
    hδ0 (IsFractionRing.injective B L (by simpa using hh))
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    exact mul_ne_zero hx0 hδK hb.symm
  have hnonneg : 0 ≤ ord (x * algebraMap B L δ) := by
    rw [← hb, hord_algebraMap hb0]
    exact Nat.cast_nonneg _
  rw [hord_mul hx0 hδK, hδord] at hnonneg
  omega

end TraceDual

/-! ## 倒数图特化 -/

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **倒数图：迹积分性 ⇒ 锐无穷远局部界**。 -/
theorem infinityOrder_reciprocalDerivation_ge_neg_of_trace_integral
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z : InfinityIntegers F K)
    (h : ∀ b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    (Q : InfinityPlace F K) :
    infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
      -(infinityDifferentExponent F K Q : ℤ) := by
  classical
  by_cases hz : reciprocalDerivation F K D (z : K) = 0
  · rw [hz, infinityOrder_zero F K Q]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · unfold infinityDifferentExponent
    refine TraceDual.ord_ge_neg_differentExponent_of_trace_integral
      (A := ↥(infinityPolynomials F K)) (K := ↥(infinityChartField F K))
      (B := InfinityIntegers F K) (L := K)
      (infinityChart_tower F K)
      (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot)
      Q (fun x => infinityOrder F K Q x)
      (infinityOrder_zero F K Q) (fun {x y} hx hy => infinityOrder_mul F K Q hx hy)
      (fun {b} hb => by rw [infinityOrder_algebraMap_eq_multiplicity F K Q hb])
      (fun {b} hb => by
        rw [infinityOrder_algebraMap_eq_multiplicity F K Q hb]
        exact Nat.cast_nonneg _)
      hz
      (fun a ha => by
        obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
        rw [Algebra.traceForm_apply]
        exact h b)

end

end FormalDerivative
