import FormalDerivative.Algebra.FunctionFieldRatFuncMason
import FormalDerivative.Algebra.FunctionFieldWronskianDegree

/-!
# 无穷远位置的唯一性

本文件证明：在 `K = F(X)` 中，`(y)`（`y = X⁻¹`）之上恰有一个无穷远位置，即
`infinityPlace`。证明沿同构 `O_∞ ≅ F[X]` 把 `(y)` 的扩理想送到 `(X)`：
它在 `O_∞` 中是素理想且非零，故在 Dedekind 环中极大；任何覆盖它的素理想都与它相等。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable {F : Type*} [Field F]

/-- `(y)` 的扩理想在同构下的像是 `(X)`。 -/
theorem map_infinityChartX_ideal :
    Ideal.map ((infinityIntegersEquiv F) : InfinityIntegers F (RatFunc F) →+* Polynomial F)
        (Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
          (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)})) =
      Ideal.span {(Polynomial.X : Polynomial F)} := by
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
  congr 1
  rw [show ((infinityIntegersEquiv F) : InfinityIntegers F (RatFunc F) →+* Polynomial F).comp
      (algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)))
      = ((infinityPolynomialsAlgEquiv F (RatFunc F)).symm).toRingHom from by
    apply RingHom.ext
    intro x
    exact infinityIntegersEquiv_algebraMap F x]
  simp [infinityChartX]

/-- `(y)` 的扩理想等于 `infinityPlace` 的素理想。 -/
theorem map_infinityChartX_eq_infinityPlace :
    Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
        (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)}) =
      (infinityPlace F).asIdeal := by
  rw [infinityPlace]
  simp only [RingEquiv.toRingHom_eq_coe]
  have hmap := map_infinityChartX_ideal (F := F)
  have h1 : Ideal.map (((infinityIntegersEquiv F).symm) : Polynomial F →+*
      InfinityIntegers F (RatFunc F))
      (Ideal.map ((infinityIntegersEquiv F) : InfinityIntegers F (RatFunc F) →+* Polynomial F)
        (Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
          (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)}))) =
      Ideal.map (((infinityIntegersEquiv F).symm) : Polynomial F →+*
        InfinityIntegers F (RatFunc F)) (Ideal.span {(Polynomial.X : Polynomial F)}) := by
    rw [hmap]
  rw [Ideal.map_map] at h1
  rw [show (((infinityIntegersEquiv F).symm) : Polynomial F →+*
        InfinityIntegers F (RatFunc F)).comp
        ((infinityIntegersEquiv F) : InfinityIntegers F (RatFunc F) →+* Polynomial F)
        = RingHom.id (InfinityIntegers F (RatFunc F)) from by
      apply RingHom.ext
      intro x
      exact RingEquiv.symm_apply_apply (infinityIntegersEquiv F) x] at h1
  rw [Ideal.map_id] at h1
  rw [h1]
  exact Ideal.map_symm (f := infinityIntegersEquiv F)

/-- 无穷远位置在 `(y)` 之上。 -/
theorem infinityPlace_mem_primesOver :
    (infinityPlace F).asIdeal ∈
      (Ideal.span {infinityChartX F (RatFunc F)}).primesOver (InfinityIntegers F (RatFunc F)) := by
  refine ⟨(infinityPlace F).isPrime, ⟨?_⟩⟩
  have hle : Ideal.span {infinityChartX F (RatFunc F)} ≤
      Ideal.comap (algebraMap ↥(infinityPolynomials F (RatFunc F))
        (InfinityIntegers F (RatFunc F))) (infinityPlace F).asIdeal := by
    rw [← map_infinityChartX_eq_infinityPlace (F := F)]
    exact Ideal.le_comap_map
  have hne : Ideal.comap (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) (infinityPlace F).asIdeal ≠ ⊤ := by
    intro htop
    have h1 : (1 : ↥(infinityPolynomials F (RatFunc F))) ∈
        Ideal.comap (algebraMap ↥(infinityPolynomials F (RatFunc F))
          (InfinityIntegers F (RatFunc F))) (infinityPlace F).asIdeal := by
      rw [htop]; trivial
    rw [Ideal.mem_comap, map_one] at h1
    exact (infinityPlace F).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hmax : (Ideal.span {infinityChartX F (RatFunc F)}).IsMaximal :=
    span_infinityChartX_isMaximal F (RatFunc F)
  exact Ideal.IsMaximal.eq_of_le hmax hne hle

/-- **无穷远位置的唯一性**：`(y)` 之上的任何位置都是 `infinityPlace`。 -/
theorem eq_infinityPlace_of_mem_primesOver {P : InfinityPlace F (RatFunc F)}
    (hP : P.asIdeal ∈
      (Ideal.span {infinityChartX F (RatFunc F)}).primesOver (InfinityIntegers F (RatFunc F))) :
    P = infinityPlace F := by
  have hover : Ideal.span {infinityChartX F (RatFunc F)} =
      Ideal.comap (algebraMap ↥(infinityPolynomials F (RatFunc F))
        (InfinityIntegers F (RatFunc F))) P.asIdeal := hP.2.over
  have hIle : Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)}) ≤ P.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, ← hover]
  have hIprime : (Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)})).IsPrime := by
    rw [map_infinityChartX_eq_infinityPlace (F := F)]
    exact (infinityPlace F).isPrime
  have hIne : Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)}) ≠ ⊥ := by
    rw [map_infinityChartX_eq_infinityPlace (F := F)]
    exact (infinityPlace F).ne_bot
  have hmax : (Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)})).IsMaximal :=
    hIprime.isMaximal hIne
  have heq : P.asIdeal = Ideal.map (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) (Ideal.span {infinityChartX F (RatFunc F)}) :=
    (Ideal.IsMaximal.eq_of_le hmax P.isPrime.ne_top hIle).symm
  refine IsDedekindDomain.HeightOneSpectrum.ext ?_
  rw [heq, map_infinityChartX_eq_infinityPlace (F := F)]

/-- 整数最值的减法平移。 -/
theorem int_max_sub_shift (a b c d : ℤ) :
    max (d - a) (max (d - b) (d - c)) = d - min a (min b c) := by
  simp only [max_def, min_def]
  split_ifs <;> omega

/-- 整数最小值的减法平移。 -/
theorem int_min_sub_shift (a b c d : ℤ) :
    min (d - a) (min (d - b) (d - c)) = d - max a (max b c) := by
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- 无穷远位置处局部下界除子的逐点值。 -/
theorem localBoundDivisor_infinityPlace_value (P : InfinityPlace F (RatFunc F)) {a b c : RatFunc F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hP : P.asIdeal ∈
      (Ideal.span {infinityChartX F (RatFunc F)}).primesOver (InfinityIntegers F (RatFunc F))) :
    localBoundDivisor F (RatFunc F) a b c (Sum.inr P) =
      max (infinityOrder F (RatFunc F) P a)
          (max (infinityOrder F (RatFunc F) P b) (infinityOrder F (RatFunc F) P c)) +
        min (infinityOrder F (RatFunc F) P a)
          (min (infinityOrder F (RatFunc F) P b) (infinityOrder F (RatFunc F) P c)) -
        (if infinityOrder F (RatFunc F) P a = infinityOrder F (RatFunc F) P b ∧
          infinityOrder F (RatFunc F) P b = infinityOrder F (RatFunc F) P c then (0 : ℤ) else 1) := by
  simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply,
    divisorMax_apply, divisorMin_apply, divisorRadical_apply,
    trueDivisorFinsupp_inr, infinityPartFinsupp_apply, if_pos hP,
    infinityPrincipalDivisor_eq_infinityOrder F (RatFunc F) P ha,
    infinityPrincipalDivisor_eq_infinityOrder F (RatFunc F) P hb,
    infinityPrincipalDivisor_eq_infinityOrder F (RatFunc F) P hc,
    divisorSpread_eq_zero_iff]
  ring

/-- Wronskian 在无穷远位置处的阶。 -/
theorem infinityOrder_infinityPlace_masonW {a b c : RatFunc F} (hW : masonWNum a b c ≠ 0) :
    infinityOrder F (RatFunc F) (infinityPlace F) (masonW a b c) =
      -((masonWNum a b c).natDegree : ℤ) + 2 * ((masonD a b c).natDegree : ℤ) := by
  have hD0 : masonD a b c ≠ 0 := masonD_ne_zero a b c
  have hDK : algebraMap (Polynomial F) (RatFunc F) (masonD a b c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hD0
  have hWK : algebraMap (Polynomial F) (RatFunc F) (masonWNum a b c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hW
  have hsq : infinityOrder F (RatFunc F) (infinityPlace F)
      ((algebraMap (Polynomial F) (RatFunc F) (masonD a b c)) ^ 2) =
        2 * (-((masonD a b c).natDegree : ℤ)) := by
    rw [sq, infinityOrder_mul F (RatFunc F) _ hDK hDK,
      infinityOrder_infinityPlace_polynomial F hD0]
    ring
  rw [masonW, div_eq_mul_inv,
    infinityOrder_mul F (RatFunc F) _ hWK (inv_ne_zero (pow_ne_zero 2 hDK)),
    infinityOrder_infinityPlace_polynomial F hW, infinityOrder_inv, hsq]
  ring

/-- **无穷远位置局部界**：`P∞` 处 `E = −2` 的局部不等式。 -/
theorem infinityPlace_localBound {a b c : RatFunc F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b = c) (hW : masonWNum a b c ≠ 0) :
    localBoundDivisor F (RatFunc F) a b c (Sum.inr (infinityPlace F)) ≤
      -2 + trueDivisorFinsupp F (RatFunc F) (masonW a b c) (Sum.inr (infinityPlace F)) := by
  classical
  have hP := infinityPlace_mem_primesOver (F := F)
  have hD0 : masonD a b c ≠ 0 := masonD_ne_zero a b c
  have hA0 : masonA a b c ≠ 0 := by
    intro h0
    apply ha
    rw [masonA_eq a b c, h0, map_zero, zero_div]
  have hW0 : masonW a b c ≠ 0 := masonW_ne_zero hW
  -- 各阶
  have horda : infinityOrder F (RatFunc F) (infinityPlace F) a =
      ((masonD a b c).natDegree : ℤ) - ((masonA a b c).natDegree : ℤ) := by
    conv_lhs => rw [masonA_eq a b c]
    rw [div_eq_mul_inv,
      infinityOrder_mul F (RatFunc F) _
        (algebraMap_ne_zero_of_ne_zero hA0)
        (inv_ne_zero (algebraMap_ne_zero_of_ne_zero hD0)),
      infinityOrder_inv, infinityOrder_infinityPlace_polynomial F hA0,
      infinityOrder_infinityPlace_polynomial F hD0]
    ring
  have hordb : infinityOrder F (RatFunc F) (infinityPlace F) b =
      ((masonD a b c).natDegree : ℤ) - ((masonB a b c).natDegree : ℤ) := by
    conv_lhs => rw [masonB_eq a b c]
    rw [div_eq_mul_inv,
      infinityOrder_mul F (RatFunc F) _
        (algebraMap_ne_zero_of_ne_zero (by
          intro h0; apply hb; rw [masonB_eq a b c, h0, map_zero, zero_div]))
        (inv_ne_zero (algebraMap_ne_zero_of_ne_zero hD0)),
      infinityOrder_inv, infinityOrder_infinityPlace_polynomial F (by
        intro h0; apply hb; rw [masonB_eq a b c, h0, map_zero, zero_div]),
      infinityOrder_infinityPlace_polynomial F hD0]
    ring
  have hordc : infinityOrder F (RatFunc F) (infinityPlace F) c =
      ((masonD a b c).natDegree : ℤ) - ((masonC a b c).natDegree : ℤ) := by
    conv_lhs => rw [masonC_eq a b c]
    rw [div_eq_mul_inv,
      infinityOrder_mul F (RatFunc F) _
        (algebraMap_ne_zero_of_ne_zero (by
          intro h0; apply hc; rw [masonC_eq a b c, h0, map_zero, zero_div]))
        (inv_ne_zero (algebraMap_ne_zero_of_ne_zero hD0)),
      infinityOrder_inv, infinityOrder_infinityPlace_polynomial F (by
        intro h0; apply hc; rw [masonC_eq a b c, h0, map_zero, zero_div]),
      infinityOrder_infinityPlace_polynomial F hD0]
    ring
  -- 右端的无穷远部分
  have hRHS : trueDivisorFinsupp F (RatFunc F) (masonW a b c) (Sum.inr (infinityPlace F)) =
      infinityOrder F (RatFunc F) (infinityPlace F) (masonW a b c) := by
    rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, if_pos hP,
      infinityPrincipalDivisor_eq_infinityOrder F (RatFunc F) (infinityPlace F) hW0]
  -- 次数下界
  have hw1 : ((masonWNum a b c).natDegree : ℤ) + 1 ≤
      max ((masonA a b c).natDegree : ℤ)
          (max ((masonB a b c).natDegree : ℤ) ((masonC a b c).natDegree : ℤ)) +
        min ((masonA a b c).natDegree : ℤ)
          (min ((masonB a b c).natDegree : ℤ) ((masonC a b c).natDegree : ℤ)) := by
    have h := polynomial_wronskian_natDegree_add_one_le
      (A := masonA a b c) (B := masonB a b c) (C := masonC a b c) (masonA_add_masonB h) hW
    have h' : (((masonWNum a b c).natDegree + 1 : ℕ) : ℤ) ≤
        ((max (masonA a b c).natDegree
          (max (masonB a b c).natDegree (masonC a b c).natDegree) +
          min (masonA a b c).natDegree
            (min (masonB a b c).natDegree (masonC a b c).natDegree) : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_max, Nat.cast_max,
      Nat.cast_min, Nat.cast_min] at h'
    exact h'
  have hw2 : ((masonA a b c).natDegree = (masonC a b c).natDegree) →
      ((masonWNum a b c).natDegree : ℤ) + 2 ≤ 2 * ((masonA a b c).natDegree : ℤ) := by
    intro hdeg
    have hWAC : Polynomial.derivative (masonA a b c) * masonC a b c -
        masonA a b c * Polynomial.derivative (masonC a b c) ≠ 0 := by
      rw [wronskian_eq_of_add (masonA_add_masonB h)]
      exact hW
    have hbnd := natDegree_wronskian_add_two_le (A := masonA a b c) (C := masonC a b c) hA0 hdeg hWAC
    rw [wronskian_eq_of_add (masonA_add_masonB h)] at hbnd
    rw [← hdeg] at hbnd
    rw [show ((masonWNum a b c).natDegree : ℤ) =
      ((Polynomial.derivative (masonA a b c) * masonB a b c -
        masonA a b c * Polynomial.derivative (masonB a b c)).natDegree : ℤ) from rfl]
    linarith
  -- 逐点值与各阶
  rw [localBoundDivisor_infinityPlace_value (infinityPlace F) ha hb hc hP]
  simp only [horda, hordb, hordc]
  rw [hRHS, infinityOrder_infinityPlace_masonW hW]
  rw [int_max_sub_shift, int_min_sub_shift]
  -- 整数算术
  by_cases heq : ((masonA a b c).natDegree : ℤ) = ((masonB a b c).natDegree : ℤ) ∧
      ((masonB a b c).natDegree : ℤ) = ((masonC a b c).natDegree : ℤ)
  · obtain ⟨h1, h2⟩ := heq
    have hcond : ((masonD a b c).natDegree : ℤ) - ((masonA a b c).natDegree : ℤ) =
        ((masonD a b c).natDegree : ℤ) - ((masonB a b c).natDegree : ℤ) ∧
        ((masonD a b c).natDegree : ℤ) - ((masonB a b c).natDegree : ℤ) =
        ((masonD a b c).natDegree : ℤ) - ((masonC a b c).natDegree : ℤ) := by
      simp [h1, h2]
    have hdeg : (masonA a b c).natDegree = (masonC a b c).natDegree := by
      exact_mod_cast h1.trans h2
    rw [if_pos hcond, h1, h2]
    simp only [min_self, max_self]
    linarith [hw2 hdeg]
  · have hcond : ¬ (((masonD a b c).natDegree : ℤ) - ((masonA a b c).natDegree : ℤ) =
        ((masonD a b c).natDegree : ℤ) - ((masonB a b c).natDegree : ℤ) ∧
        ((masonD a b c).natDegree : ℤ) - ((masonB a b c).natDegree : ℤ) =
        ((masonD a b c).natDegree : ℤ) - ((masonC a b c).natDegree : ℤ)) := by
      rintro ⟨h1, h2⟩
      exact heq ⟨by linarith, by linarith⟩
    rw [if_neg hcond]
    linarith [hw1]

end

end FormalDerivative


