/-
Copyright (c) 2026 Goldbach formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 窗口同余环上的乘法特征

令 $R_r=\mathbb F_3[T]/(T^r)$。本模块提供：

* `GoldbachWindow.windowRing r` 的 `Fintype` 实例与基数 $3^r$；
* 有限交换幺半群上乘法特征的一般正交性
  $\sum_\chi \chi(u^{-1})\chi(b)=\varphi(R_r)\,[u=b]$。

这里不预设任何函数域 $L$-函数界；这些只是后面写出
$F=T^n$ 的相邻次数配对恒等式所需的代数账本。
-/

noncomputable section

namespace GoldbachWindow

open Polynomial

/-- 窗口同余环 $\mathbb F_3[T]/(T^r)$。 -/
abbrev windowRing (r : ℕ) : Type _ :=
  AdjoinRoot ((X : (ZMod 3)[X]) ^ r)

instance windowRingModuleFinite (r : ℕ) : Module.Finite (ZMod 3) (windowRing r) := by
  have hm : ((X : (ZMod 3)[X]) ^ r).Monic := monic_X_pow r
  exact (AdjoinRoot.isAdjoinRootMonic _ hm).finite

instance windowRingFinite (r : ℕ) : Finite (windowRing r) :=
  Module.finite_of_finite (ZMod 3)

instance windowRingFintype (r : ℕ) : Fintype (windowRing r) :=
  Fintype.ofFinite _

/-- $|R_r|=3^r$。 -/
theorem card_windowRing (r : ℕ) :
    Fintype.card (windowRing r) = 3 ^ r := by
  have hfin : Module.finrank (ZMod 3) (windowRing r) = r := by
    have hm : ((X : (ZMod 3)[X]) ^ r).Monic := monic_X_pow r
    have h := finrank_quotient_span_eq_natDegree' (R := ZMod 3)
      (f := (X : (ZMod 3)[X]) ^ r) hm
    rw [natDegree_X_pow] at h
    exact h
  rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, hfin]

section Orthogonality

variable {M : Type*} [CommMonoidWithZero M] [Fintype M] [DecidableEq M]
  [HasEnoughRootsOfUnity ℂ (Monoid.exponent Mˣ)]

instance mulCharWindowFintype (M : Type*) [CommMonoidWithZero M] [Finite M] :
    Fintype (MulChar M ℂ) := Fintype.ofFinite _

/-- 非平凡特征在所有元素上的和为零（有限幺半群版本）。 -/
theorem sum_mulChar_eq_zero {a : M} (ha : a ≠ 1) :
    ∑ χ : MulChar M ℂ, χ a = 0 := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity M ℂ ha
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

/-- 全部特征在 $1$ 上的和等于单位群的阶。 -/
theorem sum_mulChar_one :
    ∑ χ : MulChar M ℂ, χ 1 = (Fintype.card Mˣ : ℂ) := by
  simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card]
  have h := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity M ℂ
  rw [← Nat.card_eq_fintype_card]
  exact_mod_cast h

/-- **乘法特征正交性**：对单位 $U$，
$\sum_\chi\chi(U^{-1})\chi(b)$ 在 $b=U$ 时为 $\varphi$，否则为 $0$。 -/
theorem sum_mulChar_inv_unit_mul_eq (U : Mˣ) (b : M) :
    ∑ χ : MulChar M ℂ, χ ((U⁻¹ : Mˣ) : M) * χ b =
      if b = (U : M) then (Fintype.card Mˣ : ℂ) else 0 := by
  classical
  have hmul : ∀ χ : MulChar M ℂ, χ ((U⁻¹ : Mˣ) : M) * χ b =
      χ (((U⁻¹ : Mˣ) : M) * b) := by
    intro χ
    exact (map_mul χ _ _).symm
  simp_rw [hmul]
  by_cases h : b = (U : M)
  · subst b
    have hone : ((U⁻¹ : Mˣ) : M) * (U : M) = 1 := Units.inv_mul U
    rw [ite_eq_left rfl]
    simp_rw [hone]
    exact sum_mulChar_one
  · rw [ite_eq_right h]
    apply sum_mulChar_eq_zero
    intro hone
    have hb : b = (U : M) := by
      calc b = 1 * b := (one_mul b).symm
        _ = ((U : M) * (U⁻¹ : Mˣ) : M) * b := by rw [Units.mul_inv]
        _ = (U : M) * (((U⁻¹ : Mˣ) : M) * b) := mul_assoc _ _ _
        _ = (U : M) * 1 := by rw [hone]
        _ = (U : M) := mul_one _
    exact h hb

/-- 固定单位 $U$ 的正交性，允许另一个点不是单位；此时整个和为零。 -/
theorem sum_mulChar_unit_apply_mul_inv_eq (U : Mˣ) (b : M) :
    ∑ χ : MulChar M ℂ, χ (U : M) * χ⁻¹ b =
      if b = (U : M) then (Fintype.card Mˣ : ℂ) else 0 := by
  classical
  by_cases hb : IsUnit b
  · let V : Mˣ := hb.unit
    have hV : (V : M) = b := hb.unit_spec
    have hχinv : ∀ χ : MulChar M ℂ, χ⁻¹ b = χ ((V⁻¹ : Mˣ) : M) := by
      intro χ
      rw [← hV, MulChar.inv_apply_eq_inv']
      simp
    calc ∑ χ : MulChar M ℂ, χ (U : M) * χ⁻¹ b
        = ∑ χ : MulChar M ℂ, χ ((V⁻¹ : Mˣ) : M) * χ (U : M) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [hχinv χ]
          ring
      _ = if (U : M) = (V : M) then (Fintype.card Mˣ : ℂ) else 0 :=
          sum_mulChar_inv_unit_mul_eq V (U : M)
      _ = if b = (U : M) then (Fintype.card Mˣ : ℂ) else 0 := by
          rw [← hV]
          congr 1
          exact propext eq_comm
  · have hbU : b ≠ (U : M) := by
      intro h
      exact hb (h ▸ U.isUnit)
    rw [ite_eq_right hbU]
    apply Finset.sum_eq_zero
    intro χ _
    rw [MulChar.map_nonunit χ⁻¹ hb, mul_zero]

end Orthogonality

/-- 次数 $>1$ 的不可约多项式常数项非零。 -/
theorem irreducible_coeff_zero_ne_zero {p : (ZMod 3)[X]}
    (hirr : Irreducible p) (hdeg : 1 < p.natDegree) : p.coeff 0 ≠ 0 := by
  intro h0
  have hXdvd : (X : (ZMod 3)[X]) ∣ p := X_dvd_iff.mpr h0
  rcases hXdvd with ⟨q, hq⟩
  have hfactor := (irreducible_iff.mp hirr).2 hq
  rcases hfactor with hXunit | hqunit
  · have hXdeg0 : (X : (ZMod 3)[X]).natDegree = 0 :=
      natDegree_eq_zero_of_isUnit hXunit
    rw [natDegree_X] at hXdeg0
    norm_num at hXdeg0
  · exfalso
    have hqdeg : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hqunit
    have hXdeg : (X : (ZMod 3)[X]).natDegree = 1 := natDegree_X
    have hXne : (X : (ZMod 3)[X]) ≠ 0 := X_ne_zero
    have hqne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hirr.ne_zero hq
    have hpdeg1 : p.natDegree = 1 := by
      rw [hq, natDegree_mul hXne hqne, hXdeg, hqdeg]
    omega

/-- 常数项非零的多项式模 $X^r$ 可逆。 -/
theorem isUnit_mk_X_pow_of_constantCoeff_ne_zero {r : ℕ} {p : (ZMod 3)[X]}
    (hc0 : p.coeff 0 ≠ 0) :
    IsUnit (AdjoinRoot.mk ((X : (ZMod 3)[X]) ^ r) p) := by
  let I : Ideal (ZMod 3)[X] := Ideal.span {X}
  have hImax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hnotmem : p ∉ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    exact hc0
  have h := Ideal.Quotient.isUnit_mk_pow_of_notMem (I := I) (n := r) (x := p) hnotmem
  rw [Ideal.span_singleton_pow] at h
  exact h

/-- 次数 $>1$ 的不可约多项式在 $R_r$ 中的像是单位（$r\ge1$）。 -/
theorem isUnit_mk_of_irreducible {r : ℕ} {p : (ZMod 3)[X]}
    (hirr : Irreducible p) (hdeg : 1 < p.natDegree) :
    IsUnit (AdjoinRoot.mk ((X : (ZMod 3)[X]) ^ r) p) :=
  isUnit_mk_X_pow_of_constantCoeff_ne_zero
    (irreducible_coeff_zero_ne_zero hirr hdeg)

end GoldbachWindow
