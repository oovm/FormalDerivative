import FormalDerivativeSchanuel.Positive.PellarinClosedOrbit
import FormalDerivativeSchanuel.Positive.PellarinAtInfinity
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# 有理函数轨道展开到形式 Laurent 级数的求值嵌入

令 `U` 为系数域，`K=U(t)`。把外层变量 `t` 送到 `u⁻¹`，其中
`u = FormalLaurent.t U`。任意非零多项式 `P(t)` 的最低次系数非零，故其
Laurent 展开非零；由此得到单射的 `U`-代数同态 `K →ₐ[U] U((u))`。

本文件只负责这个嵌入以及有限恒等式的映射。系数扭转保持 `u`，所以它与
有理函数层的 `σ` 在常数系数上的作用交换。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinFormalEval

open Polynomial
open FormalLaurent
open scoped nonZeroDivisors

variable {U : Type*} [Field U]

/-- 外层形式变量的取值 `t=u⁻¹`。 -/
noncomputable def tFormal : LaurentSeries U := (t U)⁻¹

theorem tFormal_ne_zero : tFormal (U := U) ≠ 0 :=
  inv_ne_zero (by
    intro h
    have hv := congrArg Valued.v h
    rw [show Valued.v (t U) = WithZero.exp (-1 : ℤ) from
      LaurentSeries.valuation_single_zpow U 1, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv)

/-- `t^n` 的最低次数是 `-n`，系数为 `1`。 -/
theorem tFormal_pow (n : ℕ) :
    tFormal (U := U) ^ n = HahnSeries.single (-(n : ℤ)) 1 := by
  rw [tFormal, inv_pow, t, HahnSeries.single_pow, HahnSeries.inv_single]
  simp

theorem tFormal_pow_coeff (n : ℕ) :
    (tFormal (U := U) ^ n).coeff (-(n : ℤ)) = 1 := by
  rw [tFormal_pow, HahnSeries.coeff_single_same]

/-- 非零多项式在 `u⁻¹` 处的求值不为零：最低次项不能被更高次项抵消。 -/
theorem aeval_tFormal_ne_zero (P : U[X]) (hP : P ≠ 0) :
    aeval (R := U) (tFormal (U := U)) P ≠ 0 := by
  let n := P.natDegree
  let a := P.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hcoeff : (aeval tFormal P).coeff (-(n : ℤ)) = a := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    change (∑ i ∈ P.support,
      (algebraMap U (LaurentSeries U)) (P.coeff i) * tFormal ^ i).coeff (-(n : ℤ)) = a
    have hC (x : U) : algebraMap U (LaurentSeries U) x = HahnSeries.C x :=
      LaurentSeries.algebraMap_apply U x
    simp_rw [hC]
    rw [HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single n]
    · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, tFormal_pow_coeff]
      simp [n, a, smul_eq_mul, mul_one]
    · intro i hi hine
      have hilt : i < n := lt_of_le_of_ne
        (Polynomial.le_natDegree_of_mem_supp i hi) hine
      have hpos : 0 < n - i := by omega
      have hne : (-(n : ℤ)) ≠ -(i : ℤ) := by
        intro h
        have hi : n = i := by exact_mod_cast neg_injective h
        exact hine hi.symm
      have hzero : (tFormal (U := U) ^ i).coeff (-(n : ℤ)) = 0 := by
        rw [tFormal_pow (U := U), HahnSeries.coeff_single_of_ne hne]
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hzero, smul_zero]
    · intro hn
      exact absurd (Polynomial.mem_support_iff.mpr ha) hn
  intro hzero
  rw [hzero] at hcoeff
  exact ha hcoeff.symm

/-- `t=u⁻¹` 的多项式求值是单射。 -/
theorem aeval_tFormal_injective :
    Function.Injective (aeval (R := U) (tFormal (U := U))) := by
  intro P Q h
  have hsub : aeval (R := U) (tFormal (U := U)) (P - Q) = 0 := by
    rw [map_sub, h, sub_self]
  by_contra hne
  exact aeval_tFormal_ne_zero (P - Q) (sub_ne_zero.mpr hne) hsub

/-- 从 `U(t)` 到 `U((u))` 的有理函数求值代数同态。 -/
noncomputable def ratFuncEvalFormal : RatFunc U →ₐ[U] LaurentSeries U := by
  let φ : U[X] →ₐ[U] LaurentSeries U := aeval tFormal
  have hφ : U[X]⁰ ≤ (LaurentSeries U)⁰.comap φ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ aeval_tFormal_injective
  exact RatFunc.liftAlgHom φ hφ

@[simp]
theorem ratFuncEvalFormal_algebraMap (x : U) :
    ratFuncEvalFormal (algebraMap U (RatFunc U) x) = HahnSeries.C x := by
  rw [ratFuncEvalFormal.commutes, LaurentSeries.algebraMap_apply U x]

@[simp]
theorem ratFuncEvalFormal_X :
    ratFuncEvalFormal (RatFunc.X : RatFunc U) = tFormal := by
  rw [← RatFunc.algebraMap_X]
  change ratFuncEvalFormal (algebraMap U[X] (RatFunc U) X) = tFormal
  have h := RatFunc.liftAlgHom_apply_div (K := U) (L := LaurentSeries U)
    (φ := aeval (R := U) tFormal)
    (hφ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      (aeval (R := U) tFormal) aeval_tFormal_injective) X 1
  have hX : algebraMap U[X] (RatFunc U) X =
      algebraMap U[X] (RatFunc U) X / algebraMap U[X] (RatFunc U) 1 := by
    rw [map_one, div_one]
  rw [hX]
  change RatFunc.liftAlgHom (aeval (R := U) tFormal) _ (_ / _) = tFormal
  rw [h]
  simp

/-- 有理函数求值嵌入也是单射。 -/
theorem ratFuncEvalFormal_injective : Function.Injective (ratFuncEvalFormal (U := U)) := by
  exact RatFunc.liftAlgHom_injective _ aeval_tFormal_injective

/-- 求值嵌入保持 Pellarin 的累计分母。 -/
theorem ratFuncEvalFormal_denom (θ : ℕ → U) (h : ℕ) :
    ratFuncEvalFormal
        (PellarinForward.denom RatFunc.X
          (fun j => algebraMap U (RatFunc U) (θ j)) h) =
      PellarinForward.denom tFormal (fun j => HahnSeries.C (θ j)) h := by
  induction h with
  | zero => simp [PellarinForward.denom_zero]
  | succ h ih =>
      rw [PellarinForward.denom_succ, map_mul, ih, PellarinForward.denom_succ,
        map_sub, ratFuncEvalFormal_X, ratFuncEvalFormal_algebraMap]

section ClosedOrbit

open CarlitzCoeffTwist
open PellarinKubotaInstance

variable (F : Type*) [Field F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Ubar" => CoeffAlgebraicClosure F
local notation "Kt" => ClosedFunctionField F
local notation "ιK" => algebraMap Ubar Kt

/-- 闭系数轨道展开在 `Ubar((u))` 中的像。 -/
theorem eval_iterate_linear_eq_sum_closed
    (c : Kt) (d β : ι → Ubar)
    (hd : ∀ i, coeffRootEquiv F p f (d i) = d i)
    (heq : c = (RatFunc.X - ιK (thetaClosed F)) *
        ratFuncRootEquiv F p f c -
      (RatFunc.X - ιK (thetaClosed F)) *
        ∑ i, ιK (d i) * ratFuncRootEquiv F p f (ιK (β i)))
    (k : ℕ) :
    ratFuncEvalFormal c =
      ∑ i, HahnSeries.C (d i) *
        ∑ h ∈ Finset.range k,
          HahnSeries.C (β i ^ p ^ (f * h)) /
            PellarinForward.denom tFormal
              (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) h
      + ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
        PellarinForward.denom tFormal
          (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) k := by
  have hmain := PellarinClosedOrbit.iterate_linear_eq_sum_closed F p f c d β hd heq k
  have hmap := congrArg (ratFuncEvalFormal (U := Ubar)) hmain
  rw [map_add, map_div₀, map_sum] at hmap
  rw [hmap]
  have hden (h : ℕ) : ratFuncEvalFormal
      (PellarinForward.denom RatFunc.X
        (fun h => ιK (thetaClosed F ^ p ^ (f * h))) h) =
      PellarinForward.denom tFormal
        (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) h := by
    simpa only [ratFuncEvalFormal_algebraMap] using
      ratFuncEvalFormal_denom (U := Ubar)
        (fun h => thetaClosed F ^ p ^ (f * h)) h
  have hsum : ∑ i, ratFuncEvalFormal
      (ιK (d i) * ∑ h ∈ Finset.range k,
        ιK (β i ^ p ^ (f * h)) /
          PellarinForward.denom RatFunc.X
            (fun h => ιK (thetaClosed F ^ p ^ (f * h))) h) =
      ∑ i, HahnSeries.C (d i) *
        ∑ h ∈ Finset.range k,
          HahnSeries.C (β i ^ p ^ (f * h)) /
            PellarinForward.denom tFormal
              (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) h := by
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, ratFuncEvalFormal_algebraMap, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [map_div₀, ratFuncEvalFormal_algebraMap, hden h]
  rw [hsum, hden k]

end ClosedOrbit

section InterpolationTerms

/-- 轨道累计分母与 Pellarin 插值分母只差符号 `(-1)^h`。 -/
theorem forward_denom_eq_neg_one_pow_mul_diff_denom
    (q : ℕ) (θ t : U) (h : ℕ) :
    PellarinForward.denom t (fun j => θ ^ (q ^ j)) h =
      (-1 : U) ^ h * PellarinDiff.denom q θ t h := by
  induction h with
  | zero => simp [PellarinForward.denom_zero, PellarinDiff.denom_zero]
  | succ h ih =>
      rw [PellarinForward.denom_succ, PellarinDiff.denom_succ, ih, pow_succ]
      have hθ : θ ^ (q ^ (h + 1)) = θ ^ (q ^ (h + 1)) := rfl
      ring

/-- `β^{q^h}/E_h` 正是第 `h` 个带符号插值项。 -/
theorem pow_div_forward_denom_eq_term
    (q : ℕ) (θ t β : U) (h : ℕ) :
    β ^ (q ^ h) / PellarinForward.denom t (fun j => θ ^ (q ^ j)) h =
      PellarinDiff.term q θ t β h := by
  rw [forward_denom_eq_neg_one_pow_mul_diff_denom, PellarinDiff.term]
  have hinv : ((-1 : U) ^ h)⁻¹ = (-1 : U) ^ h := by
    have hsq : (-1 : U) ^ h * (-1 : U) ^ h = 1 := by
      rw [← pow_add, show h + h = 2 * h by omega, pow_mul]
      norm_num
    exact inv_eq_of_mul_eq_one_right hsq
  rw [div_eq_mul_inv, mul_inv, hinv]
  ring

/-- 可和时，`range k` 的插值部分和收敛到完整 `tsum`。 -/
theorem tendsto_sum_range_tsum [TopologicalSpace U] [IsTopologicalRing U] [T2Space U]
    {f : ℕ → U} (hf : Summable f) :
    Filter.Tendsto (fun k => ∑ h ∈ Finset.range k, f h)
      Filter.atTop (nhds (∑' h, f h)) :=
  hf.hasSum.tendsto_sum_nat

/-- 形式插值项的完整和就是已构造的 `pellarinLInf`。 -/
theorem tsum_diff_term_eq_pellarinLInf (q : ℕ) (θ β : U) :
    (∑' h, PellarinDiff.term q (PellarinInfinity.c θ)
      (tFormal (U := U)) (PellarinInfinity.c β) h) =
      PellarinInfinity.pellarinLInf q θ β := by
  unfold PellarinInfinity.pellarinLInf
  apply tsum_congr
  intro h
  exact (PellarinInfinity.termInf_eq_term q θ β h).symm

end InterpolationTerms

section ClosedInterpolation

open CarlitzCoeffTwist
open PellarinKubotaInstance

variable (F : Type*) [Field F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Ubar" => CoeffAlgebraicClosure F

/-- 闭系数式 (8)：有限轨道和就是 Pellarin 插值项的 `range k` 部分和，
剩余项单独保留，尚未声称其趋于零。 -/
theorem eval_iterate_eq_pellarin_range_sum
    (c : ClosedFunctionField F) (d β : ι → CoeffAlgebraicClosure F)
    (hd : ∀ i, coeffRootEquiv F p f (d i) = d i)
    (heq : c = (RatFunc.X - algebraMap _ _ (thetaClosed F)) *
        ratFuncRootEquiv F p f c -
      (RatFunc.X - algebraMap _ _ (thetaClosed F)) *
        ∑ i, algebraMap _ _ (d i) *
          ratFuncRootEquiv F p f (algebraMap _ _ (β i)))
    (k : ℕ) :
    ratFuncEvalFormal c =
      ∑ i, HahnSeries.C (d i) *
        ∑ h ∈ Finset.range k,
          PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F)) tFormal
            (HahnSeries.C (β i)) h
      + ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
        PellarinForward.denom tFormal
          (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) k := by
  have hmain := eval_iterate_linear_eq_sum_closed F p f c d β hd heq k
  rw [hmain]
  have hpow (h : ℕ) : p ^ (f * h) = (p ^ f) ^ h := pow_mul p f h
  have hterm (i : ι) (h : ℕ) :
      HahnSeries.C (β i ^ p ^ (f * h)) /
          PellarinForward.denom tFormal
            (fun j => HahnSeries.C (thetaClosed F ^ p ^ (f * j))) h =
        PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F)) tFormal
          (HahnSeries.C (β i)) h := by
    have hθpow (j : ℕ) : thetaClosed F ^ p ^ (f * j) =
        thetaClosed F ^ ((p ^ f) ^ j) := by rw [hpow]
    have hθC (j : ℕ) : (HahnSeries.C (thetaClosed F ^ p ^ (f * j)) : LaurentSeries Ubar) =
        (HahnSeries.C (thetaClosed F) : LaurentSeries Ubar) ^ ((p ^ f) ^ j) := by
      rw [hθpow, ← LaurentSeries.algebraMap_apply (Ubar)
        (thetaClosed F ^ ((p ^ f) ^ j)), map_pow,
        LaurentSeries.algebraMap_apply (Ubar)]
    have hθfun : (fun j => HahnSeries.C (thetaClosed F ^ p ^ (f * j))) =
        fun j => HahnSeries.C (thetaClosed F) ^ ((p ^ f) ^ j) := funext hθC
    rw [hθfun]
    have hβ : (HahnSeries.C (β i ^ p ^ (f * h)) : LaurentSeries Ubar) =
        (HahnSeries.C (β i) : LaurentSeries Ubar) ^ ((p ^ f) ^ h) := by
      rw [hpow, ← LaurentSeries.algebraMap_apply (Ubar) (β i ^ ((p ^ f) ^ h)),
        map_pow, LaurentSeries.algebraMap_apply (Ubar)]
    rw [hβ]
    exact pow_div_forward_denom_eq_term (p ^ f)
      (HahnSeries.C (thetaClosed F)) tFormal (HahnSeries.C (β i)) h
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    exact hterm i h

end ClosedInterpolation

end PellarinFormalEval
end Positive
end FormalDerivativeSchanuel
