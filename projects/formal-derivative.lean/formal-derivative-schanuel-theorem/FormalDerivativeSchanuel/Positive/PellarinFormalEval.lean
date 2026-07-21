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
set_option maxHeartbeats 800000

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinFormalEval

open Polynomial
open FormalLaurent
open Filter
open scoped nonZeroDivisors Topology WithZeroTopology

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

/-- 多项式求值在 `u⁻¹` 的最低次项系数就是首项系数。 -/
theorem aeval_tFormal_coeff_natDegree (P : U[X]) :
    (aeval (R := U) (tFormal (U := U)) P).coeff (-(P.natDegree : ℤ)) =
      P.leadingCoeff := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  change (∑ i ∈ P.support,
    (algebraMap U (LaurentSeries U)) (P.coeff i) * tFormal ^ i).coeff
      (-(P.natDegree : ℤ)) = P.leadingCoeff
  have hC (x : U) : algebraMap U (LaurentSeries U) x = HahnSeries.C x :=
    LaurentSeries.algebraMap_apply U x
  simp_rw [hC]
  rw [HahnSeries.coeff_sum]
  by_cases hP : P = 0
  · subst P
    simp
  rw [Finset.sum_eq_single P.natDegree]
  · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, tFormal_pow_coeff]
    change P.coeff P.natDegree * 1 = P.leadingCoeff
    rw [mul_one, Polynomial.leadingCoeff]
  · intro i hi hine
    have hilt : i < P.natDegree := lt_of_le_of_ne
      (Polynomial.le_natDegree_of_mem_supp i hi) hine
    have hne : (-(P.natDegree : ℤ)) ≠ -(i : ℤ) := by
      intro h
      exact hine ((Nat.cast_inj.mp (neg_injective h)).symm)
    have hzero : (tFormal (U := U) ^ i).coeff (-(P.natDegree : ℤ)) = 0 := by
      rw [tFormal_pow (U := U), HahnSeries.coeff_single_of_ne hne]
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hzero, smul_zero]
  · intro hn
    exact absurd (Polynomial.mem_support_iff.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hP)) hn

/-- 非零多项式在 `u⁻¹` 处的求值不为零：最低次项不能被更高次项抵消。 -/
theorem aeval_tFormal_ne_zero (P : U[X]) (hP : P ≠ 0) :
    aeval (R := U) (tFormal (U := U)) P ≠ 0 := by
  have ha : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  intro hzero
  have hcoeff := aeval_tFormal_coeff_natDegree P
  rw [hzero] at hcoeff
  exact ha hcoeff.symm

/-- 多项式求值在最低次项以外的次数上系数为零。 -/
theorem aeval_tFormal_coeff_eq_zero_of_lt_degree
    (P : U[X]) {j : ℤ} (hj : j < -(P.natDegree : ℤ)) :
    (aeval (R := U) (tFormal (U := U)) P).coeff j = 0 := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  change (∑ i ∈ P.support,
    (algebraMap U (LaurentSeries U)) (P.coeff i) * tFormal ^ i).coeff j = 0
  have hC (x : U) : algebraMap U (LaurentSeries U) x = HahnSeries.C x :=
    LaurentSeries.algebraMap_apply U x
  simp_rw [hC]
  rw [HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hilt : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hji : j ≠ -(i : ℤ) := by omega
  have hzero : (tFormal (U := U) ^ i).coeff j = 0 := by
    rw [tFormal_pow (U := U), HahnSeries.coeff_single_of_ne hji]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hzero, smul_zero]

/-- 非零多项式的 `u`-adic 阶恰好是其 `t`-次数的相反数。 -/
theorem aeval_tFormal_order (P : U[X]) (hP : P ≠ 0) :
    (aeval (R := U) (tFormal (U := U)) P).order = -(P.natDegree : ℤ) := by
  have ha : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hne : aeval (R := U) (tFormal (U := U)) P ≠ 0 :=
    aeval_tFormal_ne_zero P hP
  have hcoeff := aeval_tFormal_coeff_natDegree P
  have hle : (aeval (R := U) (tFormal (U := U)) P).order ≤ -(P.natDegree : ℤ) :=
    HahnSeries.order_le_of_coeff_ne_zero (g := -(P.natDegree : ℤ)) (hcoeff ▸ ha)
  have hge : -(P.natDegree : ℤ) ≤
      (aeval (R := U) (tFormal (U := U)) P).order := by
    rw [HahnSeries.le_order_iff_forall hne]
    intro j hj
    exact aeval_tFormal_coeff_eq_zero_of_lt_degree P hj
  exact le_antisymm hle hge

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

/-- 非零有理函数在 `t=u⁻¹` 处的 `u`-adic 阶等于 `-intDegree`。 -/
theorem ratFuncEvalFormal_order (x : RatFunc U) (hx : x ≠ 0) :
    (ratFuncEvalFormal x).order = -(RatFunc.intDegree x) := by
  have hnum : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hden : x.denom ≠ 0 := x.denom_ne_zero
  have hnmap : aeval (R := U) (tFormal (U := U)) x.num ≠ 0 :=
    aeval_tFormal_ne_zero x.num hnum
  have hdmap : aeval (R := U) (tFormal (U := U)) x.denom ≠ 0 :=
    aeval_tFormal_ne_zero x.denom hden
  have hnR : algebraMap U[X] (RatFunc U) x.num ≠ 0 := RatFunc.algebraMap_ne_zero hnum
  have hdR : algebraMap U[X] (RatFunc U) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden
  have heval : ratFuncEvalFormal x =
      aeval (R := U) tFormal x.num / aeval (R := U) tFormal x.denom := by
    conv_lhs => rw [← x.num_div_denom]
    exact RatFunc.liftAlgHom_apply_div _ _ x.num x.denom
  have hdeg : RatFunc.intDegree x = (x.num.natDegree : ℤ) - x.denom.natDegree := rfl
  have hnumord : (aeval (R := U) (tFormal (U := U)) x.num).order =
      -(x.num.natDegree : ℤ) :=
    aeval_tFormal_order x.num hnum
  have hdenord : (aeval (R := U) (tFormal (U := U)) x.denom).order =
      -(x.denom.natDegree : ℤ) :=
    aeval_tFormal_order x.denom hden
  have hinvord : (aeval (R := U) (tFormal (U := U)) x.denom)⁻¹.order =
      -(aeval (R := U) (tFormal (U := U)) x.denom).order := by
    have hmul := HahnSeries.order_mul hdmap (inv_ne_zero hdmap)
    rw [mul_inv_cancel₀ hdmap] at hmul
    simp only [HahnSeries.order_one] at hmul
    omega
  rw [heval, hdeg, div_eq_mul_inv, HahnSeries.order_mul hnmap (inv_ne_zero hdmap),
    hnumord, hinvord, hdenord]
  ring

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

/-- `t` 减去外层常数的次数为一。 -/
theorem intDegree_X_sub_algebraMap (θ : U) :
    RatFunc.intDegree (RatFunc.X - algebraMap U (RatFunc U) θ) = 1 := by
  change RatFunc.intDegree (RatFunc.X - RatFunc.C θ) = 1
  exact FormalDerivativeSchanuel.Kubota.intDegree_X_sub_C θ

/-- 外层 `t` 减去一个常数非零。 -/
theorem X_sub_algebraMap_ne_zero (θ : U) :
    (RatFunc.X - algebraMap U (RatFunc U) θ) ≠ 0 := by
  have hdeg : RatFunc.intDegree (RatFunc.X - algebraMap U (RatFunc U) θ) = 1 :=
    intDegree_X_sub_algebraMap θ
  intro hzero
  rw [hzero, RatFunc.intDegree_zero] at hdeg
  norm_num at hdeg

/-- 累计分母的 `t`-次数为 `k`。 -/
theorem denom_intDegree (θ : ℕ → U) (h : ℕ) :
    RatFunc.intDegree (PellarinForward.denom RatFunc.X
      (fun j => algebraMap U (RatFunc U) (θ j)) h) = h := by
  induction h with
  | zero => simp [PellarinForward.denom_zero]
  | succ h ih =>
      have hne : PellarinForward.denom RatFunc.X
          (fun j => algebraMap U (RatFunc U) (θ j)) h ≠ 0 :=
        PellarinForward.denom_ne_zero _ _
          (fun j => X_sub_algebraMap_ne_zero (θ (j + 1))) h
      rw [PellarinForward.denom_succ, RatFunc.intDegree_mul hne
        (X_sub_algebraMap_ne_zero (θ (h + 1))), ih,
        intDegree_X_sub_algebraMap]
      norm_cast

/-- 累计分母在 `t=u⁻¹` 处的阶为 `-k`。 -/
theorem denom_order (θ : ℕ → U) (h : ℕ) :
    (PellarinForward.denom tFormal (fun j => HahnSeries.C (θ j)) h).order = -(h : ℤ) := by
  have hne : PellarinForward.denom RatFunc.X
      (fun j => algebraMap U (RatFunc U) (θ j)) h ≠ 0 :=
    PellarinForward.denom_ne_zero _ _
      (fun j => X_sub_algebraMap_ne_zero (θ (j + 1))) h
  rw [← ratFuncEvalFormal_denom (U := U) θ h, ratFuncEvalFormal_order _ hne,
    denom_intDegree]

/-- 系数自同构的任意次迭代保持有理函数的 `t`-次数。 -/
theorem phi_iterate_intDegree (F : Type*) [Field F]
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (c : PellarinKubotaInstance.ClosedFunctionField F) (k : ℕ) :
    RatFunc.intDegree ((PellarinClosedOrbit.phi F p f)^[k] c) = RatFunc.intDegree c := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      change RatFunc.intDegree
        ((CarlitzCoeffTwist.ratFuncRootEquiv F p f).symm
          ((PellarinClosedOrbit.phi F p f)^[k] c)) = RatFunc.intDegree c
      have hroot := CarlitzCoeffTwist.ratFuncRootEquiv_intDegree F p f
        ((CarlitzCoeffTwist.ratFuncRootEquiv F p f).symm
          ((PellarinClosedOrbit.phi F p f)^[k] c))
      rw [RingEquiv.apply_symm_apply] at hroot
      rw [← hroot]
      exact ih

/-- 阶趋于正无穷的非零 Laurent 级数序列在 `u`-adic 拓扑中趋于零。 -/
theorem tendsto_zero_of_order_tendsto_atTop {f : ℕ → LaurentSeries U}
    (hf : ∀ k, f k ≠ 0) (hord : Tendsto (fun k => (f k).order) atTop atTop) :
    Tendsto f atTop (nhds 0) := by
  rw [(Valued.hasBasis_nhds_zero (LaurentSeries U) _).tendsto_right_iff]
  intro γ _
  let γ₀ := γ.1
  let γΔ := MonoidWithZeroHom.ValueGroup₀.embedding γ₀
  have hγne : γΔ ≠ 0 := MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ
  obtain ⟨K, hK⟩ : ∃ K : ℤ, WithZero.exp K = γΔ :=
    ⟨WithZero.log γΔ, WithZero.exp_log hγne⟩
  have hev : ∀ᶠ k : ℕ in atTop, -K < (f k).order := hord (Ioi_mem_atTop (-K))
  filter_upwards [hev] with k hk
  change Valued.v.restrict (f k) < γ
  rw [Valuation.restrict_lt_iff_lt_embedding, PellarinInfinity.v_eq_exp_neg_order (hf k)]
  change WithZero.exp (-(f k).order) < γΔ
  rw [← hK]
  apply WithZero.exp_lt_exp.mpr
  linarith

section ClosedOrbit

open CarlitzCoeffTwist
open PellarinKubotaInstance

variable (F : Type*) [Field F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Ubar" => CoeffAlgebraicClosure F
local notation "Kt" => ClosedFunctionField F
local notation "ιK" => algebraMap Ubar Kt

/-- 轨道余项的 `u`-adic 阶为 `k-deg(c)`。 -/
theorem orbit_remainder_order
    (c : Kt) (hc : c ≠ 0) (θ : ℕ → Ubar) (k : ℕ) :
    (ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
      PellarinForward.denom tFormal (fun j => HahnSeries.C (θ j)) k).order =
        -(RatFunc.intDegree c) + (k : ℤ) := by
  have hiter0 : (PellarinClosedOrbit.phi F p f)^[k] 0 = 0 :=
    Function.iterate_fixed (map_zero _) k
  have hck0 : (PellarinClosedOrbit.phi F p f)^[k] c ≠
      (PellarinClosedOrbit.phi F p f)^[k] 0 :=
    Function.Injective.iterate (PellarinClosedOrbit.phi F p f).injective k |>.ne hc
  rw [hiter0] at hck0
  have hck : (PellarinClosedOrbit.phi F p f)^[k] c ≠ 0 := hck0
  have heval : ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) ≠ 0 :=
    map_ne_zero_iff _ ratFuncEvalFormal_injective |>.mpr hck
  have hden : PellarinForward.denom tFormal (fun j => HahnSeries.C (θ j)) k ≠ 0 := by
    rw [← ratFuncEvalFormal_denom]
    exact map_ne_zero_iff _ ratFuncEvalFormal_injective |>.mpr
      (PellarinForward.denom_ne_zero _ _
        (fun j => X_sub_algebraMap_ne_zero (θ (j + 1))) k)
  have hinv : (PellarinForward.denom tFormal (fun j => HahnSeries.C (θ j)) k)⁻¹.order =
      -(PellarinForward.denom tFormal (fun j => HahnSeries.C (θ j)) k).order := by
    have hmul := HahnSeries.order_mul hden (inv_ne_zero hden)
    rw [mul_inv_cancel₀ hden] at hmul
    simp only [HahnSeries.order_one] at hmul
    omega
  rw [div_eq_mul_inv, HahnSeries.order_mul heval (inv_ne_zero hden),
    ratFuncEvalFormal_order _ hck, phi_iterate_intDegree F p f c k, hinv, denom_order]
  ring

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

/-- 非零轨道关系的余项在 `u`-adic 拓扑中趋于零。 -/
theorem orbit_remainder_tendsto_zero
    (c : Kt) (hc : c ≠ 0) :
    Tendsto (fun k =>
      ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
        PellarinForward.denom tFormal
          (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) k)
      atTop (nhds 0) := by
  have hne (k : ℕ) :
      ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
        PellarinForward.denom tFormal
          (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) k ≠ 0 := by
    have hiter0 : (PellarinClosedOrbit.phi F p f)^[k] 0 = 0 :=
      Function.iterate_fixed (map_zero _) k
    have hck0 := Function.Injective.iterate
      (PellarinClosedOrbit.phi F p f).injective k |>.ne hc
    rw [hiter0] at hck0
    have hck : (PellarinClosedOrbit.phi F p f)^[k] c ≠ 0 := hck0
    exact div_ne_zero
      (map_ne_zero_iff _ ratFuncEvalFormal_injective |>.mpr hck)
      (by
        rw [← ratFuncEvalFormal_denom]
        exact map_ne_zero_iff _ ratFuncEvalFormal_injective |>.mpr
          (PellarinForward.denom_ne_zero _ _
            (fun j => X_sub_algebraMap_ne_zero _) k))
  apply tendsto_zero_of_order_tendsto_atTop hne
  have horder (k : ℕ) :
      (ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
        PellarinForward.denom tFormal
          (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) k).order =
        -(RatFunc.intDegree c) + (k : ℤ) :=
    orbit_remainder_order F p f c hc
      (fun h => thetaClosed F ^ p ^ (f * h)) k
  simp_rw [horder]
  exact tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop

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
剩余项单独保留。 -/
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

/-- 固定系数的插值部分和收敛到对应无穷级数。 -/
theorem tendsto_weighted_pellarin_range_sum
    (d β : ι → CoeffAlgebraicClosure F)
    (hsum : ∀ i, Summable (PellarinDiff.term (p ^ f)
      (HahnSeries.C (thetaClosed F)) tFormal (HahnSeries.C (β i)))) :
    Tendsto (fun k => ∑ i, HahnSeries.C (d i) *
      ∑ h ∈ Finset.range k,
        PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F)) tFormal
          (HahnSeries.C (β i)) h) atTop
      (nhds (∑ i, HahnSeries.C (d i) *
        ∑' h, PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F)) tFormal
          (HahnSeries.C (β i)) h)) := by
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (tendsto_sum_range_tsum (hsum i)).const_mul (HahnSeries.C (d i)) |>.add ih

end ClosedInterpolation

end PellarinFormalEval
end Positive
end FormalDerivativeSchanuel
