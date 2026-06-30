import FormalDerivativeSchanuel.Positive.PellarinOrbitIteration
import FormalDerivativeSchanuel.Positive.PellarinKubotaInstance

/-!
# 闭系数函数域中的 Pellarin 轨道展开

取 `U = \overline{F(θ)}`、`K=U(t)`，`φ=σ⁻¹` 为系数 q-Frobenius。
本文件把抽象轨道公式具体化为 `φ^h(θ)=θ^{q^h}`、`φ^h(β)=β^{q^h}`，
并把累计分母写成 `E_h=∏_{j=1}^h(t-θ^{q^j})`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinClosedOrbit

open FormalDerivativeSchanuel.Kubota
open FormalDerivativeSchanuel.Positive.CarlitzCoeffTwist
open FormalDerivativeSchanuel.Positive.PellarinKubotaInstance
open FormalDerivativeSchanuel.Positive.PellarinForward
open FormalDerivativeSchanuel.Positive.PellarinOrbit

variable (F : Type*) [Field F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Kt" => PellarinKubotaInstance.ClosedFunctionField F
local notation "Ubar" => CoeffAlgebraicClosure F
local notation "ιK" => algebraMap (Ubar) Kt

/-- 闭系数函数域中的 q-Frobenius。 -/
noncomputable def phi : ClosedFunctionField F ≃+* ClosedFunctionField F :=
  (ratFuncRootEquiv F p f).symm

/-- 常数系数沿 `σ` 的映射。 -/
theorem ratFuncRootEquiv_algebraMap (x : CoeffAlgebraicClosure F) :
    ratFuncRootEquiv F p f (algebraMap _ _ x) =
      algebraMap _ _ (coeffRootEquiv F p f x) := by
  have h := ratFuncRootEquiv_algebraMap_polynomial F p f (Polynomial.C x)
  simpa [polynomialCoeffEquiv, polynomialCoeffMap] using h

/-- `φ` 在外层常数上就是 q 次 Frobenius。 -/
theorem phi_algebraMap (x : Ubar) :
    phi F p f (ιK x) = ιK (x ^ p ^ f) := by
  have hroot : ratFuncRootEquiv F p f (ιK (x ^ p ^ f)) = ιK x := by
    rw [ratFuncRootEquiv_algebraMap]
    exact congrArg ιK (coeffRootEquiv_pow F p f x)
  exact (ratFuncRootEquiv F p f).symm_apply_eq.mpr hroot.symm

/-- `φ` 固定外层变量 `t`。 -/
theorem phi_X : phi F p f (RatFunc.X : Kt) = RatFunc.X := by
  apply (ratFuncRootEquiv F p f).injective
  change ratFuncRootEquiv F p f ((ratFuncRootEquiv F p f).symm RatFunc.X) = _
  rw [(ratFuncRootEquiv F p f).apply_symm_apply]
  rw [← RatFunc.algebraMap_X, ratFuncRootEquiv_algebraMap_polynomial]
  simp [polynomialCoeffEquiv, polynomialCoeffMap, RatFunc.algebraMap_X]

/-- `φ^h(θ)=θ^{q^h}`。 -/
theorem phi_iterate_theta (h : ℕ) :
    (phi F p f)^[h] (algebraMap _ _ (thetaClosed F)) =
      algebraMap _ _ (thetaClosed F ^ p ^ (f * h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Function.iterate_succ_apply', ih, phi_algebraMap]
      congr 1
      rw [← pow_mul]
      congr 1
      ring

/-- `φ^h(β)=β^{q^h}`。 -/
theorem phi_iterate_algebraMap (β : CoeffAlgebraicClosure F) (h : ℕ) :
    (phi F p f)^[h] (algebraMap _ _ β) =
      algebraMap _ _ (β ^ p ^ (f * h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Function.iterate_succ_apply', ih, phi_algebraMap]
      congr 1
      rw [← pow_mul]
      congr 1
      ring

/-- 每个极点因子 `t-θ^{q^{h+1}}` 在外层有理函数域中非零。 -/
theorem X_sub_theta_pow_ne_zero (h : ℕ) :
    (RatFunc.X - ιK (thetaClosed F ^ p ^ (f * (h + 1))) : Kt) ≠ 0 := by
  intro hz
  have hdeg : RatFunc.intDegree (RatFunc.X - ιK
      (thetaClosed F ^ p ^ (f * (h + 1))) : Kt) = 1 :=
    intDegree_X_sub_C _
  rw [hz, RatFunc.intDegree_zero] at hdeg
  norm_num at hdeg

/-- 实际闭系数环境中的有限展开。 -/
theorem iterate_linear_eq_sum_closed
    (c : Kt) (d β : ι → Ubar)
    (hd : ∀ i, coeffRootEquiv F p f (d i) = d i)
    (heq : c = (RatFunc.X - ιK (thetaClosed F)) *
        ratFuncRootEquiv F p f c -
      (RatFunc.X - ιK (thetaClosed F)) *
        ∑ i, ιK (d i) * ratFuncRootEquiv F p f (ιK (β i)))
    (k : ℕ) :
    c = ∑ i, ιK (d i) *
        ∑ h ∈ Finset.range k,
          ιK (β i ^ p ^ (f * h)) /
            denom RatFunc.X (fun h => ιK (thetaClosed F ^ p ^ (f * h))) h
      + (phi F p f)^[k] c /
        denom RatFunc.X (fun h => ιK (thetaClosed F ^ p ^ (f * h))) k := by
  let θs : ℕ → Kt := fun h => ιK (thetaClosed F ^ p ^ (f * h))
  let ds : ι → Kt := fun i => ιK (d i)
  let βs : ι → Kt := fun i => ιK (β i)
  have ht : phi F p f RatFunc.X = RatFunc.X := phi_X F p f
  have hdfix : ∀ i, phi F p f (ds i) = ds i := by
    intro i
    rw [phi_algebraMap]
    have hpow : d i ^ p ^ f = d i :=
      (coeffRootEquiv_fixed_iff_pow_card F p f (d i)).mp (hd i)
    rw [hpow]
  have heq' : c = (RatFunc.X - θs 0) * (phi F p f).symm c -
      (RatFunc.X - θs 0) * ∑ i, ds i * (phi F p f).symm (βs i) := by
    change c = (RatFunc.X - ιK (thetaClosed F ^ p ^ (f * 0))) *
      ratFuncRootEquiv F p f c - (RatFunc.X - ιK (thetaClosed F ^ p ^ (f * 0))) *
      ∑ i, ιK (d i) * ratFuncRootEquiv F p f (ιK (β i))
    simpa using heq
  have hpole : ∀ h, RatFunc.X - (phi F p f)^[h + 1] (θs 0) ≠ 0 := by
    intro h
    have hθ0 : θs 0 = ιK (thetaClosed F) := by simp [θs]
    rw [hθ0, phi_iterate_theta]
    exact X_sub_theta_pow_ne_zero F p f h
  have hmain := iterate_linear_eq_sum_orbit (phi F p f) RatFunc.X (θs 0) c ds βs
    ht hdfix heq' hpole k
  have hθs : (fun h => (phi F p f)^[h] (θs 0)) = θs := by
    funext h
    have hθ0 : θs 0 = ιK (thetaClosed F) := by simp [θs]
    rw [hθ0, phi_iterate_theta]
  have hβs : (fun h i => (phi F p f)^[h] (βs i)) =
      fun h i => ιK (β i ^ p ^ (f * h)) := by
    funext h i
    exact phi_iterate_algebraMap F p f (β i) h
  rw [hθs] at hmain
  have hsum : ∑ i, ds i * ∑ h ∈ Finset.range k,
        (phi F p f)^[h] (βs i) / denom RatFunc.X θs h =
      ∑ i, ιK (d i) * ∑ h ∈ Finset.range k,
        ιK (β i ^ p ^ (f * h)) / denom RatFunc.X θs h := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [phi_iterate_algebraMap]
  rw [hsum] at hmain
  exact hmain

end PellarinClosedOrbit
end Positive
end FormalDerivativeSchanuel
