import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# 对数导数的非负读数给出倒数的逐阶控制

在原点同时展开 f' = A f 与 (1/f)' = -A (1/f)。这里仅在原点附近做除法。
-/

namespace FormalDerivativeElementary

open Complex Filter Topology Finset
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem inv_iteratedDeriv_majorant {f A : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = 1) (ha : AnalyticAt ℂ A 0)
    (he : deriv f =ᶠ[𝓝 0] A * f) (hp : ∀ n, 0 ≤ iteratedDeriv n A 0) (n : ℕ) :
    (‖iteratedDeriv n f⁻¹ 0‖ : ℂ) ≤ iteratedDeriv n f 0 := by
  have hn : f 0 ≠ 0 := by simp [hf₀]
  have hi : deriv f⁻¹ =ᶠ[𝓝 0] -(A * f⁻¹) := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hn, he] with z hz hne heq
    rw [deriv_inv'' hz.differentiableAt hne, heq, Pi.neg_apply, Pi.mul_apply,
      Pi.mul_apply, Pi.inv_apply]
    field_simp
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hf₀]
    | succ n =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hi.iteratedDeriv_eq n,
        he.iteratedDeriv_eq n, iteratedDeriv_neg, norm_neg,
        iteratedDeriv_mul ha.contDiffAt (hf.inv hn).contDiffAt,
        iteratedDeriv_mul ha.contDiffAt hf.contDiffAt]
      have lift {a b : ℝ} (h : a ≤ b) : (a:ℂ) ≤ b := Complex.le_def.mpr ⟨h,rfl⟩
      refine (lift (norm_sum_le _ _)).trans ?_
      rw [ofReal_sum]
      apply sum_le_sum
      intro i hi'
      have hi₀ : 0 ≤ (n.choose i : ℂ) * iteratedDeriv i A 0 :=
        mul_nonneg (Nat.cast_nonneg _) (hp _)
      rw [norm_mul, ofReal_mul, ← Complex.eq_coe_norm_of_nonneg hi₀]
      exact mul_le_mul_of_nonneg_left (ih (n-i) (by omega)) hi₀

end FormalDerivativeElementary
