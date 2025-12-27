import FormalDerivativeSchanuel.Positive.OmegaProduct
import FormalDerivativeSchanuel.Positive.CarlitzComposeAnalytic
import FormalDerivativeSchanuel.Positive.CarlitzEvalContinuity

/-!
# 周期–对数恒等式 `π̃ = θ·log_C θ`（25 号 · 第 3 步·周期识别，q = 2）

把部分周期 `π_N = (u²·ω_N)⁻¹` 显式写成

`π_N = θ^{2^{N+1}} / L_N`，`L_N = ∏_{i=1}^{N}(θ − θ^{2^i})`，

并用**伸缩和**

`Σ_{m=0}^{N} θ^{2^m+1}/L_m = θ^{2^{N+1}}/L_N`

（关键一步：`L_{m+1} = (θ − θ^{2^{m+1}})L_m`，特征 2 下
`θ^{2^{m+1}}/L_m = (θ^{2^{m+1}+1} + θ^{2^{m+2}})/L_{m+1}`）取极限，得到

`carlitzPeriod = lim π_N = θ·Σ_{m≥0} θ^{2^m}/L_m = θ·log_C(θ)`。

这是下一步 `e_C(π̃) = θ·e_C(log_C θ) + e_C(log_C θ)² = θ² + θ² = 0` 的直接输入。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Finset
open scoped Topology WithZeroTopology

local instance factPrimeTwo' : Fact (Nat.Prime 2) := ⟨by decide⟩

/-! ## 有限层的分母与部分周期 -/

/-- `Fintype.card (ZMod 2) = 2`。 -/
theorem card_zmod_two : Fintype.card (ZMod 2) = 2 := by simp

/-- `θ` 的两种实现一致：`OmegaGen.thetaG (ZMod 2) = thetaInf`。 -/
theorem thetaG_zmod_two_eq : OmegaGen.thetaG (ZMod 2) = thetaInf := rfl

/-- Carlitz 对数分母作为乘积：`∏_{j<N}(θ − θ^{2^{j+1}})`。 -/
noncomputable def carlitzLProd (N : ℕ) : KInf :=
  ∏ j ∈ Finset.range N, (thetaInf - thetaInf ^ (2 ^ (j + 1)))

/-- `carlitzLProd` 与一般 `q = 2` 的 `carlitzLGen` 一致。 -/
theorem carlitzLGen_zmod_two_eq_prod (N : ℕ) :
    OmegaGen.carlitzLGen (ZMod 2) N = carlitzLProd N := by
  induction N with
  | zero => simp [carlitzLProd, OmegaGen.carlitzLGen_zero]
  | succ N ih =>
      rw [OmegaGen.carlitzLGen_succ, ih]
      unfold carlitzLProd
      rw [Finset.prod_range_succ, card_zmod_two, thetaG_zmod_two_eq]
      ring

/-- `carlitzProd`（`θ^{2^i} − θ` 的乘积）等于 `carlitzLProd`（特征 2 下差号可换）。 -/
theorem carlitzProd_eq_carlitzLProd (N : ℕ) :
    carlitzProd N = carlitzLProd N := by
  unfold carlitzProd carlitzLProd
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]

/-- **有限层 `ω_N` 的对数分母形式**：`ω_N = L_N·u^{2^{N+1}−2}`。 -/
theorem omegaPart_eq_carlitzLGen (N : ℕ) :
    omegaPart N = OmegaGen.carlitzLGen (ZMod 2) N * uInf ^ (2 ^ (N + 1) - 2) := by
  rw [omegaPart_eq, carlitzProd_eq_carlitzLProd, ← carlitzLGen_zmod_two_eq_prod]

/-- `(u^m)⁻¹ = θ^m`。 -/
theorem inv_uInf_pow (m : ℕ) : (uInf ^ m)⁻¹ = thetaInf ^ m := by
  rw [← inv_pow]
  rfl

/-- 逆的乘法公式：`(a⁻¹^2·(L·a⁻¹^m))⁻¹ = a^{m+2}·L⁻¹`。 -/
theorem inv_mul_pow_eq {K : Type*} [Field K] (a L : K) (ha : a ≠ 0) (hL : L ≠ 0) (m : ℕ) :
    (a⁻¹ ^ 2 * (L * a⁻¹ ^ m))⁻¹ = a ^ (m + 2) * L⁻¹ := by
  field_simp
  rw [one_div, inv_pow, pow_add]
  rw [inv_mul_cancel_left₀ (pow_ne_zero m ha)]

/-- **部分周期显式式**：`π_N = θ^{2^{N+1}}/L_N`。 -/
theorem partialPeriod_eq_theta_pow (N : ℕ) :
    partialPeriod N
      = thetaInf ^ (2 ^ (N + 1)) * (OmegaGen.carlitzLGen (ZMod 2) N)⁻¹ := by
  have h2le : 2 ≤ 2 ^ (N + 1) := by
    have h : 1 < 2 ^ (N + 1) := Nat.one_lt_pow (by norm_num) (by omega)
    omega
  have hL : OmegaGen.carlitzLGen (ZMod 2) N ≠ 0 :=
    OmegaGen.carlitzLGen_ne_zero (ZMod 2) N
  rw [partialPeriod, omegaPart_eq_carlitzLGen]
  rw [show uInf = thetaInf⁻¹ from by rw [thetaInf, inv_inv]]
  rw [inv_mul_pow_eq thetaInf (OmegaGen.carlitzLGen (ZMod 2) N) thetaInf_ne_zero hL
    (2 ^ (N + 1) - 2)]
  rw [show 2 ^ (N + 1) - 2 + 2 = 2 ^ (N + 1) from Nat.sub_add_cancel h2le]

/-! ## 伸缩和 -/

/-- **伸缩和**：`Σ_{m=0}^{N} θ^{2^m+1}/L_m = θ^{2^{N+1}}/L_N`。 -/
theorem sum_range_theta_pow_eq (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1),
        thetaInf ^ (2 ^ m + 1) * (OmegaGen.carlitzLGen (ZMod 2) m)⁻¹)
      = thetaInf ^ (2 ^ (N + 1)) * (OmegaGen.carlitzLGen (ZMod 2) N)⁻¹ := by
  induction N with
  | zero => simp [OmegaGen.carlitzLGen_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, OmegaGen.carlitzLGen_succ, card_zmod_two,
        thetaG_zmod_two_eq]
      -- 记 `a = θ`，`b = θ^{2^{N+1}}`，`L = L_N`；两边同乘 `(a − b)·L`
      have hfac : thetaInf - thetaInf ^ (2 ^ (N + 1)) ≠ 0 := by
        refine sub_ne_zero.mpr ?_
        have hne : thetaInf ^ (2 ^ (N + 1)) ≠ thetaInf := by
          have := OmegaGen.thetaG_pow_ne (F := ZMod 2) (N + 1) (by omega)
          rw [card_zmod_two, thetaG_zmod_two_eq] at this
          exact this
        exact Ne.symm hne
      have hL : OmegaGen.carlitzLGen (ZMod 2) N ≠ 0 :=
        OmegaGen.carlitzLGen_ne_zero (ZMod 2) N
      refine mul_right_cancel₀ (mul_ne_zero hfac hL) ?_
      field_simp
      rw [CharTwo.sub_eq_add]
      rw [show 2 ^ (N + 2) = 2 ^ (N + 1) + 2 ^ (N + 1) by
        rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
        ring]
      rw [pow_add]
      ring_nf
      rw [show (2 : KInf) = 0 from CharP.cast_eq_zero KInf 2]
      simp

/-! ## 取极限：`π̃ = θ·log_C θ` -/

/-- `log_C(θ)` 的求和项可和（`v θ = exp 1`）。 -/
theorem summable_logCarlitzEval_thetaInf :
    Summable (fun n : ℕ =>
      thetaInf ^ (2 ^ n) * (OmegaGen.carlitzLGen (ZMod 2) n)⁻¹) := by
  have hv : Valued.v thetaInf = (WithZero.exp 1 : WithZero (Multiplicative ℤ)) := v_thetaInf
  have h := OmegaGen.summable_logCarlitzEval (F := ZMod 2) (z := thetaInf) (m := 1) hv
    (le_refl 1)
  simpa [card_zmod_two, thetaG_zmod_two_eq] using h

/-- **伸缩和的极限**：`Σ_{m=0}^{N} θ^{2^m+1}/L_m → θ·log_C θ`。 -/
theorem tendsto_sum_range_theta_pow :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1),
        thetaInf ^ (2 ^ m + 1) * (OmegaGen.carlitzLGen (ZMod 2) m)⁻¹) atTop
      (𝓝 (thetaInf * OmegaGen.logCarlitzEval (ZMod 2) thetaInf)) := by
  have hg : Summable (fun n : ℕ =>
      thetaInf ^ (2 ^ n + 1) * (OmegaGen.carlitzLGen (ZMod 2) n)⁻¹) := by
    refine (summable_logCarlitzEval_thetaInf.mul_left thetaInf).congr (fun n => ?_)
    rw [← mul_assoc, ← pow_succ']
  have hpartial := (tendsto_add_atTop_iff_nat (f := fun k : ℕ => ∑ m ∈ Finset.range k,
      thetaInf ^ (2 ^ m + 1) * (OmegaGen.carlitzLGen (ZMod 2) m)⁻¹) 1).mpr
    hg.hasSum.tendsto_sum_nat
  have htsum : (∑' n : ℕ,
      thetaInf ^ (2 ^ n + 1) * (OmegaGen.carlitzLGen (ZMod 2) n)⁻¹)
      = thetaInf * OmegaGen.logCarlitzEval (ZMod 2) thetaInf := by
    rw [OmegaGen.logCarlitzEval]
    rw [show (∑' n : ℕ,
        thetaInf ^ (Fintype.card (ZMod 2) ^ n) * (OmegaGen.carlitzLGen (ZMod 2) n)⁻¹)
        = ∑' n : ℕ,
          thetaInf ^ (2 ^ n) * (OmegaGen.carlitzLGen (ZMod 2) n)⁻¹ from
      tsum_congr (fun n => by rw [card_zmod_two])]
    rw [← Summable.tsum_mul_left thetaInf summable_logCarlitzEval_thetaInf]
    apply tsum_congr
    intro n
    rw [← mul_assoc, ← pow_succ']
  rw [htsum] at hpartial
  exact hpartial

/-- **周期–对数恒等式**：`π̃ = θ·log_C θ`。 -/
theorem carlitzPeriod_eq_thetaInf_mul_logCarlitzEval :
    carlitzPeriod = thetaInf * OmegaGen.logCarlitzEval (ZMod 2) thetaInf := by
  have h1 : Tendsto partialPeriod atTop (𝓝 carlitzPeriod) := tendsto_partialPeriod
  have h2 : Tendsto partialPeriod atTop
      (𝓝 (thetaInf * OmegaGen.logCarlitzEval (ZMod 2) thetaInf)) := by
    have hseq : partialPeriod = fun N : ℕ => ∑ m ∈ Finset.range (N + 1),
        thetaInf ^ (2 ^ m + 1) * (OmegaGen.carlitzLGen (ZMod 2) m)⁻¹ := by
      funext N
      rw [partialPeriod_eq_theta_pow, ← sum_range_theta_pow_eq]
    rw [hseq]
    exact tendsto_sum_range_theta_pow
  exact tendsto_nhds_unique h1 h2

end Omega
end Positive
end FormalDerivativeSchanuel
