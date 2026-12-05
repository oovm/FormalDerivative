import FormalDerivativeSchanuel.Positive.PellarinForwardIteration
import Mathlib.Algebra.Ring.Equiv

/-!
# 沿 q-Frobenius 轨道的 Pellarin 有限展开

设 `φ` 为 q 次 Frobenius，`σ=φ⁻¹`，且 `t` 与固定系数 `d_i` 在 `φ` 下不变。
若原始归一化关系为

`c=(t-θ)σ(c)-(t-θ)Σ_i d_iσ(β_i)`,

则施加 `φ^{h+1}` 得到

`φ^{h+1}c=(t-φ^{h+1}θ)(φ^h c-Σ_i d_iφ^hβ_i)`.

从而

`φ^h c=φ^{h+1}c/(t-φ^{h+1}θ)+Σ_i d_iφ^hβ_i`,

代入 `PellarinForward.iterate_linear_eq_sum` 即得式 (8) 的有限形式。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinOrbit

open FormalDerivativeSchanuel.Positive.PellarinForward

variable {U : Type*} [Field U]
variable {ι : Type*} [Fintype ι]

theorem iterate_map_sub (φ : U ≃+* U) (h : ℕ) (x y : U) :
    φ^[h] (x - y) = φ^[h] x - φ^[h] y := by
  induction h with
  | zero => rfl
  | succ h ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sub]

theorem iterate_map_sum (φ : U ≃+* U) (h : ℕ) (s : Finset ι) (f : ι → U) :
    φ^[h] (∑ i ∈ s, f i) = ∑ i ∈ s, φ^[h] (f i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sum]

/-- `φ^{h+1}(φ.symm x)=φ^h x`。 -/
theorem iterate_succ_symm (φ : U ≃+* U) (h : ℕ) (x : U) :
    φ^[h + 1] (φ.symm x) = φ^[h] x := by
  induction h with
  | zero => exact φ.apply_symm_apply x
  | succ h ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

/-- 沿轨道的一步除法递推。 -/
theorem orbit_step (φ : U ≃+* U) (t θ c : U) (d β : ι → U)
    (ht : φ t = t) (hd : ∀ i, φ (d i) = d i)
    (heq : c = (t - θ) * φ.symm c - (t - θ) * ∑ i, d i * φ.symm (β i))
    (h : ℕ) (hpole : t - φ^[h + 1] θ ≠ 0) :
    φ^[h] c = φ^[h + 1] c / (t - φ^[h + 1] θ)
      + ∑ i, d i * φ^[h] (β i) := by
  have hmap := congrArg (fun x => φ^[h + 1] x) heq
  simp only [iterate_map_mul, iterate_map_sub, iterate_map_sum] at hmap
  rw [iterate_succ_symm φ h c] at hmap
  have htiter : φ^[h + 1] t = t := by
    induction h + 1 with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ht]
  rw [htiter] at hmap
  have hterm (i : ι) :
      φ^[h + 1] (d i) * φ^[h + 1] (φ.symm (β i)) =
        d i * φ^[h] (β i) := by
    have hdi : φ^[h + 1] (d i) = d i := by
      induction h + 1 with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih, hd i]
    rw [hdi, iterate_succ_symm]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hmap
  rw [hmap]
  field_simp [hpole]
  ring

/-- 沿 q-Frobenius 轨道的完整有限展开。 -/
theorem iterate_linear_eq_sum_orbit (φ : U ≃+* U) (t θ c : U) (d β : ι → U)
    (ht : φ t = t) (hd : ∀ i, φ (d i) = d i)
    (heq : c = (t - θ) * φ.symm c - (t - θ) * ∑ i, d i * φ.symm (β i))
    (hpole : ∀ h, t - φ^[h + 1] θ ≠ 0) (k : ℕ) :
    c = (∑ i, d i * ∑ h ∈ Finset.range k,
        φ^[h] (β i) / denom t (fun h => φ^[h] θ) h)
      + φ^[k] c / denom t (fun h => φ^[h] θ) k := by
  let θs : ℕ → U := fun h => φ^[h] θ
  let βs : ℕ → ι → U := fun h i => φ^[h] (β i)
  let cs : ℕ → U := fun h => φ^[h] c
  have hstep : ∀ h, cs h = cs (h + 1) / (t - θs (h + 1))
      + ∑ i, d i * βs h i := by
    intro h
    exact orbit_step φ t θ c d β ht hd heq h (hpole h)
  exact iterate_linear_eq_sum t θs cs d βs hpole hstep k

end PellarinOrbit
end Positive
end FormalDerivativeSchanuel
