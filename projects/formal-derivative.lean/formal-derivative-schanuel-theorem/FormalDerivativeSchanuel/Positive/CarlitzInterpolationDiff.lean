import FormalDerivativeSchanuel.Positive.CarlitzInterpolation

/-!
# Pellarin 插值的有限差分方程

在任意系数域 `U` 中，令 `α` 固定变量 `t` 并对 Carlitz 系数取 `q` 次根。
若 `α(θ^q)=θ`，则插值分母满足 `α(D_{i+1}) = (θ-t)D_i`，从而
`α(T_{i+1}) = T_i/(t-θ)`。本文件只证明有限有理函数恒等式；无穷级数的收敛、
亚纯延拓和极点留数由后续层处理。

根条件只要求沿 `θ`、`β` 的 q 幂轨道成立，不要求 `∀ x, α(x^q)=x`。
后者若与 `α(t)=t` 合用会错误地强制 `t^q=t`，因此不适用于独立变量 `t`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinDiff

variable {U : Type*} [Field U]
variable (q : ℕ) (α : U ≃+* U) (θ t β : U)

/-- `D_i(t) = ∏_{j=1}^i(θ^{q^j}-t)`，采用递归乘积便于取 `α`。 -/
noncomputable def denom (q : ℕ) (θ t : U) : ℕ → U
  | 0 => 1
  | i + 1 => denom q θ t i * (θ ^ (q ^ (i + 1)) - t)

/-- 第 `i` 个插值项 `(-1)^i β^{q^i}/D_i(t)`。 -/
noncomputable def term (q : ℕ) (θ t β : U) (i : ℕ) : U :=
  (-1 : U) ^ i * β ^ (q ^ i) * (denom q θ t i)⁻¹

/-- 从 `β` 开始的有限插值和。 -/
noncomputable def partialSum (q : ℕ) (θ t β : U) : ℕ → U
  | 0 => β
  | i + 1 => partialSum q θ t β i + term q θ t β (i + 1)

theorem denom_zero : denom q θ t 0 = 1 := rfl

theorem denom_succ (i : ℕ) :
    denom q θ t (i + 1) = denom q θ t i * (θ ^ (q ^ (i + 1)) - t) := rfl

theorem term_zero : term q θ t β 0 = β := by
  simp [term, denom]

theorem partialSum_succ (i : ℕ) :
    partialSum q θ t β (i + 1) = partialSum q θ t β i + term q θ t β (i + 1) := by
  simp [partialSum]

theorem denom_ne_zero (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (i : ℕ) :
    denom q θ t i ≠ 0 := by
  induction i with
  | zero => simp [denom_zero]
  | succ i ih =>
      rw [denom_succ, mul_ne_zero_iff]
      exact ⟨ih, sub_ne_zero.mpr (hpole i)⟩

/-- 由初始取根恒等式和环同态性得到整条 q 幂轨道的递推。 -/
theorem alpha_pow_succ_of_root (x : U) (hroot : α (x ^ q) = x) (i : ℕ) :
    α (x ^ (q ^ (i + 1))) = x ^ (q ^ i) := by
  induction i with
  | zero => simpa using hroot
  | succ i ih =>
      have hpow : x ^ (q ^ (i + 2)) = (x ^ (q ^ (i + 1))) ^ q := by
        rw [← pow_mul, pow_succ]
      rw [hpow, map_pow, ih, ← pow_mul, pow_succ]

/-- `α(θ^{q^{i+1}}) = θ^{q^i}`，其中 `q^0 = 1`（全局根旧接口）。 -/
theorem alpha_theta_pow_succ (hroot : ∀ x : U, α (x ^ q) = x) (i : ℕ) :
    α (θ ^ (q ^ (i + 1))) = θ ^ (q ^ i) :=
  alpha_pow_succ_of_root q α θ (hroot θ) i

/-- 分母的扭转：`α(D_{i+1}) = (θ-t)D_i`。 -/
theorem alpha_denom_succ (hθroot : α (θ ^ q) = θ) (hαt : α t = t) (i : ℕ) :
    α (denom q θ t (i + 1)) = (θ - t) * denom q θ t i := by
  induction i with
  | zero =>
      simp only [denom, mul_one, map_mul, map_one]
      rw [map_sub, alpha_pow_succ_of_root q α θ hθroot 0, hαt]
      ring
  | succ i ih =>
      change α (denom q θ t (i + 1) * (θ ^ (q ^ (i + 2)) - t))
        = (θ - t) * (denom q θ t i * (θ ^ (q ^ (i + 1)) - t))
      rw [map_mul, map_sub, ih,
        alpha_pow_succ_of_root q α θ hθroot (i + 1), hαt]
      ring

/-- 对 `i ≥ 1`，`α(β^{q^i}) = β^{q^{i-1}}`（全局根旧接口）。 -/
theorem alpha_beta_pow_succ (hroot : ∀ x : U, α (x ^ q) = x) (i : ℕ) :
    α (β ^ (q ^ (i + 1))) = β ^ (q ^ i) :=
  alpha_pow_succ_of_root q α β (hroot β) i

/-- **相邻项差分**：只需 `α(θ^q)=θ`、`α(β^q)=β`，且 `α(t)=t`。 -/
theorem alpha_term_succ_of_roots
    (hθroot : α (θ ^ q) = θ) (hβroot : α (β ^ q) = β) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0) (i : ℕ) :
    α (term q θ t β (i + 1)) = term q θ t β i / (t - θ) := by
  have hD := denom_ne_zero q θ t hpole
  have hθt : θ - t ≠ 0 := sub_ne_zero.mpr (fun h => htθ (by rw [← h]; ring))
  rw [term, term, map_mul, map_mul, map_pow, map_inv₀,
    alpha_pow_succ_of_root q α β hβroot i,
    alpha_denom_succ q α θ t hθroot hαt i]
  have hsign : α (-1 : U) = -1 := by rw [map_neg, map_one]
  rw [hsign]
  field_simp [hD i, hD (i + 1), hθt, htθ]
  ring

/-- 全局 q 次根假设下的相邻项差分（旧接口）。 -/
theorem alpha_term_succ
    (hroot : ∀ x : U, α (x ^ q) = x) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0) (i : ℕ) :
    α (term q θ t β (i + 1)) = term q θ t β i / (t - θ) :=
  alpha_term_succ_of_roots q α θ t β (hroot θ) (hroot β) hαt hpole htθ i

/-- **部分和的仿射方程**（初始根条件版本）。 -/
theorem mul_sub_alpha_partialSum_succ_of_roots
    (hθroot : α (θ ^ q) = θ) (hβroot : α (β ^ q) = β) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0) (N : ℕ) :
    (t - θ) * α (partialSum q θ t β (N + 1))
      = (t - θ) * α β + partialSum q θ t β N := by
  induction N with
  | zero =>
      change (t - θ) * α (β + term q θ t β 1) = (t - θ) * α β + partialSum q θ t β 0
      simp only [partialSum]
      rw [map_add, alpha_term_succ_of_roots q α θ t β
        hθroot hβroot hαt hpole htθ 0]
      change (t - θ) * (α β + term q θ t β 0 / (t - θ)) = (t - θ) * α β + β
      rw [mul_add, mul_div_cancel₀ _ htθ, term_zero]
  | succ N ih =>
      change (t - θ) * α (partialSum q θ t β (N + 1) + term q θ t β (N + 2))
        = (t - θ) * α β + partialSum q θ t β (N + 1)
      rw [map_add, mul_add,
        alpha_term_succ_of_roots q α θ t β hθroot hβroot hαt hpole htθ (N + 1)]
      calc
        (t - θ) * α (partialSum q θ t β (N + 1))
            + (t - θ) * (term q θ t β (N + 1) / (t - θ))
          = (t - θ) * α (partialSum q θ t β (N + 1))
              + term q θ t β (N + 1) := by
              rw [mul_div_cancel₀ _ htθ]
        _ = (t - θ) * α β + partialSum q θ t β N + term q θ t β (N + 1) := by
              rw [ih]
        _ = (t - θ) * α β + partialSum q θ t β (N + 1) := by
              rw [partialSum_succ]
              abel

/-- **部分和的仿射方程**（全局 q 次根旧接口）：
`(t-θ)α(S_{N+1}) = (t-θ)α(β)+S_N`。 -/
theorem mul_sub_alpha_partialSum_succ
    (hroot : ∀ x : U, α (x ^ q) = x) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0) (N : ℕ) :
    (t - θ) * α (partialSum q θ t β (N + 1))
      = (t - θ) * α β + partialSum q θ t β N :=
  mul_sub_alpha_partialSum_succ_of_roots q α θ t β
    (hroot θ) (hroot β) hαt hpole htθ N

end PellarinDiff
end Positive
end FormalDerivativeSchanuel
