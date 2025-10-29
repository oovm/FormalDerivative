import FormalDerivativeSchanuel.Positive.OmegaHalfVal
import FormalDerivativeSchanuel.Positive.OmegaSeries

/-!
# `embedHalf` 的序与赋值（25 号 · 商级数收敛的度量，q = 2）

`embedHalf : k∞ → H` 是值群嵌入 `ℤ ↪ ℚ` 诱导的 Hahn 级数嵌入。本块把
`k∞` 上的赋值信息搬到 `H`：

* `embedHalf_order_of_ne`：`order (embedHalf x) = order x`（系数不动、值群嵌入保序）；
* `v_embedHalf_of_ne`：`v (embedHalf x) = exp(−x.order)`；
* `v_eq_exp_neg_order`：`k∞` 中同样有 `v x = exp(−order x)`；
* `v_embedHalf_thetaInf_pow`：`v(embedHalf (θ^{2^i})) = exp(2^i)`。

这些公式是下一步商级数 `q_k = Σ_{j>k} a_j c^{j−k−1}`（`c = θ^{2^i}`）收敛的
度量输入：`v(a_j c^{j−k−1}) ≤ exp(2 − 2^{j+1} + 2^i (j−k−1)) → 0`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries

/-! ## `embedHalf` 的序 -/

/-- `embedHalf` 的值群嵌入 `ℤ ↪o ℚ`。 -/
noncomputable def embedHalfOrderEmb : ℤ ↪o ℚ :=
  { toFun := ⇑intToRatHom, inj' := intToRatHom_injective,
    map_rel_iff' := by
      intro a b
      show (intToRatHom a : ℚ) ≤ intToRatHom b ↔ a ≤ b
      exact intToRatHom_le_iff a b }

/-- `embedHalf` 就是值群嵌入后的 `embDomain`。 -/
theorem embedHalf_eq_embDomain (x : KInf) :
    embedHalf x = HahnSeries.embDomain embedHalfOrderEmb x := by
  rw [embedHalf, HahnSeries.embDomainRingHom_apply]
  congr 1

/-- `embedHalf` 保持非零。 -/
theorem embedHalf_ne_zero {x : KInf} (hx : x ≠ 0) : embedHalf x ≠ 0 := by
  intro h
  rw [embedHalf_eq_embDomain] at h
  exact hx (HahnSeries.embDomain_injective (by simpa using h))

/-- **`embedHalf` 的序公式**：`order (embedHalf x) = order x`（`x ≠ 0`）。 -/
theorem embedHalf_order_of_ne {x : KInf} (hx : x ≠ 0) :
    (embedHalf x).order = intToRatHom x.order := by
  have hx' : embedHalf x ≠ 0 := embedHalf_ne_zero hx
  have hcoe : ((embedHalf x).order : WithTop ℚ) = (intToRatHom x.order : WithTop ℚ) := by
    calc ((embedHalf x).order : WithTop ℚ)
        = (embedHalf x).orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hx'
      _ = WithTop.map embedHalfOrderEmb x.orderTop := by
          rw [embedHalf_eq_embDomain]
          exact HahnSeries.orderTop_embDomain
      _ = (intToRatHom x.order : WithTop ℚ) := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.map_coe]
          rfl
  exact WithTop.coe_injective hcoe

/-- **`embedHalf` 的赋值公式**：`v(embedHalf x) = exp(−x.order)`（`x ≠ 0`）。 -/
theorem v_embedHalf_of_ne {x : KInf} (hx : x ≠ 0) :
    Valued.v (embedHalf x) = WithZero.exp (-(intToRatHom x.order)) := by
  rw [valued_v_eq_hVal]
  change hValFun (embedHalf x) = WithZero.exp (-(intToRatHom x.order))
  rw [hValFun_apply_of_ne (embedHalf_ne_zero hx), embedHalf_order_of_ne hx]

/-! ## `k∞` 中赋值与序的关系 -/

/-- **`k∞` 的赋值即负的最小指数**：`v x = exp(−order x)`（`x ≠ 0`）。 -/
theorem v_eq_exp_neg_order {x : KInf} (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (-(x.order)) := by
  have hx0 : Valued.v x ≠ 0 := by
    intro h
    exact hx ((Valuation.zero_iff (Valued.v : Valuation KInf (WithZero (Multiplicative ℤ)))).mp h)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨WithZero.log (Valued.v x), (WithZero.exp_log hx0).symm⟩
  have hle : Valued.v x ≤ WithZero.exp (-(x.order)) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order hn
  have hgt : ¬ (Valued.v x ≤ WithZero.exp (-(x.order + 1))) := by
    intro hcon
    have hcoeff : x.coeff x.order = 0 := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at hcon
      exact hcon x.order (by omega)
    exact hx (HahnSeries.coeff_order_eq_zero.mp hcoeff)
  rw [hk] at hle hgt
  rw [WithZero.exp_le_exp] at hle
  have hk2 : -(x.order) - 1 < k := by
    by_contra h'
    exact hgt (WithZero.exp_le_exp.mpr (by omega))
  have hkfinal : k = -(x.order) := by omega
  rw [hk, hkfinal]

/-! ## 具体单项式的赋值 -/

/-- `v(embedHalf (u^m)) = exp(−m)`。 -/
theorem v_embedHalf_uInf_pow (m : ℕ) :
    Valued.v (embedHalf (uInf ^ m)) = WithZero.exp (-(m : ℚ)) := by
  have hx : (uInf ^ m : KInf) ≠ 0 := pow_ne_zero m uInf_ne_zero
  have hord : (uInf ^ m : KInf).order = (m : ℤ) := by
    rw [uInf_pow, HahnSeries.order_single one_ne_zero]
  rw [v_embedHalf_of_ne hx, hord]
  congr 1

/-- **`v(embedHalf (θ^{2^i})) = exp(2^i)`**（零点处的“值”增长）。 -/
theorem v_embedHalf_thetaInf_pow (i : ℕ) :
    Valued.v (embedHalf (thetaInf ^ (2 ^ i))) = WithZero.exp ((2 ^ i : ℕ) : ℚ) := by
  have hx : (thetaInf ^ (2 ^ i) : KInf) ≠ 0 := pow_ne_zero _ thetaInf_ne_zero
  have hord : (thetaInf ^ (2 ^ i) : KInf).order = (-(2 ^ i) : ℤ) := by
    rw [thetaInf_pow_eq, HahnSeries.order_single one_ne_zero]
  rw [v_embedHalf_of_ne hx, hord]
  congr 1
  simp only [intToRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  ring

/-! ## `omegaCoeff` 在 `H` 中的赋值界 -/

/-- **`omegaCoeff` 在 `H` 中的赋值界**：`v(embedHalf a_j) ≤ exp(2 − 2^{j+1})`。 -/
theorem v_embedHalf_omegaCoeff_le (j : ℕ) :
    Valued.v (embedHalf (omegaCoeff j))
      ≤ WithZero.exp ((2 : ℚ) - (2 : ℚ) ^ (j + 1)) := by
  by_cases h : omegaCoeff j = 0
  · rw [h, map_zero, map_zero]
    exact zero_le
  · have hK : Valued.v (omegaCoeff j) ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (j + 1)) :=
      v_omegaCoeff_le j
    rw [v_eq_exp_neg_order h] at hK
    have hb : -(omegaCoeff j).order ≤ (2 : ℤ) - (2 : ℤ) ^ (j + 1) :=
      WithZero.exp_le_exp.mp hK
    rw [v_embedHalf_of_ne h]
    apply WithZero.exp_le_exp.mpr
    have hcast : intToRatHom (omegaCoeff j).order = ((omegaCoeff j).order : ℚ) := by
      simp [intToRatHom]
    rw [hcast]
    have h1 : ((2 : ℤ) - (2 : ℤ) ^ (j + 1) : ℚ) = (2 : ℚ) - (2 : ℚ) ^ (j + 1) := by
      push_cast
      ring
    calc -((omegaCoeff j).order : ℚ)
        = ((-(omegaCoeff j).order : ℤ) : ℚ) := by push_cast; ring
      _ ≤ ((2 : ℤ) - (2 : ℤ) ^ (j + 1) : ℚ) := by exact_mod_cast hb
      _ = (2 : ℚ) - (2 : ℚ) ^ (j + 1) := h1

end Omega
end Positive
end FormalDerivativeSchanuel
