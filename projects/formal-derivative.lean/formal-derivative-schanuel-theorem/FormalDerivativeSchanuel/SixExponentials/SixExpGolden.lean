import FormalDerivativeSchanuel.SixExponentials.SixExpNumberField
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# 六指数定理：黄金比应用（基础部分）

第三十九个逻辑块：为蓝图第 4 节的黄金比应用准备 `φ = (1+√5)/2` 的初等性质。

* `phi_sq`：`φ² = φ + 1`；
* `one_lt_phi`：`1 < φ`；
* `irrational_phi`：`φ` 无理；
* `phi_pow_eq`：`φⁿ = u + v·φ`（`u v : ℕ`），且 `n ≥ 1` 时 `v ≥ 1`。

最后一条是“`φ` 的整数幂不可能是有理数”的来源，也是 `2, φ, 3` 乘法独立的
关键。`ℚ(√5)` 上的范数计算 `N(2)=4, N(φ)=-1, N(3)=9` 在这里用
`φ² = φ + 1` 的递推替代，结论相同。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 黄金比 `φ = (1+√5)/2`。 -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- `φ² = φ + 1`。 -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [phi]
  nlinarith

/-- `φ > 0`。 -/
theorem phi_pos : 0 < phi := by
  rw [phi]
  have h := Real.sqrt_nonneg 5
  linarith

/-- `φ > 1`。 -/
theorem one_lt_phi : 1 < phi := by
  rw [phi]
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

/-- `φ` 无理。 -/
theorem irrational_phi : Irrational phi := by
  rintro ⟨q, hq⟩
  have h5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
  apply h5
  refine ⟨2 * q - 1, ?_⟩
  have hcast : ((2 * q - 1 : ℚ) : ℝ) = 2 * (q : ℝ) - 1 := by push_cast; ring
  rw [hcast, hq, phi]
  field_simp
  ring

/-- `φⁿ = u + v·φ`，且 `n ≥ 1` 时系数 `v ≥ 1`。 -/
theorem phi_pow_eq (n : ℕ) :
    ∃ u v : ℕ, phi ^ n = (u : ℝ) + (v : ℝ) * phi ∧ (1 ≤ n → 1 ≤ v) := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by omega⟩
  | succ n ih =>
    obtain ⟨u, v, huv, hv⟩ := ih
    refine ⟨v, u + v, ?_, ?_⟩
    · rw [pow_succ, huv]
      have hsq := phi_sq
      push_cast
      nlinarith [hsq]
    · intro _
      have h1 : 1 ≤ u + v := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp only [pow_zero] at huv
          have hv0 : v = 0 := by
            by_contra hvne
            have h1 : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hvne
            nlinarith [one_lt_phi, phi_pos]
          subst hv0
          have hu : ((u : ℕ) : ℝ) = 1 := by simpa using huv.symm
          have hu' : u = 1 := by exact_mod_cast hu
          omega
        · have := hv hn
          omega
      exact h1

end SixExponentials
end FormalDerivativeSchanuel
