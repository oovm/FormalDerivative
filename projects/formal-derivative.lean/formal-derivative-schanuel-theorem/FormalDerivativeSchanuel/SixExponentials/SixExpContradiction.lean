import FormalDerivativeSchanuel.SixExponentials.SixExpCubeUpper
import FormalDerivativeSchanuel.SixExponentials.SixExpCubeLower

/-!
# 六指数定理：反设的最终矛盾

第三十七个逻辑块：把第 3.4 步的三件事接起来。

* `no_two_sided_bound`：幂型下界与负对数主项上界在 `k` 充分大时不相容；
* `sixDelta_log_lower_cube`：数域数据给出 `-C_lower·k^11 ≤ log|δ|`；
* `sixDelta_log_upper_cube`：同一 `δ` 满足 `log|δ| ≤ C_+·k^12 - ½k^12 log k`。

因为节点盒在 `D=k^3`、`S=k^2` 时刚好满足 `D² = S³`，每个 `k ≥ 2` 都能选到
严格递增的节点，所以数域数据本身不可能存在。
-/

open Finset Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 下界常数非负。 -/
theorem Clower_nonneg {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (A : ℕ) (Ba : ℝ) (hA : 1 ≤ A) (hBa : 1 ≤ Ba) :
    (0 : ℝ) ≤ Clower (E := E) A Ba := by
  rw [Clower]
  have h1 : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA)
  have h2 : 0 ≤ Real.log ((A : ℝ) * Ba) := by
    apply Real.log_nonneg
    have h1' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  have hfr : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have h3 : (0 : ℝ) ≤ (Module.finrank ℚ E : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by exact_mod_cast hfr
    linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- 数域数据与两条立方界不相容：反设六个指数值全代数会导出矛盾。 -/
theorem false_of_six_exp_data
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) (A : ℕ) {β : Fin 2 → Fin 3 → E} {Ba : ℝ}
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (hb : ∀ i j, IsIntegral ℤ (β i j)) (hA : 1 ≤ A) (hBa : 1 ≤ Ba)
    (hβnorm : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba)
    (hx : RatIndep2 x) (hy : RatIndep3 y) : False := by
  have hC₁ : (0 : ℝ) ≤ Clower (E := E) A Ba := Clower_nonneg A Ba hA hBa
  obtain ⟨K, hK⟩ := no_two_sided_bound (C₁ := Clower (E := E) A Ba) (C₂ := Cplus x y) hC₁
  obtain ⟨k, hkK, hk2⟩ : ∃ k : ℕ, K ≤ k ∧ 2 ≤ k := ⟨max K 2, le_max_left _ _, le_max_right _ _⟩
  have hkpos : 0 < k := by omega
  have hbox : k ^ 3 * k ^ 3 ≤ (k ^ 2) ^ 3 := by
    rw [← pow_add, ← pow_mul]
  have hD : 0 < k ^ 3 * k ^ 3 := Nat.mul_pos (pow_pos hkpos 3) (pow_pos hkpos 3)
  obtain ⟨a, nvec, ha, hnode⟩ := exists_strictMono_nodes hbox hy
  have hupper : Real.log |sixDelta x hD a| ≤
      Cplus x y * (k : ℝ) ^ 12 - (1 / 2) * (k : ℝ) ^ 12 * Real.log (k : ℝ) :=
    sixDelta_log_upper_cube (x := x) (y := y) hx hy hk2 ha hnode
  have hlower : -(Clower (E := E) A Ba * (k : ℝ) ^ 11) ≤
      Real.log |sixDelta x hD a| :=
    sixDelta_log_lower_cube (E := E) ι A hβ hb hA hBa hβnorm hx hy hk2 ha hnode
  exact hK k hkK _ hlower hupper

end SixExponentials
end FormalDerivativeSchanuel
