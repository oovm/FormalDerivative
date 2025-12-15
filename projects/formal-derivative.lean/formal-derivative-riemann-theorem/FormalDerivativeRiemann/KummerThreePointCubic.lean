import FormalDerivativeRiemann.KummerSplitVanishing

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `r = 3`、`m = 3` 恒等式的基础件（逻辑块 S3）

* `kummerChar_scale_prod_three`：`φ³ = 1` 时，三元乘积在缩放
  `g_i ↦ λ g_i`（`λ ≠ 0`）下不变：`φ(∏ λg_i) = φ(∏ g_i)`；
* `poly_eq_zero_of_three_roots`：次数 ≤ 2 的多项式若在三个互异点取零则恒为零
  （Vandermonde 单射性的核心）。

这两条是第五十九轮恒等式 `A_0 + A_1 + A_2 = 0` 机器化的基础。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **缩放不变性**：`φ³ = 1`、`c ≠ 0` 时 `φ((c·g₀)(c·g₁)(c·g₂)) = φ(g₀g₁g₂)`。 -/
theorem kummerChar_scale_prod_three {φ : MulChar kˣ ℂ} (hφ3 : φ ^ 3 = 1) {c : k} (hc : c ≠ 0)
    (g : Fin 3 → k) :
    kummerChar φ ((c * g 0) * ((c * g 1) * (c * g 2)))
      = kummerChar φ (g 0 * (g 1 * g 2)) := by
  have hφc : (kummerChar φ c) ^ 3 = 1 := by
    have h := DFunLike.congr_fun hφ3 (Units.mk0 c hc)
    rw [MulChar.pow_apply' φ (by norm_num) (Units.mk0 c hc),
      MulChar.one_apply (R := kˣ) (R' := ℂ) (x := Units.mk0 c hc)
        (isUnit_iff_exists_inv.mpr ⟨(Units.mk0 c hc)⁻¹, mul_inv_cancel _⟩)] at h
    have h3 : ((Units.mk0 c hc : kˣ) : k) = c := Units.val_mk0 hc
    have h2 : kummerChar φ c = φ (Units.mk0 c hc) := by
      simpa using kummerChar_apply_unit φ (Units.mk0 c hc)
    rw [h2]
    exact h
  have hprod : (c * g 0) * ((c * g 1) * (c * g 2)) = c ^ 3 * (g 0 * (g 1 * g 2)) := by
    ring
  rw [hprod, map_mul, map_pow, hφc, one_mul]

/-- **三点根引理**：次数 ≤ 2 的多项式若在三个互异点取零则恒为零。 -/
theorem poly_eq_zero_of_three_roots {p : k[X]} (hp : p.natDegree ≤ 2) {a b c : k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hc : p.eval c = 0) : p = 0 := by
  by_contra hp0
  have hcard : ({a, b, c} : Finset k).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hac, hab]
  have hmem : ∀ x ∈ ({a, b, c} : Finset k), x ∈ p.roots := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [Polynomial.mem_roots hp0]; exact ha
    · rw [Polynomial.mem_roots hp0]; exact hb
    · rw [Polynomial.mem_roots hp0]; exact hc
  have h3 : 3 ≤ p.roots.card := by
    have h1 : ({a, b, c} : Finset k).card ≤ p.roots.toFinset.card :=
      Finset.card_le_card (fun x hx => Multiset.mem_toFinset.mpr (hmem x hx))
    have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
    omega
  have h4 := Polynomial.card_roots' p
  omega

end Kummer
end FormalDerivativeRiemann
