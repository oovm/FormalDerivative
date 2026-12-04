import FormalDerivativeRiemann.KummerCubicXmNonSplit
import FormalDerivativeRiemann.TowerGen

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `F_{q²}` 上两个三次特征的 Frobenius 关系（逻辑块 S52）

`q ≡ 2 (mod 3)` 时，在 `K₂=F_{q²}` 上 `q ≡ −1 (mod 3)`。
对任意 `ψ ∈ Xm(K₂,3)`，在单位群上

`ψ^q = ψ² = ψ⁻¹`。

这是 Frobenius 共轭的特征层形式；后续与 `kummerRes` 的结式映射结合，
给出两个 L 因子相同（而不是 BQ 逐项“范数到 F_q 后相同”）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- `q≡2 mod3` 时 `q % 3 = 2`。 -/
theorem card_mod_three_eq_two_of_not_dvd {q : ℕ} (hq : q % 3 = 2) : q % 3 = 2 := hq

/-- **特征幂关系**：`ψ^q = ψ²`（`q=#F`，`ψ` 定义在 `F_{q²}` 上）。 -/
theorem Xm_pow_card_eq_sq {ψ : Xm (FiniteField.Extension F p 2) 3}
    (hq : Fintype.card F % 3 = 2) : ψ.1 ^ Fintype.card F = ψ.1 ^ 2 := by
  classical
  apply MulChar.ext
  intro u
  have hψ3 : ψ.1 ^ 3 = 1 := ψ.2
  have hval3 : ∀ v : (FiniteField.Extension F p 2)ˣ, ψ.1 v ^ 3 = 1 := by
    intro v
    calc ψ.1 v ^ 3 = (ψ.1 ^ 3) v := (MulChar.pow_apply' ψ.1 (by norm_num) v).symm
      _ = (1 : MulChar (FiniteField.Extension F p 2)ˣ ℂ) v := by rw [hψ3]
      _ = 1 := MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨v⁻¹, mul_inv_cancel v⟩)
  have hqmod : Fintype.card F % 3 = 2 := hq
  have hpow : ψ.1 u ^ Fintype.card F = ψ.1 u ^ 2 := by
    have h3 := hval3 u
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    -- 把指数写成 `3a+2`
    obtain ⟨a, ha⟩ : ∃ a, Fintype.card F = 3 * a + 2 := ⟨Fintype.card F / 3, by
      have hdiv := Nat.div_add_mod (Fintype.card F) 3
      rw [hqmod] at hdiv
      omega⟩
    rw [ha, pow_add, pow_mul, h3]
    simp
  calc (ψ.1 ^ Fintype.card F) u = ψ.1 u ^ Fintype.card F :=
      MulChar.pow_apply' ψ.1 (by omega) u
    _ = ψ.1 u ^ 2 := hpow
    _ = (ψ.1 ^ 2) u := (MulChar.pow_apply' ψ.1 (by norm_num) u).symm

end Kummer
end FormalDerivativeRiemann
