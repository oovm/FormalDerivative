import FormalDerivativeRiemann.KummerCubicNonSplit
import FormalDerivativeRiemann.KummerTrivialChar

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的扭特征群（逻辑块 S48）

`q ≡ 2 (mod 3)` 时 `3 ∤ q−1`，故 `Xm(F,3)` 只有平凡特征；
而 `3 ∣ q²−1`，故 `#Xm(F_{q²},3) = 3`，删去平凡项后恰有两个特征。

这把 S40 的空乘积与 S45 的两个扩域特征精确对照起来。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open MulChar Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 三阶特征的非平凡取值有三阶。 -/
private lemma order_three_of_value {a : ℂ} (ha3 : a ^ 3 = 1) (ha1 : a ≠ 1) :
    orderOf a = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime ha3 ha1

/-- `φ ∈ Xm F 3` 在 `q≡2 mod3` 时必为平凡特征。 -/
theorem Xm_three_eq_one_of_card_mod_two (hq : Fintype.card F % 3 = 2)
    (φ : Xm F 3) : φ = oneXm F 3 := by
  classical
  have hnot : ¬ 3 ∣ Fintype.card Fˣ :=
    not_dvd_card_units_of_card_mod_three_two hq
  apply Subtype.ext
  apply MulChar.ext'
  intro u
  have hone_apply : ∀ u : Fˣ, (1 : MulChar Fˣ ℂ) u = 1 := fun u =>
    MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩)
  have hpow : φ.1 u ^ 3 = 1 := by
    calc φ.1 u ^ 3 = (φ.1 ^ 3) u := (MulChar.pow_apply' φ.1 (by norm_num) u).symm
      _ = (1 : MulChar Fˣ ℂ) u := by rw [φ.2]
      _ = 1 := hone_apply u
  by_cases hφu : φ.1 u = 1
  · change φ.1 u = (oneXm F 3).1 u
    simp only [oneXm]
    rw [hone_apply]
    exact hφu
  · have hord : orderOf (φ.1 u) = 3 := order_three_of_value hpow hφu
    have hdvd : 3 ∣ orderOf u := hord ▸ orderOf_map_dvd φ.1.toMonoidHom u
    exact absurd (hdvd.trans (orderOf_dvd_card (G := Fˣ))) hnot

/-- `q≡2 mod3` 时 `sK(F,3) = ∅`（S40 的乘积确实为空）。 -/
theorem sK_three_eq_empty_of_card_mod_two (hq : Fintype.card F % 3 = 2) :
    (Finset.univ : Finset (Xm F 3)).erase (oneXm F 3) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro φ hφ
  rw [Finset.mem_erase] at hφ
  exact hφ.1 (Xm_three_eq_one_of_card_mod_two hq φ)

end Kummer
end FormalDerivativeRiemann
