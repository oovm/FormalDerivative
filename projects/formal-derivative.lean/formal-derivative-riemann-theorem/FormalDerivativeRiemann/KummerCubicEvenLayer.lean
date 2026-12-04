import FormalDerivativeRiemann.KummerPointTowerGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的偶数层点数误差（逻辑块 S45）

`q ≡ 2 (mod 3)` 时，`K₂ = F_{q²}` 含本原三次单位根。对任意 `r ≥ 1`，
令 `L = K₂^{(r)}`（`#L = q^{2r}`）。G5b 的点数–BQ 桥在 `K₂` 上给出

`N_aff^{(2r)}(D) − q^{2r}
  = Σ_{ψ ≠ 1 over K₂} BQ(kummerRes ψ D_{K₂}) r`，

左边经 S44 的塔层定理正是底域第 `2r` 层的仿射点数
（`F^{(2r)} = F_{q^{2r}}`）。因此：

* 奇数层误差为 `0`（S43）；
* 偶数层误差完全由 `F_{q²}` 上的两个三次特征控制。

这正是修复 S40 漏项所需的逐层读数：底域没有非平凡三次特征，
但二次扩域有，不能用空乘积代替整条曲线的 zeta。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- `q ≡ 2 (mod 3)` ⇒ `3 ∣ q² − 1`。 -/
theorem three_dvd_sq_sub_one_of_mod_two {q : ℕ} (hq : q % 3 = 2) : 3 ∣ q ^ 2 - 1 := by
  have hmod : q ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod, hq]
  have hdiv := Nat.div_add_mod (q ^ 2) 3
  rw [hmod] at hdiv
  exact ⟨q ^ 2 / 3, by omega⟩

/-- **偶数层误差公式**：`q = #F ≡ 2 (mod 3)`、`r ≥ 1` 时，
底域第 `2r` 层的仿射点数减 `q^{2r}` 等于 `F_{q²}` 上两个非平凡
三次特征的 `BQ_r` 之和。 -/
theorem NaffK_three_even_layer (hq : Fintype.card F % 3 = 2)
    (r : ℕ) [NeZero r] (D : F[X]) :
    (NaffK (F := FiniteField.Extension F p (2 * r)) 3
        (D.map (algebraMap F (FiniteField.Extension F p (2 * r)))) : ℂ)
      - ((Fintype.card F : ℂ) ^ (2 * r))
      = ∑ ψ ∈ (Finset.univ : Finset (Xm (FiniteField.Extension F p 2) 3)).erase
          (oneXm (FiniteField.Extension F p 2) 3),
          BQ (kummerRes ψ.1 (D.map (algebraMap F (FiniteField.Extension F p 2)))) r := by
  classical
  have h2 : NeZero (2 : ℕ) := ⟨by norm_num⟩
  let K2 := FiniteField.Extension F p 2
  let L := FiniteField.Extension K2 p r
  have hcardK2 : Fintype.card K2 = Fintype.card F ^ 2 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p 2,
      ← Nat.card_eq_fintype_card]
  have hq2dvd : 3 ∣ Fintype.card K2 - 1 := by
    rw [hcardK2]
    exact three_dvd_sq_sub_one_of_mod_two hq
  have hmK2 : 3 ∣ Fintype.card K2ˣ := by
    rw [Fintype.card_units]
    exact hq2dvd
  have hcardL : Fintype.card L = Fintype.card K2 ^ r := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := K2) p r,
      ← Nat.card_eq_fintype_card]
  have hcardLq : Fintype.card L = Fintype.card F ^ (2 * r) := by
    rw [hcardL, hcardK2, ← pow_mul]
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hbridge := kummer_pointError_eq_sum_BQ (k := K2) (K := L)
    (m := 3) (D := D.map (algebraMap F K2)) hmK2 (by norm_num) hr1 hcardL
  have htower := NaffK_tower_eq_gen (k := F) (p := p) K2 hcardK2 r 3 (D := D)
  rw [htower] at hbridge
  rw [hcardLq] at hbridge
  simpa only [Nat.cast_pow] using hbridge

end Kummer
end FormalDerivativeRiemann
