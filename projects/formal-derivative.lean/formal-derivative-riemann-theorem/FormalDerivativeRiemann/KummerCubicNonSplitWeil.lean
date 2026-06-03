import FormalDerivativeRiemann.KummerCubicEvenPowerSum
import FormalDerivativeRiemann.KummerCubicRHGenAll

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的偶数层 Weil 误差界（逻辑块 S51）

在 `K₂=F_{q²}` 上，S38 给出每个非平凡三次特征的逆根 `‖β‖≤q`
（因为 `√#K₂=q`）。结合 S49 的幂和公式，底域第 `2r` 层满足

`|N_aff^{(2r)} − q^{2r}| ≤ 2(d−1) q^r`。

奇数层误差为 `0`（S43）。因此所有层的曲线点数都有 `O(√q^j)` 控制，
这是识别真实 ζ 分子并推出其根模长的解析输入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- `K₂=F_{q²}` 上的逐根上界：`‖β‖≤q`。 -/
theorem norm_alphaFamK_sq_le_q {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0)
    {ψ : Xm (FiniteField.Extension F p 2) 3} (hψ1 : ψ.1 ≠ 1)
    (i : Fin (RpolyK ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d).roots.toList.length) :
    ‖alphaFamK ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d i‖
      ≤ Fintype.card F := by
  let K2 := FiniteField.Extension F p 2
  have hcardK2 : Fintype.card K2 = Fintype.card F ^ 2 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p 2,
      ← Nat.card_eq_fintype_card]
  have hDKmonic : (D.map (algebraMap F K2)).Monic := hD.map (algebraMap F K2)
  have hDKdeg : (D.map (algebraMap F K2)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K2) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have h := norm_alphaFamK_le_sqrt_all p hDKmonic hDKdeg hd2 hdmod hp3 hψ1 i
  rw [hcardK2, Nat.cast_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at h
  exact h

/-- **偶数层 Weil 界**：`|N_aff^{(2r)}−q^{2r}| ≤ 2(d−1)q^r`。 -/
theorem even_layer_abs_error_le {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hq : Fintype.card F % 3 = 2)
    (r : ℕ) [NeZero r] :
    ‖(NaffK (F := FiniteField.Extension F p (2 * r)) 3
        (D.map (algebraMap F (FiniteField.Extension F p (2 * r)))) : ℂ)
      - ((Fintype.card F : ℂ) ^ (2 * r))‖
      ≤ ((2 * (d - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ r := by
  classical
  let K2 := FiniteField.Extension F p 2
  have hlayer := even_layer_eq_neg_sum_pow_roots (p := p) hD hdeg hd2 hdmod hq r
  rw [hlayer, norm_neg]
  calc ‖∑ ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3),
        ∑ β : Fin (RpolyK ψ (D.map (algebraMap F K2)) d).roots.toList.length,
          (alphaFamK ψ (D.map (algebraMap F K2)) d β) ^ r‖
      ≤ ∑ ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3),
          ‖∑ β : Fin (RpolyK ψ (D.map (algebraMap F K2)) d).roots.toList.length,
            (alphaFamK ψ (D.map (algebraMap F K2)) d β) ^ r‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3),
          ∑ β : Fin (RpolyK ψ (D.map (algebraMap F K2)) d).roots.toList.length,
            ‖(alphaFamK ψ (D.map (algebraMap F K2)) d β) ^ r‖ := by
        apply Finset.sum_le_sum
        intro ψ _
        exact norm_sum_le _ _
    _ ≤ ∑ ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3),
          ∑ _β : Fin (RpolyK ψ (D.map (algebraMap F K2)) d).roots.toList.length,
            (Fintype.card F : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro ψ hψ
        apply Finset.sum_le_sum
        intro β _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_alphaFamK_sq_le_q hD hdeg hd2 hdmod hp3 (by
            rw [Finset.mem_erase] at hψ
            exact fun h1 => hψ.1 (Subtype.ext h1)) β) r
    _ ≤ ∑ ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3),
          ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro ψ _
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fin]
        have hlen : (RpolyK ψ (D.map (algebraMap F K2)) d).roots.toList.length = d - 1 := by
          rw [Multiset.length_toList,
            card_roots_RpolyK ψ (D.map (algebraMap F K2)) (by omega : 1 ≤ d)]
        rw [hlen]
        simp only [nsmul_eq_mul]
        norm_cast
    _ = ((2 * (d - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ r := by
        have hcardNat : Nat.card (Xm K2 3) = 3 := by
          apply card_Xm (F := K2) _ (by norm_num)
          rw [Fintype.card_units]
          have hcardK2 : Fintype.card K2 = Fintype.card F ^ 2 := by
            rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p 2,
              ← Nat.card_eq_fintype_card]
          rw [hcardK2]
          exact three_dvd_sq_sub_one_of_mod_two hq
        have hcardXm : Fintype.card (Xm K2 3) = 3 := by
          rwa [Nat.card_eq_fintype_card] at hcardNat
        have hcard : ((Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardXm]
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

end Kummer
end FormalDerivativeRiemann
