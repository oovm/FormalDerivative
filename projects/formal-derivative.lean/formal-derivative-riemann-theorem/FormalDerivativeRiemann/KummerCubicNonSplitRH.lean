import FormalDerivativeRiemann.KummerCubicRHGenAll
import FormalDerivativeRiemann.KummerCubicEvenPowerSum

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的候选 ζ 分子及其 RH（逻辑块 S50）

`q ≡ 2 (mod 3)` 时底域没有非平凡三次特征。真实曲线 ζ 的正确分子不是
S40 的空乘积，而应是 `F_{q²}` 上两个非平凡特征 L 因子的偶次替换：

`L_even(u) = ∏_{ψ≠1 over F_{q²}} L_ψ(u²)`。

本文件先证明这个候选分子的全部零点满足底域临界线：
若 `L_ψ(u₀²)=0`，S38 在 `K₂=F_{q²}` 上给 `‖u₀²‖² = (q²)⁻¹`，
故 `‖u₀‖² = q⁻¹`。剩余的“候选 = 真实曲线 ζ 的分子”由 S49 的逐层幂和
经 Newton 唯一性识别（S51）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- 非分裂底域的偶次替换分子：`∏ψ Lψ(u²)`。 -/
noncomputable def cubicKummerEvenNum (D : F[X]) (d : ℕ) (u : ℂ) : ℂ :=
  ∏ ψ ∈ (Finset.univ : Finset (Xm (FiniteField.Extension F p 2) 3)).erase
      (oneXm (FiniteField.Extension F p 2) 3),
    (LpolyGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d).eval (u ^ 2)

/-- **候选分子的零点模长**：`L_even(u)=0` ⇒ `‖u‖²=q⁻¹`。 -/
theorem cubicKummerEvenNum_zero_RH {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {u : ℂ} (hu : cubicKummerEvenNum (p := p) D d u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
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
  have hsep : D.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  have hsfK : Squarefree (D.map (algebraMap F K2)) :=
    PerfectField.separable_iff_squarefree.mp (by rwa [Polynomial.separable_map])
  obtain ⟨ψ, hψs, hψ0⟩ := Finset.prod_eq_zero_iff.mp hu
  rw [Finset.mem_erase] at hψs
  have hψ1 : ψ.1 ≠ 1 := fun h1 => hψs.1 (Subtype.ext h1)
  have hroot : ‖u ^ 2‖ ^ 2 = (Fintype.card K2 : ℝ)⁻¹ :=
    LpolyGenR_root_normSq_cubic_squarefree_all p hDKmonic hDKdeg hd2 hdmod hp3 hsfK hψ1 hψ0
  rw [hcardK2, Nat.cast_pow] at hroot
  have hnorm2 : ‖u ^ 2‖ = ‖u‖ ^ 2 := norm_pow u 2
  rw [hnorm2] at hroot
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  -- `‖u²‖² = ‖u‖⁴ = q⁻²`，故 `‖u‖² = q⁻¹`
  have h4 : ‖u‖ ^ 4 = (Fintype.card F : ℝ)⁻¹ ^ 2 := by
    calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
      _ = ((Fintype.card F : ℝ) ^ 2)⁻¹ := hroot
      _ = (Fintype.card F : ℝ)⁻¹ ^ 2 := by rw [inv_pow]
  have hnonneg : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hqinv : 0 ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  nlinarith [sq_nonneg (‖u‖ ^ 2 - (Fintype.card F : ℝ)⁻¹)]

/-- **临界线形式**：`u = q^{-s}` 为候选零点 ⇒ `Re s = 1/2`。 -/
theorem cubicKummerEvenNum_critical_line {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {u s : ℂ} (hu : cubicKummerEvenNum (p := p) D d u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (cubicKummerEvenNum_zero_RH hD hdeg hd2 hdmod hp3 hsf hu) hs

end Kummer
end FormalDerivativeRiemann
