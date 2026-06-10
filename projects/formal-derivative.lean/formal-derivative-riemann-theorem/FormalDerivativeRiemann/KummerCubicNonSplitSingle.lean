import FormalDerivativeRiemann.KummerCubicNonSplitRH
import FormalDerivativeRiemann.KummerCubicFrobL

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的单因子候选 ζ 分子（逻辑块 S56）

S55 证明 `Lψ=Lψ²`，故 S50 的两因子乘积是平方。真实底域分子应取

`P_even(u) = Lψ(u²)`

（次数 `2(d−1)`，与亏格 `g=d−1` 的 zeta 分子次数 `2g` 一致）。
本文件证明其零点满足 `‖u‖²=q⁻¹`；最后的“逐层点数识别”由 S57 完成。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- 单个非平凡特征给出的底域候选分子 `Lψ(u²)`。 -/
noncomputable def cubicKummerEvenNumSingle
    (ψ : Xm (FiniteField.Extension F p 2) 3) (D : F[X]) (d : ℕ) (u : ℂ) : ℂ :=
  (LpolyGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d).eval (u ^ 2)

/-- **单因子候选分子的零点模长**：`‖u‖²=q⁻¹`。 -/
theorem cubicKummerEvenNumSingle_zero_RH {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {ψ : Xm (FiniteField.Extension F p 2) 3} (hψ1 : ψ.1 ≠ 1)
    {u : ℂ} (hu : cubicKummerEvenNumSingle (p := p) ψ D d u = 0) :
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
  have hroot : ‖u ^ 2‖ ^ 2 = (Fintype.card K2 : ℝ)⁻¹ :=
    LpolyGenR_root_normSq_cubic_squarefree_all p hDKmonic hDKdeg hd2 hdmod hp3 hsfK hψ1 hu
  rw [hcardK2, Nat.cast_pow] at hroot
  have h4 : ‖u‖ ^ 4 = (Fintype.card F : ℝ)⁻¹ ^ 2 := by
    calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
      _ = ‖u ^ 2‖ ^ 2 := by rw [norm_pow]
      _ = ((Fintype.card F : ℝ) ^ 2)⁻¹ := hroot
      _ = (Fintype.card F : ℝ)⁻¹ ^ 2 := by rw [inv_pow]
  have hnonneg : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hqinv : 0 ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hsq : (‖u‖ ^ 2) ^ 2 = ((Fintype.card F : ℝ)⁻¹) ^ 2 := by
    linarith
  exact (sq_eq_sq₀ hnonneg hqinv).mp hsq

/-- **临界线形式**。 -/
theorem cubicKummerEvenNumSingle_critical_line {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {ψ : Xm (FiniteField.Extension F p 2) 3} (hψ1 : ψ.1 ≠ 1)
    {u s : ℂ} (hu : cubicKummerEvenNumSingle (p := p) ψ D d u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (cubicKummerEvenNumSingle_zero_RH hD hdeg hd2 hdmod hp3 hsf hψ1 hu) hs

/-- S50 的两因子乘积等于单因子候选的平方。 -/
theorem cubicKummerEvenNum_eq_sq_single {D : F[X]} {d : ℕ}
    (hq : Fintype.card F % 3 = 2)
    {ψ : Xm (FiniteField.Extension F p 2) 3} (hψ : ψ.1 ≠ 1)
    (u : ℂ) :
    cubicKummerEvenNum (p := p) D d u
      = cubicKummerEvenNumSingle (p := p) ψ D d u ^ 2 := by
  classical
  let K2 := FiniteField.Extension F p 2
  have hcardK2' : Fintype.card K2 = Fintype.card F ^ 2 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p 2,
      ← Nat.card_eq_fintype_card]
  have hcardNat : Nat.card (Xm K2 3) = 3 := by
    apply card_Xm (F := K2) _ (by norm_num)
    rw [Fintype.card_units, hcardK2']
    exact three_dvd_sq_sub_one_of_mod_two hq
  have hcardXm : Fintype.card (Xm K2 3) = 3 := by
    rwa [Nat.card_eq_fintype_card] at hcardNat
  have hcard : ((Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3)).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardXm]
  have hψmem : ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3) :=
    Finset.mem_erase.mpr ⟨fun h => hψ (congrArg Subtype.val h), Finset.mem_univ _⟩
  have hψSqmem : XmSq ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have h2 : ψ.1 ^ 2 ≠ 1 := pow_two_ne_one_of_Xm ψ.1 hψ ψ.2 (by decide)
    exact h2 (congrArg Subtype.val h)
  have hne : ψ ≠ XmSq ψ := by
    intro h
    have hpow : ψ.1 ^ 2 = ψ.1 := congrArg Subtype.val h.symm
    have h12 : ψ.1 = 1 := by
      have hmul : ψ.1 * ψ.1 = ψ.1 * 1 := by simpa [pow_two] using hpow
      exact mul_left_cancel hmul
    exact hψ h12
  have hpaircard : ({ψ, XmSq ψ} : Finset (Xm K2 3)).card = 2 := by
    rw [Finset.card_pair hne]
  have hsubset : ({ψ, XmSq ψ} : Finset (Xm K2 3))
      ⊆ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hψmem
    · exact hψSqmem
  have hset : (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3) = {ψ, XmSq ψ} :=
    (Finset.eq_of_subset_of_card_le hsubset (by rw [hcard, hpaircard])).symm
  rw [cubicKummerEvenNum, hset, Finset.prod_pair hne]
  have hL := LpolyGenR_eq_sq_of_nonSplit (p := p) (D := D) (d := d) hq ψ
  change (LpolyGenR ψ _ d).eval (u ^ 2) * (LpolyGenR (XmSq ψ) _ d).eval (u ^ 2)
    = (LpolyGenR ψ _ d).eval (u ^ 2) ^ 2
  rw [hL]
  ring

end Kummer
end FormalDerivativeRiemann
