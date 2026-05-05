import FormalDerivativeRiemann.KummerCubicRHGeneralQ
import FormalDerivativeRiemann.KummerQuarticIrreducible
import FormalDerivativeRiemann.KummerQuarticSplitLead
import FormalDerivativeRiemann.KummerQuarticMixedLead
import FormalDerivativeRiemann.KummerQuarticMixedLead2

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 四次 Kummer L 的无条件 RH（按分裂类型）（逻辑块 S13）

把 S10（任意基域的 RH，输入为首项系数 `‖A_3‖ = q^{3/2}`）与各分裂类型的
首项系数定理（全分裂 S6c / 不可约 S7d / `(1,3)` S11 / `(1,1,2)`、`(2,2)` S12）
装配，得到各类型的无条件零点结论 `‖u‖² = q⁻¹`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **不可约四次的无条件 RH**。 -/
theorem LpolyGenR_root_normSq_quartic_irreducible_RH {D : k[X]} (hD : D.Monic)
    (hirr : Irreducible D) (hdeg : D.natDegree = 4)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp1 : p % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  let K := FiniteField.Extension k p 4
  haveI : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hcardK : Fintype.card K = Fintype.card k ^ 4 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := k) p 4,
      ← Nat.card_eq_fintype_card]
  exact LpolyGenR_root_normSq_quartic_general hD hdeg p hp1 hφ1
    (norm_AQ_three_quartic_irreducible (K := K) hcardK hD hirr hdeg hφ1 hφ3) hu

/-- **全分裂四次的无条件 RH**。 -/
theorem LpolyGenR_root_normSq_quartic_split_RH {a : Fin 4 → k}
    (ha : Function.Injective a)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp1 : p % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) {u : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hDmonic : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))
  have hdeg : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i))).natDegree = 4 := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp
  exact LpolyGenR_root_normSq_quartic_general hDmonic hdeg p hp1 hφ1
    (norm_AQ_three_split_quartic hφ1 hφ3 ha) hu

/-- **`(1,3)` 型四次的无条件 RH**。 -/
theorem LpolyGenR_root_normSq_quartic_linear_cubic_RH {D g : k[X]} {c : k}
    (hD : D = (Polynomial.X - Polynomial.C c) * g)
    (hg : g.Monic) (hgirr : Irreducible g) (hgdeg : g.natDegree = 3)
    (hc : g.eval c ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp1 : p % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hXc : (Polynomial.X - Polynomial.C c : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have hDmonic : D.Monic := by
    rw [hD]
    exact (Polynomial.monic_X_sub_C c).mul hg
  have hdegD : D.natDegree = 4 := by
    rw [hD, Polynomial.natDegree_mul hXc hg.ne_zero, Polynomial.natDegree_X_sub_C, hgdeg]
  exact LpolyGenR_root_normSq_quartic_general hDmonic hdegD p hp1 hφ1
    (norm_AQ_three_quartic_linear_cubic p hD hg hgirr hgdeg hc hφ1 hφ3) hu

/-- **`(1,1,2)` 型四次的无条件 RH**。 -/
theorem LpolyGenR_root_normSq_quartic_linear_linear_quadratic_RH {D g : k[X]} {c1 c2 : k}
    (hD : D = (Polynomial.X - Polynomial.C c1) * (Polynomial.X - Polynomial.C c2) * g)
    (hg : g.Monic) (hgirr : Irreducible g) (hgdeg : g.natDegree = 2)
    (hc12 : c1 ≠ c2) (hg1 : g.eval c1 ≠ 0) (hg2 : g.eval c2 ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp1 : p % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hX1 : (Polynomial.X - Polynomial.C c1 : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c1
  have hX2 : (Polynomial.X - Polynomial.C c2 : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c2
  have hDmonic : D.Monic := by
    rw [hD]
    exact ((Polynomial.monic_X_sub_C c1).mul (Polynomial.monic_X_sub_C c2)).mul hg
  have hdegD : D.natDegree = 4 := by
    rw [hD, Polynomial.natDegree_mul (mul_ne_zero hX1 hX2) hg.ne_zero,
      Polynomial.natDegree_mul hX1 hX2]
    simp [Polynomial.natDegree_X_sub_C, hgdeg]
  exact LpolyGenR_root_normSq_quartic_general hDmonic hdegD p hp1 hφ1
    (norm_AQ_three_quartic_linear_linear_quadratic p hD hg hgirr hgdeg hc12 hg1 hg2
      hφ1 hφ3) hu

/-- **`(2,2)` 型四次的无条件 RH**。 -/
theorem LpolyGenR_root_normSq_quartic_quadratic_quadratic_RH {D g1 g2 : k[X]}
    (hD : D = g1 * g2)
    (hg1 : g1.Monic) (hg1irr : Irreducible g1) (hg1deg : g1.natDegree = 2)
    (hg2 : g2.Monic) (hg2irr : Irreducible g2) (hg2deg : g2.natDegree = 2)
    (hne : g1 ≠ g2)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp1 : p % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hDmonic : D.Monic := by
    rw [hD]
    exact hg1.mul hg2
  have hdegD : D.natDegree = 4 := by
    rw [hD, Polynomial.natDegree_mul hg1.ne_zero hg2.ne_zero, hg1deg, hg2deg]
  exact LpolyGenR_root_normSq_quartic_general hDmonic hdegD p hp1 hφ1
    (norm_AQ_three_quartic_quadratic_quadratic p hD hg1 hg1irr hg1deg hg2 hg2irr hg2deg
      hne hφ1 hφ3) hu

end Kummer
end FormalDerivativeRiemann
