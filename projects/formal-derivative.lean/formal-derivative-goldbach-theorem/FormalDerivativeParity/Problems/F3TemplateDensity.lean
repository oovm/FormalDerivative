import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import FormalDerivativeParity.Problems.F3TemplateImpossible

/-!
# 模板反例的密度下界

`template_cover_data` 给出模数 $M$（次数 $D=t(t+1)/2$）与余项 $R$，使每个首一
$h-D$ 次 $S$ 对应的 $H_S=MS+R$ 都被清单击败。$S\mapsto H_S$ 是单射，而首一
$h-D$ 次多项式有 $3^{h-D}$ 个。因此固定清单至少被
$$3^{h-t(t+1)/2}$$
个首一 $h$ 次目标击败——不是零星的例外，而是正密度的反例集。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- 被固定清单击败的首一 $h$ 次目标集合：所有 $H^3-P_i$ 都可约。 -/
noncomputable def templateBadSet (t h : ℕ) (P : Fin t → (ZMod 3)[X]) :
    Finset {H : (ZMod 3)[X] // H.Monic ∧ H.natDegree = h} := by
  classical
  exact Finset.univ.filter (fun H => ∀ i, ¬ Irreducible (H.1 ^ 3 - P i))

/-- **反例密度下界**：固定清单 $P_i$ 在首一 $h$ 次目标中至少被
$3^{h-t(t+1)/2}$ 个 $H$ 击败。 -/
theorem template_defeated_card (t h : ℕ) (P : Fin t → (ZMod 3)[X])
    (hh : 0 < h) (hD : t * (t + 1) / 2 ≤ h)
    (hdegP : ∀ i, (P i).natDegree = 3 * h - 1) :
    3 ^ (h - t * (t + 1) / 2) ≤ (templateBadSet t h P).card := by
  classical
  obtain ⟨M, R, hMmon, hMdeg, -, hprop⟩ := template_cover_data t h P hh hD hdegP
  have hpropS : ∀ S : {S : (ZMod 3)[X] // S.Monic ∧ S.natDegree = h - t * (t + 1) / 2},
      (M * S.1 + R).Monic ∧ (M * S.1 + R).natDegree = h ∧
        ∀ i, ¬ Irreducible ((M * S.1 + R) ^ 3 - P i) :=
    fun S => hprop S.1 S.2.1 (by rw [S.2.2])
  let e : {S : (ZMod 3)[X] // S.Monic ∧ S.natDegree = h - t * (t + 1) / 2} →
      {H : (ZMod 3)[X] // H.Monic ∧ H.natDegree = h} :=
    fun S => ⟨M * S.1 + R, (hpropS S).1, (hpropS S).2.1⟩
  have hinj : Function.Injective e := by
    intro S₁ S₂ hEq
    have h1 : M * S₁.1 + R = M * S₂.1 + R := congrArg Subtype.val hEq
    have h2 : M * S₁.1 = M * S₂.1 := add_right_cancel h1
    have h3 : S₁.1 = S₂.1 := mul_left_cancel₀ hMmon.ne_zero h2
    exact Subtype.ext h3
  have hmem : ∀ S : {S : (ZMod 3)[X] // S.Monic ∧ S.natDegree = h - t * (t + 1) / 2},
      e S ∈ templateBadSet t h P := by
    intro S
    rw [templateBadSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hpropS S).2.2⟩
  calc 3 ^ (h - t * (t + 1) / 2)
      = Fintype.card {S : (ZMod 3)[X] // S.Monic ∧ S.natDegree = h - t * (t + 1) / 2} := by
          rw [card_monicDegree, ZMod.card]
    _ = (Finset.univ.image e).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (templateBadSet t h P).card := Finset.card_le_card (by
          intro H hH
          obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hH
          exact hmem S)

end FormalDerivativeParity
