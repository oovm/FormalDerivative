import FormalDerivativeSzpiro.MarkedPointDivision

/-! Centre a common linear splitting at the target. It preserves the
target value and splits q-th powers at every other point as well. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {V K : Type*} [Field K] {q p s D d : ℕ}

private noncomputable def pointMove (z : V → K) :
    MvPolynomial V K →ₗ[K] MvPolynomial V K where
  toFun := pointTranslate z
  map_add' := map_add _
  map_smul' c P := by
    simp only [RingHom.id_apply,smul_eq_C_mul,map_mul,pointTranslate,eval₂Hom_C]

noncomputable def pointCenter (z : V → K) (hq : 0 < q) :
    MvPolynomial V K →ₗ[K] MvPolynomial V K :=
  (pointMove (-z)).comp ((pointCut hq).comp (pointMove z))

theorem point_center_value (z : V → K) (hq : 0 < q) (P : MvPolynomial V K) :
    eval z (pointCenter z hq P) = eval z P := by
  change eval z (pointTranslate (-z) (pointCut hq (pointTranslate z P))) = _
  rw [← point_translate_value,point_translate_cancel,point_cut_coeff,smul_zero,
    point_translate_value]

theorem point_center_degree (z : V → K) (hq : 0 < q) {P : MvPolynomial V K}
    (hd : D < (d+1)*q) (hP : slotCap (fun _ => 1) D P) :
    slotCap (fun _ => 1) d (pointCenter z hq P) :=
  point_translate_cap (-z) (point_cut_degree hq hd (point_translate_cap z hP))

theorem point_center_frobenius [Fact p.Prime] (z : V → ZMod p) (hq : 0 < p^s)
    (F P : MvPolynomial V (ZMod p)) :
    pointCenter z hq (F^(p^s) * P) = F * pointCenter z hq P := by
  change pointTranslate (-z) (pointCut hq (pointTranslate z (F^(p^s) * P))) =
    F * pointTranslate (-z) (pointCut hq (pointTranslate z P))
  have he : pointTranslate (-z) (pointTranslate z F) = F := by
    simpa only [neg_neg] using point_translate_cancel (-z) F
  rw [map_mul,map_pow,point_cut_frobenius,map_mul,he]

end FormalDerivative.Szpiro.FieldProfile.Line
