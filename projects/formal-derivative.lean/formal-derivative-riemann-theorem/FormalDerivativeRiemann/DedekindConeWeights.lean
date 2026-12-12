import FormalDerivativeRiemann.DedekindClassCone

/-!
# 把任意可和的理想范数权重转为基本锥格点和
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal NumberField.Units NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone

noncomputable def coneHeight (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : ℝ :=
  mixedEmbedding.norm a.val / absNorm J.val

variable {K} {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}

theorem coneHeight_eq (hJ : ClassGroup.mk0 J = C⁻¹) (a : idealSet K J) :
    coneHeight K J a = (absNorm (coneClassEquiv hJ a).1.val.val : ℝ) := by
  rw [coneHeight, coneClassEquiv_norm hJ, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_nonZeroDivisors J))]

theorem coneHeight_pos (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : 0 < coneHeight K J a :=
  div_pos (norm_pos_of_mem a.property.1) (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))

theorem repeat_torsion_hasSum {ι : Type*} {f : ι → ℂ} {v : ℂ}
    (hf : HasSum f v) (K : Type*) [Field K] [NumberField K] :
    HasSum (fun x : ι × torsion K => f x.1) ((torsionOrder K : ℂ) * v) := by
  classical
  let _ := Fintype.ofFinite (torsion K)
  have hm : Summable (fun x : ι × torsion K => f x.1) := by
    rw [← summable_norm_iff]
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i =>
      (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_const, nsmul_eq_mul]
    exact hf.summable.norm.mul_left _
  rw [hm.hasSum_iff, hm.tsum_prod]
  simp only [tsum_const, nsmul_eq_mul, tsum_mul_left, hf.tsum_eq, torsionOrder]

theorem cone_weight_hasSum (hJ : ClassGroup.mk0 J = C⁻¹) (w : ℝ → ℂ) {v : ℂ}
    (hw : HasSum (fun I : ClassIdeals K C => w (absNorm I.val.val)) v) :
    HasSum (fun a : idealSet K J => w (coneHeight K J a)) ((torsionOrder K : ℂ) * v) := by
  have h := (coneClassEquiv hJ).hasSum_iff.mpr (repeat_torsion_hasSum hw K)
  refine h.congr_fun fun a => ?_
  exact congrArg w (coneHeight_eq hJ a)

theorem class_ideal_summable (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : ClassIdeals K C => idealTerm K s I.val.val) :=
  (idealTerm_summable K hs).comp_injective
    (show Function.Injective (fun I : ClassIdeals K C => I.val.val) from
      fun _ _ h => Subtype.ext (Subtype.ext h))

noncomputable def classZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  ∑' I : ClassIdeals K C, idealTerm K s I.val.val

theorem classZeta_cone_hasSum (hJ : ClassGroup.mk0 J = C⁻¹) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J => 1 / (coneHeight K J a : ℂ) ^ s)
      ((torsionOrder K : ℂ) * classZeta C s) := by
  apply cone_weight_hasSum hJ (fun t => 1 / (t : ℂ) ^ s)
  refine (class_ideal_summable C hs).hasSum.congr_fun fun I => ?_
  rw [idealTerm, LSeries.term_of_ne_zero (absNorm_ne_zero_of_nonZeroDivisors I.val),
    Complex.ofReal_natCast]

end FormalDerivativeRiemann.Dedekind
