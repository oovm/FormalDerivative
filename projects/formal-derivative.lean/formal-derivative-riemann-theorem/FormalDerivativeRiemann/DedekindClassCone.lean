import FormalDerivativeRiemann.DedekindBoundaryRate

/-!
# 理想类与基本锥中格点的精确对应
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal Submodule NumberField.Units NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone

abbrev ClassIdeals (C : ClassGroup (𝓞 K)) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}

abbrev PrincipalMultiples (J : (Ideal (𝓞 K))⁰) :=
  {A : (Ideal (𝓞 K))⁰ // J ∣ A ∧ IsPrincipal A.val}

variable {K} {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}

/-- 乘逆类代表 J 将该类的整理想一一送到 J 的主理想倍数。 -/
noncomputable def classToMultiples (hJ : ClassGroup.mk0 J = C⁻¹) :
    ClassIdeals K C ≃ PrincipalMultiples K J :=
  ((Equiv.dvd J).subtypeEquiv (p := fun I => ClassGroup.mk0 I = C)
    (q := fun A => IsPrincipal A.val.val) (fun I => by
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      change ClassGroup.mk0 I = C ↔ ClassGroup.mk0 (J * I) = 1
      rw [_root_.map_mul, hJ, inv_mul_eq_one, eq_comm])).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun A : (Ideal (𝓞 K))⁰ => J ∣ A)
      (fun A => IsPrincipal A.val))

theorem classToMultiples_val (hJ : ClassGroup.mk0 J = C⁻¹) (I : ClassIdeals K C) :
    (classToMultiples hJ I).val = J * I.val := rfl

/-- 基本锥消去自由单位作用；每个主理想剩下整整一份单位扭群。 -/
noncomputable def coneToMultiples (J : (Ideal (𝓞 K))⁰) :
    idealSet K J ≃ PrincipalMultiples K J × torsion K :=
  (idealSetEquiv K J).trans <|
    ((integerSetEquiv K).subtypeEquiv
      (p := fun a => (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Set (𝓞 K)))
      (q := fun A => J ∣ A.1.val) (fun a => by
        rw [nonZeroDivisors_dvd_iff_dvd_coe, integerSetEquiv_apply_fst, dvd_span_singleton]
        rfl)).trans <|
    (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun A : {A : (Ideal (𝓞 K))⁰ // IsPrincipal A.val} => J ∣ A.val)).trans <|
    Equiv.prodCongrLeft fun _ =>
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun A : (Ideal (𝓞 K))⁰ => IsPrincipal A.val) (fun A => J ∣ A)).trans
          (Equiv.subtypeEquivRight fun _ => and_comm)

theorem coneToMultiples_norm (a : idealSet K J) :
    (absNorm (coneToMultiples J a).1.val.val : ℝ) = mixedEmbedding.norm a.val := by
  change (absNorm (Ideal.span {(preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K)}) : ℝ) = _
  rw [absNorm_span_singleton]
  exact intNorm_idealSetEquiv_apply a

noncomputable def coneClassEquiv (hJ : ClassGroup.mk0 J = C⁻¹) :
    idealSet K J ≃ ClassIdeals K C × torsion K :=
  (coneToMultiples J).trans (Equiv.prodCongr (classToMultiples hJ).symm (Equiv.refl _))

theorem coneClassEquiv_norm (hJ : ClassGroup.mk0 J = C⁻¹) (a : idealSet K J) :
    mixedEmbedding.norm a.val =
      (absNorm J.val : ℝ) * (absNorm (coneClassEquiv hJ a).1.val.val : ℝ) := by
  have he : classToMultiples hJ (coneClassEquiv hJ a).1 = (coneToMultiples J a).1 :=
    (classToMultiples hJ).apply_symm_apply _
  rw [← coneToMultiples_norm, ← he, classToMultiples_val, Submonoid.coe_mul,
    _root_.map_mul, Nat.cast_mul]

end FormalDerivativeRiemann.Dedekind
