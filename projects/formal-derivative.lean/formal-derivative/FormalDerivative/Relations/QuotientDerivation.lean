import Mathlib.RingTheory.Ideal.Quotient.Basic

import FormalDerivative.Relations.StableIdeal

/-!
# 商导子

理想 `J` 稳定时，导子下降为商 `A ⧸ J` 上的导子。稳定性是下降的前提，
缺少 `D J ⊆ J` 时下降不成立。
-/

namespace FormalDerivative

/-- 稳定理想上的商导子：先取 `D`，再投影到商环。

良定义性使用 `D (a - b) = D a - D b` 与 `J` 的稳定性。 -/
noncomputable def quotientDerivation {A : Type*} [CommRing A] (D : A → A) (J : Ideal A)
    (hD : IsDerivation D) (hJ : IdealStable D J) : A ⧸ J → A ⧸ J :=
  Quotient.lift (fun a => Ideal.Quotient.mk J (D a)) (by
    intro a b hab
    have hmem : a - b ∈ J := by
      simpa [Submodule.quotientRel_def] using hab
    have hsub : D (a - b) ∈ J := hJ _ hmem
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa [hD.map_sub] using hsub)

/-- 商导子在代表元上的取值。 -/
@[simp]
theorem quotientDerivation_mk {A : Type*} [CommRing A] (D : A → A) (J : Ideal A)
    (hD : IsDerivation D) (hJ : IdealStable D J) (a : A) :
    quotientDerivation D J hD hJ (Submodule.Quotient.mk a) =
      Ideal.Quotient.mk J (D a) :=
  rfl

/-- 商导子仍是加法导子。 -/
theorem quotientDerivation_isDerivation {A : Type*} [CommRing A] (D : A → A) (J : Ideal A)
    (hD : IsDerivation D) (hJ : IdealStable D J) :
    IsDerivation (quotientDerivation D J hD hJ) where
  map_add x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        rw [← Submodule.Quotient.mk_add, quotientDerivation_mk, hD.map_add]
        exact (Ideal.Quotient.mk J).map_add (D a) (D b)
  map_mul x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        change quotientDerivation D J hD hJ (Submodule.Quotient.mk (a * b)) =
          Ideal.Quotient.mk J (D a) * Ideal.Quotient.mk J b +
            Ideal.Quotient.mk J a * Ideal.Quotient.mk J (D b)
        rw [quotientDerivation_mk, hD.map_mul]
        rfl

end FormalDerivative
