import FormalDerivativeRiemann.DedekindConeWeights

/-!
# 全部理想类的格点和与实际 Dedekind ζ
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal NumberField.Units NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone

theorem nonzero_ideal_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun J : (Ideal (𝓞 K))⁰ => idealTerm K s J.val) (dedekindZeta K s) := by
  have ht := (idealTerm_summable K hs).subtype (fun J => J ∈ (Ideal (𝓞 K))⁰)
  rw [dedekindZeta_eq_tsum_ideal K hs]
  have h : Function.support (idealTerm K s) ⊆
      Set.range (fun J : (Ideal (𝓞 K))⁰ => J.val) := by
    intro J hJ
    have hn : J ≠ 0 := fun he => hJ (he ▸ idealTerm_zero K s)
    exact ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hn⟩, rfl⟩
  rw [← (show Function.Injective (fun J : (Ideal (𝓞 K))⁰ => J.val) from
    Subtype.val_injective).tsum_eq h]
  exact ht.hasSum

theorem sum_classZeta {s : ℂ} (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), classZeta C s = dedekindZeta K s := by
  classical
  have h := (nonzero_ideal_hasSum K hs).tsum_fiberwise (ClassGroup.mk0 (R := 𝓞 K))
  have he : HasSum (fun C : ClassGroup (𝓞 K) => classZeta C s) (dedekindZeta K s) := h
  rw [← he.tsum_eq, tsum_fintype]

noncomputable def coneSeries (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  ∑' a : idealSet K J, 1 / (coneHeight K J a : ℂ) ^ s

theorem coneSeries_eq {J J' : (Ideal (𝓞 K))⁰} (h : ClassGroup.mk0 J = ClassGroup.mk0 J')
    {s : ℂ} (hs : 1 < s.re) : coneSeries K J s = coneSeries K J' s := by
  let C := (ClassGroup.mk0 J')⁻¹
  have h' : ClassGroup.mk0 J' = C⁻¹ := (inv_inv _).symm
  exact (classZeta_cone_hasSum (h.trans h') hs).tsum_eq.trans
    (classZeta_cone_hasSum h' hs).tsum_eq.symm

noncomputable def inverseRep (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective C⁻¹).choose

theorem inverseRep_mk (C : ClassGroup (𝓞 K)) : ClassGroup.mk0 (inverseRep K C) = C⁻¹ :=
  (ClassGroup.mk0_surjective C⁻¹).choose_spec

theorem dedekindZeta_eq_coneSeries {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      (∑ C : ClassGroup (𝓞 K), coneSeries K (inverseRep K C) s) / (torsionOrder K : ℂ) := by
  have he (C : ClassGroup (𝓞 K)) :
      coneSeries K (inverseRep K C) s = (torsionOrder K : ℂ) * classZeta C s :=
    (classZeta_cone_hasSum (inverseRep_mk K C) hs).tsum_eq
  simp_rw [he]
  rw [← Finset.mul_sum, sum_classZeta K hs, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K))]

end FormalDerivativeRiemann.Dedekind
