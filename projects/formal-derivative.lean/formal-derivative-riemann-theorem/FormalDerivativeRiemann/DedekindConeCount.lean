import FormalDerivativeRiemann.DedekindConeSeries

/-!
# 由所有基本锥的有限截面恢复理想计数误差
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal NumberField.Units NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone

abbrev BoundedIdeals (n : ℕ) :=
  {I : (Ideal (𝓞 K))⁰ // absNorm I.val ≤ n}

noncomputable def coneCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {a : idealSet K J // coneHeight K J a ≤ n}

variable {K} {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}

noncomputable def boundedConeEquiv (hJ : ClassGroup.mk0 J = C⁻¹) (n : ℕ) :
    {a : idealSet K J // coneHeight K J a ≤ n} ≃
      {I : BoundedIdeals K n // ClassGroup.mk0 I.val = C} × torsion K :=
  ((coneClassEquiv hJ).subtypeEquiv (p := fun a => coneHeight K J a ≤ n)
    (q := fun b => absNorm b.1.val.val ≤ n) fun a => by
      rw [coneHeight_eq hJ, Nat.cast_le]).trans <|
  (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun I : ClassIdeals K C => absNorm I.val.val ≤ n)).trans <|
  Equiv.prodCongrLeft fun _ =>
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ => ClassGroup.mk0 I = C) (fun I => absNorm I.val ≤ n)).trans <|
      (Equiv.subtypeEquivRight (fun _ => and_comm)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun I : (Ideal (𝓞 K))⁰ => absNorm I.val ≤ n) (fun I => ClassGroup.mk0 I = C)).symm

theorem boundedCone_finite (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Finite {a : idealSet K J // coneHeight K J a ≤ n} := by
  let _ : Finite (BoundedIdeals K n) := (Ring.HasFiniteQuotients.finite_absNorm_le₀ n).to_subtype
  exact Finite.of_injective _ (boundedConeEquiv (C := (ClassGroup.mk0 J)⁻¹)
    (J := J) (inv_inv _).symm n).injective

variable (K)

theorem sum_coneCount (n : ℕ) :
    ∑ C : ClassGroup (𝓞 K), coneCount K (inverseRep K C) n =
      Nat.card (BoundedIdeals K n) * torsionOrder K := by
  classical
  let _ : Finite (BoundedIdeals K n) := (Ring.HasFiniteQuotients.finite_absNorm_le₀ n).to_subtype
  let _ := Fintype.ofFinite (BoundedIdeals K n)
  have hc (C : ClassGroup (𝓞 K)) :
      coneCount K (inverseRep K C) n =
        Nat.card {I : BoundedIdeals K n // ClassGroup.mk0 I.val = C} * torsionOrder K := by
    rw [coneCount, Nat.card_congr (boundedConeEquiv (inverseRep_mk K C) n), Nat.card_prod]
    rfl
  simp_rw [hc]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun I : BoundedIdeals K n => ClassGroup.mk0 I.val))
  rw [Fintype.card_sigma] at h
  exact h

theorem idealError_eq_coneCount (n : ℕ) :
    idealError K n = ((∑ C : ClassGroup (𝓞 K), coneCount K (inverseRep K C) n : ℕ) : ℂ) /
      (torsionOrder K : ℂ) - n * (dedekindZeta_residue K : ℂ) := by
  rw [sum_coneCount, Nat.cast_mul, mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K))]
  have hn := congrArg Complex.ofReal (normCount_partial K n)
  rw [ofReal_sum, ofReal_natCast] at hn
  have hp : ∑ k ∈ Icc 1 n, normCount K k = (Nat.card (BoundedIdeals K n) : ℂ) := by
    refine Eq.trans ?_ hn
    refine sum_congr rfl fun k hk => ?_
    rw [normCount_apply K (Nat.ne_of_gt (mem_Icc.mp hk).1), norm_natCast, ofReal_natCast]
  simp only [idealError, centeredIdeal, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hp]

end FormalDerivativeRiemann.Dedekind
