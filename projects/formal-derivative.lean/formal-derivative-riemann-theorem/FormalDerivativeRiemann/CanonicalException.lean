import FormalDerivativeRiemann.CanonicalTail

/-!
# 典范次数上唯一的额外截面
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]


variable {D E : Place F K →₀ ℤ} {P Q : Place F K} {b : ℤ}

open PowerSeries

variable {g k n : ℕ}

theorem canonical_exception (hfull : FullConstantField F K)
    (he : OnTruePlaces F K E) (hdeg : trueDegreeOf F K E = 2 * ((k+1 : ℕ) : ℤ) - 2)
    (hrr : ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - (k+1 : ℕ) + Module.finrank F (trueRiemannRochSpace F K (E-D))) :
    ∃ c₀ : TrueEffectiveClass F K (2*k), ∀ c : TrueEffectiveClass F K (2*k),
      Module.finrank F (trueRiemannRochSpace F K c.out.val) =
        if c = c₀ then k+1 else k := by
  have hn : trueDegreeOf F K E = ((2*k : ℕ) : ℤ) := by omega
  have hr := hrr E he
  rw [sub_self, zero_section_rank F K hfull] at hr
  obtain ⟨y, hy, ht⟩ := represents_of_rank_pos F K (D := E) (by omega)
  let A : TrueEffectiveDivisorsOfDegree F K (2*k) :=
    ⟨E + trueDivisorFinsupp F K y, ⟨ht, onTrue_add F K he
      (fun R hh => trueDivisor_eq_zero_at_duplicate F K R hh)⟩,
      by rw [trueDegreeOf_add, trueDegreeOf_trueDivisorFinsupp F K hy, add_zero, hn]⟩
  let c₀ := Quotient.mk (effectiveClassSetoid F K (2*k)) A
  refine ⟨c₀, ?_⟩
  intro c
  split
  · rename_i hc
    obtain ⟨x, hx, h⟩ := Quotient.exact (s := effectiveClassSetoid F K (2*k))
      (show Quotient.mk _ A = Quotient.mk _ c.out from hc.symm.trans c.out_eq.symm)
    change E + trueDivisorFinsupp F K y + trueDivisorFinsupp F K x = c.out.val at h
    rw [← h, section_rank_principal F K _ hx, section_rank_principal F K _ hy]
    omega
  · rename_i hc
    have hd := c.out.property.1.2
    have hD := c.out.property.2
    have h := hrr _ hd
    have hz : Module.finrank F (trueRiemannRochSpace F K (E-c.out.val)) = 0 := by
      by_contra! hpos
      obtain ⟨x, hx, hle⟩ := represents_of_rank_pos F K (D := E-c.out.val) (by omega)
      let T := E-c.out.val + trueDivisorFinsupp F K x
      have hT : OnTruePlaces F K T := onTrue_add F K (onTrue_sub F K he hd)
        (fun R hh => trueDivisor_eq_zero_at_duplicate F K R hh)
      have heq : T = 0 := by
        apply le_antisymm _ hle
        apply onTrue_le_of_degree F K hT (show OnTruePlaces F K 0 from fun _ _ => rfl)
        rw [sup_eq_right.mpr hle, trueDegreeOf_zero]
        rw [trueDegreeOf_add, true_degree_sub, trueDegreeOf_trueDivisorFinsupp F K hx, hn, hD]
        omega
      apply hc
      refine c.out_eq.symm.trans (Eq.symm (Quotient.sound (s := effectiveClassSetoid F K (2*k))
        (a := A) (b := c.out) ?_))
      refine ⟨y⁻¹*x, mul_ne_zero (inv_ne_zero hy) hx, ?_⟩
      change E + trueDivisorFinsupp F K y + trueDivisorFinsupp F K (y⁻¹*x) = c.out.val
      rw [trueDivisorFinsupp_mul F K (inv_ne_zero hy) hx, true_divisor_inv F K hy]
      unfold T at heq
      linear_combination (norm := abel) heq
    omega

theorem euler_coeff_canonical (hfull : FullConstantField F K)
    (he : OnTruePlaces F K E) (hdeg : trueDegreeOf F K E = 2 * ((k+1 : ℕ) : ℤ) - 2)
    (hrr : ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - (k+1 : ℕ) + Module.finrank F (trueRiemannRochSpace F K (E-D))) :
    coeff (2*k) (placeZetaSer F K) * ((Fintype.card F : ℂ) - 1) =
      (Fintype.card (TrueEffectiveClass F K (k+1)) : ℂ) * ((Fintype.card F : ℂ)^k - 1) +
        (Fintype.card F : ℂ)^k * ((Fintype.card F : ℂ) - 1) := by
  obtain ⟨c₀, h⟩ := canonical_exception F K hfull he hdeg hrr
  let q := (Fintype.card F : ℂ)
  have hf (c : TrueEffectiveClass F K (2*k)) :
      q ^ Module.finrank F (trueRiemannRochSpace F K c.out.val) - 1 =
      (q^k - 1) + if c = c₀ then q^k * (q-1) else 0 := by
    rw [h]
    split <;> ring
  rw [euler_coeff_weighted_classes F K hfull]
  change (∑ c : TrueEffectiveClass F K (2*k),
    (q ^ Module.finrank F (trueRiemannRochSpace F K c.out.val) - 1)) = _
  simp_rw [hf]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    ite_eq_left (mem_univ _)]
  by_cases hk : k = 0
  · subst k; simp [q]
  rw [class_number_stable F K hfull hrr (n := 2*k) (by omega)]

end FormalDerivativeRiemann.GeneralFunctionField
