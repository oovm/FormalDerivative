import FormalDerivativeRiemann.StableSectionRank

/-!
# 高次数有效类之间的平移与精确系数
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

/-- 只要求目标次数的每个真实除子能平移到有效代表。 -/
def RepresentsDegree (n : ℕ) : Prop :=
  ∀ D, OnTruePlaces F K D → trueDegreeOf F K D = n →
    ∃ x : K, x ≠ 0 ∧ 0 ≤ D + trueDivisorFinsupp F K x

variable {m n : ℕ} {T : Place F K →₀ ℤ}

theorem effectiveClass_card_le_of_shift (ht : OnTruePlaces F K T)
    (hdeg : trueDegreeOf F K T = (n : ℤ) - m) (hn : RepresentsDegree F K n) :
    Fintype.card (TrueEffectiveClass F K m) ≤ Fintype.card (TrueEffectiveClass F K n) := by
  have lift (c : TrueEffectiveClass F K m) :
      ∃ (D : TrueEffectiveDivisorsOfDegree F K n) (x : K), x ≠ 0 ∧
        D.val = c.out.val + T + trueDivisorFinsupp F K x := by
    have hT : OnTruePlaces F K (c.out.val + T) := by
      intro P hp
      rw [Finsupp.add_apply, c.out.property.1.2 P hp, ht P hp, add_zero]
    have hu : trueDegreeOf F K (c.out.val + T) = (n : ℤ) := by
      rw [trueDegreeOf_add, c.out.property.2, hdeg]
      omega
    obtain ⟨x, hx, he⟩ := hn _ hT hu
    refine ⟨⟨_, ⟨he, ?_⟩, ?_⟩, x, hx, rfl⟩
    · intro P hp
      rw [Finsupp.add_apply, hT P hp, trueDivisor_eq_zero_at_duplicate F K P hp, add_zero]
    rw [trueDegreeOf_add, hu, trueDegreeOf_trueDivisorFinsupp F K hx, add_zero]
  choose D x hx hd using lift
  let f := fun c => Quotient.mk (effectiveClassSetoid F K n) (D c)
  apply Fintype.card_le_of_injective f
  intro c c' h
  obtain ⟨y, hy, he⟩ := Quotient.exact (s := effectiveClassSetoid F K n) h
  change (D c).val + trueDivisorFinsupp F K y = (D c').val at he
  rw [hd, hd] at he
  have hu : (Quotient.mk (effectiveClassSetoid F K m) c.out) =
      Quotient.mk (effectiveClassSetoid F K m) c'.out := by
    apply Quotient.sound
    refine ⟨x c * y * (x c')⁻¹, mul_ne_zero (mul_ne_zero (hx _) hy) (inv_ne_zero (hx _)), ?_⟩
    rw [trueDivisorFinsupp_mul F K (mul_ne_zero (hx _) hy) (inv_ne_zero (hx _)),
      trueDivisorFinsupp_mul F K (hx _) hy, true_divisor_inv F K (hx _)]
    linear_combination (norm := abel) he
  exact c.out_eq.symm.trans (hu.trans c'.out_eq)

theorem effectiveClass_card_eq_of_shift (ht : OnTruePlaces F K T)
    (hdeg : trueDegreeOf F K T = (n : ℤ) - m)
    (hm : RepresentsDegree F K m) (hn : RepresentsDegree F K n) :
    Fintype.card (TrueEffectiveClass F K m) = Fintype.card (TrueEffectiveClass F K n) := by
  refine le_antisymm (effectiveClass_card_le_of_shift F K ht hdeg hn) ?_
  apply effectiveClass_card_le_of_shift F K (T := 0-T) _ _ hm
  · intro P hp
    rw [Finsupp.sub_apply, Finsupp.zero_apply, ht P hp, sub_zero]
  · rw [true_degree_sub, trueDegreeOf_zero, hdeg]
    omega

/-- 高次时每个类有相同数目的有效除子。保留 q−1 因子避免自然数除法。 -/
theorem exists_stable_euler_coeff (hfull : FullConstantField F K) :
    ∃ N k : ℕ, ∀ j : ℕ, RepresentsDegree F K (N+j) ∧
      PowerSeries.coeff (N+j) (placeZetaSer F K) * ((Fintype.card F : ℂ) - 1) =
        (Fintype.card (TrueEffectiveClass F K (N+j)) : ℂ) *
        ((Fintype.card F : ℂ)^(k+j) - 1) := by
  obtain ⟨B, M, h⟩ := exists_stable_section_rank F K hfull
  let N := (max M B).toNat
  let k := ((N : ℤ) - B).toNat
  refine ⟨N, k, fun j => ⟨?_, ?_⟩⟩
  · intro D hd hn
    exact (h D hd (by rw [hn]; unfold N; omega)).2
  have ht (c : TrueEffectiveClass F K (N+j)) :
      Module.finrank F (trueRiemannRochSpace F K c.out.val) = k+j := by
    have he := (h _ c.out.property.1.2 (by rw [c.out.property.2]; unfold N; omega)).1
    rw [c.out.property.2] at he
    unfold k N
    omega
  rw [coeff_placeZetaSer_eq_sum_effectiveClasses F K hfull]
  simp_rw [ht]
  rw [sum_const, card_univ, smul_eq_mul, Nat.cast_mul, mul_assoc]
  congr 1
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hd : Fintype.card F - 1 ∣ Fintype.card F^(k+j) - 1 :=
    by simpa using Nat.sub_dvd_pow_sub_pow (Fintype.card F) 1 (k+j)
  have he := Nat.div_mul_cancel hd
  have hpow : 1 ≤ Fintype.card F^(k+j) := one_le_pow₀ hq
  have hh := congrArg (Nat.cast : ℕ → ℂ) he
  rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hh
  exact hh

end FormalDerivativeRiemann.GeneralFunctionField
