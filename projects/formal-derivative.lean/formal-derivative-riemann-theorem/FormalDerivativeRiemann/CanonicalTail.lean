import FormalDerivativeRiemann.FunctionFieldRiemannRoch

/-!
# 有效除子系数的稳定段与临界次数的类数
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

theorem represents_of_rank_pos (h : 0 < Module.finrank F (trueRiemannRochSpace F K D)) :
    ∃ x : K, x ≠ 0 ∧ 0 ≤ D + trueDivisorFinsupp F K x := by
  have _ := Module.nontrivial_of_finrank_pos h
  obtain ⟨x, hx⟩ := exists_ne (0 : trueRiemannRochSpace F K D)
  have hx0 : x.val ≠ 0 := fun hz => hx (Subtype.ext hz)
  exact ⟨x.val, hx0, (mem_trueRiemannRochSpace_iff F K hx0).mp x.property⟩

theorem euler_coeff_weighted_classes (hfull : FullConstantField F K) (n : ℕ) :
    coeff n (placeZetaSer F K) * ((Fintype.card F : ℂ) - 1) =
      ∑ c : TrueEffectiveClass F K n,
        ((Fintype.card F : ℂ) ^ Module.finrank F (trueRiemannRochSpace F K c.out.val) - 1) := by
  rw [coeff_placeZetaSer_eq_sum_effectiveClasses F K hfull, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  generalize Module.finrank F (trueRiemannRochSpace F K c.out.val) = m
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hd : Fintype.card F - 1 ∣ Fintype.card F^m - 1 :=
    by simpa using Nat.sub_dvd_pow_sub_pow (Fintype.card F) 1 m
  have hh := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_mul_cancel hd)
  rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub (one_le_pow₀ hq : 1 ≤ Fintype.card F^m),
    Nat.cast_pow, Nat.cast_one] at hh
  exact hh

/-- 从次数 g 起每一类都有有效代表，因此有效类的总数不变。 -/
theorem class_number_stable (hfull : FullConstantField F K)
    (hrr : ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - g + Module.finrank F (trueRiemannRochSpace F K (E-D)))
    (hn : g ≤ n) :
    Fintype.card (TrueEffectiveClass F K n) = Fintype.card (TrueEffectiveClass F K g) := by
  have hr (m : ℕ) (hm : g ≤ m) : RepresentsDegree F K m := by
    intro D hd hD
    apply represents_of_rank_pos F K
    have h := hrr D hd
    omega
  obtain ⟨T, ht, hh⟩ := exists_degree_one_divisor F K hfull
  symm
  apply effectiveClass_card_eq_of_shift F K (T := (n-g) • T) _ _ (hr g le_rfl) (hr n hn)
  · intro P hp
    simp [ht P hp]
  · rw [trueDegreeOf_nsmul_graph, hh, mul_one]; omega

theorem euler_coeff_above_canonical (hfull : FullConstantField F K)
    (hdeg : trueDegreeOf F K E = 2 * (g : ℤ) - 2)
    (hrr : ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - g + Module.finrank F (trueRiemannRochSpace F K (E-D)))
    (hn : 2 * (g : ℤ) - 2 < n) :
    coeff n (placeZetaSer F K) * ((Fintype.card F : ℂ) - 1) =
      (Fintype.card (TrueEffectiveClass F K g) : ℂ) *
        ((Fintype.card F : ℂ) ^ (n+1-g) - 1) := by
  have ht (c : TrueEffectiveClass F K n) :
      Module.finrank F (trueRiemannRochSpace F K c.out.val) = n+1-g := by
    have h := hrr _ c.out.property.1.2
    rw [c.out.property.2, negative_section_rank F K (D := E-c.out.val)
      (by rw [true_degree_sub, c.out.property.2]; omega)] at h
    omega
  rw [euler_coeff_weighted_classes F K hfull]
  simp_rw [ht]
  rw [sum_const, card_univ, nsmul_eq_mul, class_number_stable F K hfull hrr (by omega)]

end FormalDerivativeRiemann.GeneralFunctionField
