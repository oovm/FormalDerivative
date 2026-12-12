import FormalDerivativeRiemann.LastSectionException

/-!
# 由局部阶、乘法作用和截面亏量推出黎曼–罗赫公式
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

theorem gapDual_ne_bot_iff (hfull : FullConstantField F K) (hd : OnTruePlaces F K D)
    (hp : 0 < truePlaceDegree F K P) (hq : 0 < truePlaceDegree F K Q) (hne : P ≠ Q)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b) :
    gapDual F K P D ≠ ⊥ ↔ sectionDefect F K D < b := by
  obtain ⟨hf, hr⟩ := gapDual_rank F K hfull hd hp hq hne hmax hw
  rw [ne_eq, ← Submodule.finrank_eq_zero]
  omega

theorem exists_dual_divisor (hfull : FullConstantField F K)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b) :
    ∃ E, OnTruePlaces F K E ∧ ∀ D, OnTruePlaces F K D →
      (Module.finrank F (trueRiemannRochSpace F K (E-D)) : ℤ) = b - sectionDefect F K D := by
  obtain ⟨P, Q, hp, hq, hne⟩ := exists_two_true_places F K hfull
  obtain ⟨E, he, hl, hend⟩ := exists_last_exception F K hfull hmax hw
  obtain ⟨φ, hφ, hnφ⟩ := (Submodule.ne_bot_iff _).mp
    ((gapDual_ne_bot_iff F K hfull he hp hq hne hmax hw).mpr hl)
  have hgreat (T) (ht : OnTruePlaces F K T) (hf : φ ∈ gapDual F K P T) : T ≤ E := by
    have hs := onTrue_sup F K he ht
    apply onTrue_le_of_degree F K ht he
    apply hend _ hs
    apply (gapDual_ne_bot_iff F K hfull hs hp hq hne hmax hw).mp
    exact (Submodule.ne_bot_iff _).mpr ⟨φ, gapDual_sup F K hfull he ht hp hmax hw hφ hf, hnφ⟩
  refine ⟨E, he, ?_⟩
  intro D hd
  have heq : (trueRiemannRochSpace F K (E-D)).map (mulFunctional F K φ) =
      gapDual F K P D := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact mulFunctional_mem F K hφ hx
    intro ψ hψ
    by_cases hz : ψ = 0
    · subst ψ; exact Submodule.zero_mem _
    obtain ⟨x, hx, hxe⟩ := gapDual_proportional F K hfull hd he hp hq hne hmax hw hφ hnφ hψ hz
    refine ⟨x, (mem_trueRiemannRochSpace_iff F K hx).mpr ?_, hxe⟩
    have hs : OnTruePlaces F K (trueDivisorFinsupp F K x) :=
      fun R hr => trueDivisor_eq_zero_at_duplicate F K R hr
    have ht := hgreat _ (onTrue_sub F K hd hs)
      (mulFunctional_shift F K hx (by rwa [hxe]))
    intro R
    have hu := ht R
    rw [Finsupp.sub_apply] at hu ⊢
    omega
  rw [← mulFunctional_rank F K φ hnφ, heq]
  exact (gapDual_rank F K hfull hd hp hq hne hmax hw).2

theorem zero_section_rank (hfull : FullConstantField F K) :
    Module.finrank F (trueRiemannRochSpace F K 0) = 1 := by
  have hl := true_section_dim_le F K hfull (D := 0) le_rfl
  rw [trueDegreeOf_zero] at hl
  have h1 : (1 : K) ∈ trueRiemannRochSpace F K 0 := by
    apply (mem_trueRiemannRochSpace_iff F K one_ne_zero).mpr
    have hh := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
    rw [map_one] at hh
    simp [hh]
  let _ := finite_signed_sections F K hfull 0
  have hn := (Submodule.ne_bot_iff _).mpr ⟨1, h1, one_ne_zero⟩
  rw [ne_eq, ← Submodule.finrank_eq_zero] at hn
  omega

/-- 对任意真实有符号除子，维数亏量由同一个对偶除子 E 恢复。 -/
theorem functionField_riemann_roch (hfull : FullConstantField F K) :
    ∃ (g : ℕ) (E : Place F K →₀ ℤ), OnTruePlaces F K E ∧
      trueDegreeOf F K E = 2 * (g : ℤ) - 2 ∧
      ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - g + Module.finrank F (trueRiemannRochSpace F K (E-D)) := by
  obtain ⟨G, hg, hmax⟩ := exists_max_sectionDefect F K hfull
  obtain ⟨E, he, h⟩ := exists_dual_divisor F K hfull hmax ⟨G, hg, rfl⟩
  have h0 := h 0 (fun _ _ => rfl)
  have hE := h E he
  unfold sectionDefect at h0 hE
  rw [sub_zero, trueDegreeOf_zero, zero_section_rank F K hfull] at h0
  rw [sub_self, zero_section_rank F K hfull] at hE
  refine ⟨Module.finrank F (trueRiemannRochSpace F K E), E, he, by omega, ?_⟩
  intro D hd
  have hd' := h D hd
  unfold sectionDefect at hd'
  omega

end FormalDerivativeRiemann.GeneralFunctionField
