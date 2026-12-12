import FormalDerivativeRiemann.EulerSpectrum

/-!
# 两组互不相交的极点预算与截面余维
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

variable {D A B : Place F K →₀ ℤ}

theorem true_sections_intersection (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ∀ P, A P = 0 ∨ B P = 0) (D : Place F K →₀ ℤ) :
    trueRiemannRochSpace F K (D+A) ⊓ trueRiemannRochSpace F K (D+B) =
      trueRiemannRochSpace F K D := by
  refine le_antisymm ?_ (le_inf (trueSection_mono F (le_add_of_nonneg_right ha))
    (trueSection_mono F (le_add_of_nonneg_right hb)))
  intro x hx
  by_cases hz : x = 0
  · subst x; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K hz).mpr
  intro P
  rcases hs P with h|h
  · simpa only [Finsupp.add_apply, h, add_zero] using
      (mem_trueRiemannRochSpace_iff F K hz).mp hx.1 P
  · simpa only [Finsupp.add_apply, h, add_zero] using
      (mem_trueRiemannRochSpace_iff F K hz).mp hx.2 P

/-- 两个放宽方向都已达到最大亏量时，内部缺口只由 D 决定。 -/
theorem split_section_gap (hfull : FullConstantField F K)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : ∀ P, A P = 0 ∨ B P = 0)
    {b : ℤ} (hA : sectionDefect F K (D+A) = b)
    (hB : sectionDefect F K (D+B) = b) (hAB : sectionDefect F K (D+A+B) = b) :
    (Module.finrank F (trueRiemannRochSpace F K (D+A+B)) : ℤ) -
      Module.finrank F (trueRiemannRochSpace F K (D+A) ⊔ trueRiemannRochSpace F K (D+B) :
        Submodule F K) = b - sectionDefect F K D := by
  let _ := finite_signed_sections F K hfull (D+A)
  let _ := finite_signed_sections F K hfull (D+B)
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (trueRiemannRochSpace F K (D+A)) (trueRiemannRochSpace F K (D+B))
  rw [true_sections_intersection F K ha hb hs] at he
  unfold sectionDefect at *
  simp only [trueDegreeOf_add] at hA hB hAB
  omega

/-- 两个方向都只需一个正权位置，允许反复增加其系数。 -/
theorem exists_split_budget (hfull : FullConstantField F K)
    (hd : OnTruePlaces F K D) {P Q : Place F K}
    (hp : 0 < truePlaceDegree F K P) (hq : 0 < truePlaceDegree F K Q)
    {b : ℤ} (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b) :
    ∃ n : ℕ, ∀ E : Place F K →₀ ℤ, OnTruePlaces F K E →
      (D + Finsupp.single P (n : ℤ) ≤ E ∨ D + Finsupp.single Q (n : ℤ) ≤ E) →
      sectionDefect F K E = b := by
  obtain ⟨G, hG, he⟩ := hw
  let n := (b + trueDegreeOf F K G - trueDegreeOf F K D + 1).toNat
  refine ⟨n, ?_⟩
  intro E hE h
  have hh (R : Place F K) (hr : 0 < truePlaceDegree F K R)
      (hle : D + Finsupp.single R (n : ℤ) ≤ E) :
      b < trueDegreeOf F K (E-G) := by
    have hpos := trueDegreeOf_nonneg F K (sub_nonneg.mpr hle)
    rw [true_degree_sub, trueDegreeOf_add, trueDegreeOf_single] at hpos
    have hm : (n : ℤ) ≤ (n : ℤ) * truePlaceDegree F K R :=
      le_mul_of_one_le_right (by positivity) (by omega)
    rw [true_degree_sub]
    have hn : b + trueDegreeOf F K G - trueDegreeOf F K D + 1 ≤ (n : ℤ) := by
      unfold n; omega
    omega
  have heg : OnTruePlaces F K (E-G) := by
    intro R hr
    rw [Finsupp.sub_apply, hE R hr, hG R hr, sub_self]
  obtain ⟨x, hx, ht⟩ := exists_effective_translate F K hmax heg (h.elim (hh P hp) (hh Q hq))
  have hle : G ≤ E + trueDivisorFinsupp F K x := by
    rw [← sub_nonneg, add_sub_right_comm]
    exact ht
  have hu := sectionDefect_mono F K hfull hG hle
  rw [he, sectionDefect_principal F K E hx] at hu
  exact le_antisymm (hmax E hE) hu

end FormalDerivativeRiemann.GeneralFunctionField
