import FormalDerivativeRiemann.SplitImage

/-!
# 整体分解商的有限性与精确维数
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


variable {D A B : Place F K →₀ ℤ} {P Q : Place F K} {b : ℤ}

theorem onTrue_add (hd : OnTruePlaces F K D) (ha : OnTruePlaces F K A) :
    OnTruePlaces F K (D+A) := by
  intro R hr
  rw [Finsupp.add_apply, hd R hr, ha R hr, add_zero]

theorem onTrue_sub (hd : OnTruePlaces F K D) (ha : OnTruePlaces F K A) :
    OnTruePlaces F K (D-A) := by
  intro R hr
  rw [Finsupp.sub_apply, hd R hr, ha R hr, sub_zero]

theorem onTrue_single (hp : 0 < truePlaceDegree F K P) (z : ℤ) :
    OnTruePlaces F K (Finsupp.single P z) := by
  intro R hr
  exact Finsupp.single_eq_of_ne (by rintro rfl; omega)

theorem split_quotient_rank (hfull : FullConstantField F K) (hd : OnTruePlaces F K D)
    (hp : 0 < truePlaceDegree F K P) (hq : 0 < truePlaceDegree F K Q) (hne : P ≠ Q)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b) :
    Module.Finite F (K ⧸ splitSections F K P D) ∧
    (Module.finrank F (K ⧸ splitSections F K P D) : ℤ) = b - sectionDefect F K D := by
  obtain ⟨n, h⟩ := exists_split_budget F K hfull hd hp hq hmax hw
  let A := Finsupp.single P (n : ℤ)
  let B := Finsupp.single Q (n : ℤ)
  let U := splitSections F K P D
  let L := trueRiemannRochSpace F K (D+A+B)
  have ha : OnTruePlaces F K A := onTrue_single F K hp _
  have hb : OnTruePlaces F K B := onTrue_single F K hq _
  have ha0 : 0 ≤ A := by intro R; simp [A, Finsupp.single_apply]; split <;> simp
  have hb0 : 0 ≤ B := by intro R; simp [B, Finsupp.single_apply]; split <;> simp
  have ha' (R) (hr : R ≠ P) : A R = 0 := Finsupp.single_eq_of_ne hr
  have hb' : B P = 0 := Finsupp.single_eq_of_ne hne
  have rank (I J : Place F K →₀ ℤ) (hi : A ≤ I) (hj : B ≤ J)
      (hit : OnTruePlaces F K I) (hjt : OnTruePlaces F K J)
      (hi' : ∀ R, R ≠ P → I R = 0) (hj' : J P = 0) :
      (Module.finrank F ((trueRiemannRochSpace F K (D+I+J)).map U.mkQ) : ℤ) =
        b - sectionDefect F K D := by
    have hdi : D+A ≤ D+I := add_le_add_right hi _
    have hdj : D+B ≤ D+J := add_le_add_right hj _
    have hi0 := ha0.trans hi
    have hj0 := hb0.trans hj
    exact split_image_finrank F K hfull hi0 hj0 hi' hj'
      (h _ (onTrue_add F K hd hit) (Or.inl hdi))
      (h _ (onTrue_add F K hd hjt) (Or.inr hdj))
      (h _ (onTrue_add F K (onTrue_add F K hd hit) hjt)
        (Or.inl (hdi.trans (le_add_of_nonneg_right hj0))))
  have hr : (Module.finrank F (L.map U.mkQ) : ℤ) = b - sectionDefect F K D :=
    rank A B le_rfl le_rfl ha hb ha' hb'
  let _ : Module.Finite F L := finite_signed_sections F K hfull _
  have hall : L.map U.mkQ = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    obtain ⟨I, J, hi, hj, hit, hjt, hi', hj', hx⟩ :=
      enlarge_split_budget F K P hd ha hb ha0 hb0 ha' hb' x
    let V := trueRiemannRochSpace F K (D+I+J)
    let _ : Module.Finite F V := finite_signed_sections F K hfull _
    have hh : L ≤ V := trueSection_mono F (add_le_add (add_le_add_right hi _) hj)
    have hr' : (Module.finrank F (V.map U.mkQ) : ℤ) = b - sectionDefect F K D :=
      rank I J hi hj hit hjt hi' hj'
    have heq : L.map U.mkQ = V.map U.mkQ :=
      Submodule.eq_of_le_of_finrank_le (Submodule.map_mono hh) (by omega)
    rw [heq]
    exact ⟨x, hx, rfl⟩
  have hsur : Function.Surjective (U.mkQ.domRestrict L) :=
    LinearMap.range_eq_top.mp (by rw [LinearMap.range_domRestrict, hall])
  have hfin := Module.Finite.of_surjective (U.mkQ.domRestrict L) hsur
  rw [hall, finrank_top] at hr
  exact ⟨hfin, hr⟩

end FormalDerivativeRiemann.GeneralFunctionField
