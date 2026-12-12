import FormalDerivativeRiemann.GapDual

/-!
# 局部条件的并与对偶泛函的共同预算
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

theorem onTrue_sup (hd : OnTruePlaces F K D) (he : OnTruePlaces F K E) :
    OnTruePlaces F K (D ⊔ E) := by
  intro R hr
  simp [hd R hr, he R hr]

private theorem stable_section_sum (hfull : FullConstantField F K)
    (hd : OnTruePlaces F K D) (he : OnTruePlaces F K E)
    {I : Place F K →₀ ℤ} (hi : OnTruePlaces F K I)
    (h : ∀ G, OnTruePlaces F K G → (D ⊓ E) + I ≤ G → sectionDefect F K G = b) :
    trueRiemannRochSpace F K ((D ⊔ E) + I) =
      trueRiemannRochSpace F K (D + I) ⊔ trueRiemannRochSpace F K (E + I) := by
  let A := D - (D ⊓ E)
  let B := E - (D ⊓ E)
  let T := (D ⊓ E) + I
  have ha : 0 ≤ A := sub_nonneg.mpr inf_le_left
  have hb : 0 ≤ B := sub_nonneg.mpr inf_le_right
  have hs (R) : A R = 0 ∨ B R = 0 := by
    simp only [A, B, Finsupp.sub_apply, Finsupp.inf_apply]; omega
  have he1 : T + A = D + I := by unfold T A; abel
  have he2 : T + B = E + I := by unfold T B; abel
  have he3 : T + A + B = (D ⊔ E) + I := by
    ext R
    simp only [T, A, B, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.sup_apply,
      Finsupp.inf_apply]
    omega
  have ht : T ≤ T + A + B :=
    (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right hb)
  have hh := split_section_gap F K hfull ha hb hs (D := T) (b := b)
    (h _ (he1.symm ▸ onTrue_add F K hd hi) (le_add_of_nonneg_right ha))
    (h _ (he2.symm ▸ onTrue_add F K he hi) (le_add_of_nonneg_right hb))
    (h _ (he3.symm ▸ onTrue_add F K (onTrue_sup F K hd he) hi) ht)
  have hti : OnTruePlaces F K T := by
    apply onTrue_add F K _ hi
    intro R hr
    simp [hd R hr, he R hr]
  rw [he3, he1, he2, h T hti le_rfl] at hh
  let _ := finite_signed_sections F K hfull ((D ⊔ E) + I)
  symm
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le (trueSection_mono F (add_le_add_left le_sup_left _))
      (trueSection_mono F (add_le_add_left le_sup_right _)))
  omega

theorem gapDual_sup (hfull : FullConstantField F K)
    (hd : OnTruePlaces F K D) (he : OnTruePlaces F K E)
    (hp : 0 < truePlaceDegree F K P)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b)
    {φ : Module.Dual F K} (hφ : φ ∈ gapDual F K P D) (hψ : φ ∈ gapDual F K P E) :
    φ ∈ gapDual F K P (D ⊔ E) := by
  have hmin : OnTruePlaces F K (D ⊓ E) := by
    intro R hr
    simp [hd R hr, he R hr]
  obtain ⟨n, hn⟩ := exists_split_budget F K hfull hmin hp hp hmax hw
  have h1 := (Submodule.mem_dualAnnihilator _).mp hφ
  have h2 := (Submodule.mem_dualAnnihilator _).mp hψ
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  suffices φ x = 0 ∧ φ y = 0 by rw [this.1, this.2, add_zero]
  constructor
  · rcases le_total (D P) (E P) with h|h
    · apply h2
      exact (show partialSections F K {P} E ≤ splitSections F K P E from le_sup_left) ((partialSections_mono F K (D := D ⊔ E) (A := E) (S := {P})
        (by intro R hr; obtain rfl : R = P := hr; simp [h])) hx)
    · apply h1
      exact (show partialSections F K {P} D ≤ splitSections F K P D from le_sup_left)
        ((partialSections_mono F K (D := D ⊔ E) (A := D) (S := {P})
          (by intro R hr; obtain rfl : R = P := hr; simp [h])) hx)
  · by_cases hz : y = 0
    · simp [hz]
    let k := max (n : ℤ) (-((D ⊔ E) P) - trueDivisorFinsupp F K y P)
    let I := Finsupp.single P k
    have hi : OnTruePlaces F K I := onTrue_single F K hp _
    have hl : Finsupp.single P (n : ℤ) ≤ I := by
      intro R
      simp only [I, Finsupp.single_apply]
      split <;> simp [k]
    have hm : y ∈ trueRiemannRochSpace F K ((D ⊔ E) + I) := by
      apply (mem_trueRiemannRochSpace_iff F K hz).mpr
      intro R
      rw [Finsupp.add_apply]
      by_cases hr : R = P
      · subst R; rw [show I P = k from Finsupp.single_eq_same]
        unfold k; omega
      · rw [show I R = 0 from Finsupp.single_eq_of_ne hr]
        have hh := (partialSections_apply F K hy (show R ∈ ({P} : Set _)ᶜ from hr)).resolve_left hz
        omega
    rw [stable_section_sum F K hfull hd he hi (b := b)
      (fun G hg hle => hn G hg (Or.inl ((add_le_add_right hl _).trans hle)))] at hm
    have hu (G : Place F K →₀ ℤ) : trueRiemannRochSpace F K (G + I) ≤ splitSections F K P G := by
      rw [← partialSections_inter F K {P}]
      exact inf_le_right.trans ((partialSections_mono F K (fun R hr => by
        rw [Finsupp.add_apply, show I R = 0 from Finsupp.single_eq_of_ne hr, add_zero])).trans
          (show partialSections F K {P}ᶜ G ≤ splitSections F K P G from le_sup_right))
    obtain ⟨u, hu', v, hv', rfl⟩ := Submodule.mem_sup.mp hm
    rw [map_add, h1 _ (hu D hu'), h2 _ (hu E hv'), add_zero]

end FormalDerivativeRiemann.GeneralFunctionField
