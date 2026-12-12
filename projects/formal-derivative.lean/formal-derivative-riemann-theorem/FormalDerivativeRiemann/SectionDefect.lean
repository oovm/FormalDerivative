import FormalDerivativeRiemann.SignedCodimension

/-!
# 截面亏量的单调性与主除子不变性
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

/-- 加一个真实闭点，截面维数增长不超过次数增长。 -/
noncomputable def sectionDefect (D : Place F K →₀ ℤ) : ℤ :=
  trueDegreeOf F K D - Module.finrank F (trueRiemannRochSpace F K D)

theorem sectionDefect_principal (D : Place F K →₀ ℤ) {x : K} (hx : x ≠ 0) :
    sectionDefect F K (D + trueDivisorFinsupp F K x) = sectionDefect F K D := by
  rw [sectionDefect, sectionDefect, trueDegreeOf_add, trueDegreeOf_trueDivisorFinsupp F K hx,
    add_zero, section_rank_principal F K D hx]

private theorem sectionDefect_mono_true (hfull : FullConstantField F K)
    {D E : Place F K →₀ ℤ} (hd : OnTruePlaces F K D) (he : OnTruePlaces F K E) (hle : D ≤ E) :
    sectionDefect F K D ≤ sectionDefect F K E := by
  generalize hn : (trueDegreeOf F K (E-D)).toNat = n
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases h : D = E
    · exact le_of_eq (congrArg _ h)
    have hex : ∃ P, D P < E P := by
      by_contra! hh
      exact h (le_antisymm hle hh)
    obtain ⟨P, hp⟩ := hex
    have hw : 0 < truePlaceDegree F K P := by
      have h0 := truePlaceDegree_nonneg F K P
      by_contra! hz
      have hu := le_antisymm hz h0
      rw [he P hu, hd P hu] at hp
      exact lt_irrefl _ hp
    let A := E - Finsupp.single P 1
    have ha : OnTruePlaces F K A := by
      intro Q hq
      have hne : Q ≠ P := by rintro rfl; omega
      simp [A, he Q hq, Finsupp.single_eq_of_ne hne]
    have hda : D ≤ A := by
      intro Q
      have ht := hle Q
      unfold A
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split
      · subst Q; omega
      · simpa using ht
    have hA : trueDegreeOf F K A = trueDegreeOf F K E - truePlaceDegree F K P := by
      unfold A
      rw [true_degree_sub, trueDegreeOf_single, one_mul]
    have hpos := trueDegreeOf_nonneg F K (sub_nonneg.mpr hda : 0 ≤ A - D)
    have hlt : (trueDegreeOf F K (A-D)).toNat < n := by
      rw [true_degree_sub] at hn hpos ⊢
      omega
    apply (ih _ hlt ha hda rfl).trans
    have hr := true_rank_step F K hfull he hw
    change _ ≤ Module.finrank F (trueRiemannRochSpace F K A) + _ at hr
    unfold sectionDefect
    omega

/-- 上方预算允许在重复副本上有额外系数；这些系数不进入次数或截面。 -/
theorem sectionDefect_mono (hfull : FullConstantField F K) {D E : Place F K →₀ ℤ}
    (hd : OnTruePlaces F K D) (hle : D ≤ E) :
    sectionDefect F K D ≤ sectionDefect F K E := by
  let T := E.filter (fun P => truePlaceDegree F K P ≠ 0)
  have ht : OnTruePlaces F K T := by intro P hp; simp [T, hp]
  have hdt : D ≤ T := by
    intro P
    by_cases hp : truePlaceDegree F K P = 0
    · exact le_of_eq ((hd P hp).trans (ht P hp).symm)
    · simpa [T, hp] using hle P
  have hdeg : trueDegreeOf F K (E-T) = 0 := by
    unfold trueDegreeOf Finsupp.sum
    apply sum_eq_zero
    intro P _
    change (E-T) P * truePlaceDegree F K P = 0
    by_cases hp : truePlaceDegree F K P = 0 <;> simp [T, hp]
  rw [true_degree_sub, sub_eq_zero] at hdeg
  have hs : trueRiemannRochSpace F K E ≤ trueRiemannRochSpace F K T := by
    intro x hx
    by_cases hz : x = 0
    · subst x; exact Submodule.zero_mem _
    apply (mem_trueRiemannRochSpace_iff F K hz).mpr
    intro P
    by_cases hp : truePlaceDegree F K P = 0
    · rw [ht P hp, trueDivisor_eq_zero_at_duplicate F K P hp, add_zero]
    simpa [T, hp] using (mem_trueRiemannRochSpace_iff F K hz).mp hx P
  let _ := finite_signed_sections F K hfull T
  have hr := Submodule.finrank_mono hs
  apply (sectionDefect_mono_true F K hfull hd ht hdt).trans
  unfold sectionDefect
  omega

end FormalDerivativeRiemann.GeneralFunctionField
