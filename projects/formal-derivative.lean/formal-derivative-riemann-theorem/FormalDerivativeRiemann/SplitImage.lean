import FormalDerivativeRiemann.SplitSections

/-!
# 有限截面在整体商空间中的像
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


variable {D A B : Place F K →₀ ℤ} {P : Place F K}

theorem finrank_map_quotient_section (L U : Submodule F K) [Module.Finite F L] :
    Module.finrank F (L.map U.mkQ) + Module.finrank F (L ⊓ U : Submodule F K) =
      Module.finrank F L := by
  have h := (U.mkQ.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  have hk : LinearMap.ker (U.mkQ.domRestrict L) = U.comap L.subtype := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [hk, ← Submodule.finrank_map_subtype_eq L (U.comap L.subtype),
    Submodule.map_comap_subtype] at h
  exact h

theorem split_image_finrank (hfull : FullConstantField F K) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ha' : ∀ R, R ≠ P → A R = 0) (hb' : B P = 0)
    {b : ℤ} (hA : sectionDefect F K (D+A) = b)
    (hB : sectionDefect F K (D+B) = b) (hAB : sectionDefect F K (D+A+B) = b) :
    (Module.finrank F ((trueRiemannRochSpace F K (D+A+B)).map
      (splitSections F K P D).mkQ) : ℤ) = b - sectionDefect F K D := by
  have hs (R : Place F K) : A R = 0 ∨ B R = 0 := by
    by_cases h : R = P
    · exact Or.inr (h.symm ▸ hb')
    exact Or.inl (ha' R h)
  let _ := finite_signed_sections F K hfull (D+A+B)
  have h := finrank_map_quotient_section F K (trueRiemannRochSpace F K (D+A+B))
    (splitSections F K P D)
  rw [splitSections_inter F K D ha hb ha' hb'] at h
  have he := split_section_gap F K hfull ha hb hs hA hB hAB
  omega

/-- 有限预算之外的函数只需要补入其自身有限个极点。 -/
theorem enlarge_split_budget (P : Place F K) (hd : OnTruePlaces F K D)
    (ha : OnTruePlaces F K A) (hb : OnTruePlaces F K B) (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (ha' : ∀ R, R ≠ P → A R = 0) (hb' : B P = 0) (x : K) :
    ∃ A' B' : Place F K →₀ ℤ, A ≤ A' ∧ B ≤ B' ∧
      OnTruePlaces F K A' ∧ OnTruePlaces F K B' ∧
      (∀ R, R ≠ P → A' R = 0) ∧ B' P = 0 ∧
      x ∈ trueRiemannRochSpace F K (D+A'+B') := by
  let G := -(D+trueDivisorFinsupp F K x) ⊔ 0
  have hg : 0 ≤ G := le_sup_right
  have ht : OnTruePlaces F K G := by
    intro R hr
    simp [G, hd R hr, trueDivisor_eq_zero_at_duplicate F K R hr]
  let I := G.filter (fun R => R = P)
  let J := G.filter (fun R => R ≠ P)
  have hi : 0 ≤ I := by
    intro R
    change 0 ≤ I R
    simp only [I, Finsupp.filter_apply]
    split <;> first | exact hg R | exact le_rfl
  have hj : 0 ≤ J := by
    intro R
    change 0 ≤ J R
    simp only [J, Finsupp.filter_apply]
    split <;> first | exact hg R | exact le_rfl
  refine ⟨A+I, B+J, le_add_of_nonneg_right hi, le_add_of_nonneg_right hj, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hr
    simp only [Finsupp.add_apply, I, Finsupp.filter_apply, ha R hr, ht R hr, ite_self, add_zero]
  · intro R hr
    simp only [Finsupp.add_apply, J, Finsupp.filter_apply, hb R hr, ht R hr, ite_self, add_zero]
  · intro R hr
    simp [I, ha' R hr, hr]
  · simp [J, hb']
  by_cases hx : x = 0
  · subst x; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K hx).mpr
  intro R
  have hv : -(D R + trueDivisorFinsupp F K x R) ≤ G R :=
    (show -(D + trueDivisorFinsupp F K x) ≤ G from le_sup_left) R
  have hsum : I R + J R = G R := by by_cases h : R = P <;> simp [I,J,h]
  have h1 : 0 ≤ A R := ha0 R
  have h2 : 0 ≤ B R := hb0 R
  simp only [Finsupp.add_apply]
  omega

end FormalDerivativeRiemann.GeneralFunctionField
