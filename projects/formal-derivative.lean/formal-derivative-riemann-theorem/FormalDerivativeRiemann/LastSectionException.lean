import FormalDerivativeRiemann.GapProportional

/-!
# 真实位置及最后一个偏离稳定维数的除子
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

theorem exists_two_true_places (hfull : FullConstantField F K) :
    ∃ P Q, 0 < truePlaceDegree F K P ∧ 0 < truePlaceDegree F K Q ∧ P ≠ Q := by
  obtain ⟨H, ht, hh⟩ := exists_degree_one_divisor F K hfull
  have hex : ∃ P, 0 < truePlaceDegree F K P := by
    by_contra! ha
    have hz : H = 0 := by
      ext P
      exact ht P (le_antisymm (ha P) (truePlaceDegree_nonneg F K P))
    rw [hz, trueDegreeOf_zero] at hh
    contradiction
  obtain ⟨P, hp⟩ := hex
  obtain ⟨x, hx, hu⟩ := true_uniformizer F K hp.ne'
  by_contra! h
  have hdiv : trueDivisorFinsupp F K x = Finsupp.single P 1 := by
    ext R
    by_cases hr : R = P
    · subst R; simpa using hu
    have h0 : truePlaceDegree F K R = 0 := le_antisymm
      (not_lt.mp (fun hv => hr (h P R hp hv).symm)) (truePlaceDegree_nonneg F K R)
    rw [trueDivisor_eq_zero_at_duplicate F K R h0, Finsupp.single_eq_of_ne hr]
  have hi := trueDegreeOf_trueDivisorFinsupp F K hx
  rw [hdiv, trueDegreeOf_single, one_mul] at hi
  omega

theorem onTrue_le_of_degree (hd : OnTruePlaces F K D) (he : OnTruePlaces F K E)
    (h : trueDegreeOf F K (E ⊔ D) ≤ trueDegreeOf F K E) : D ≤ E := by
  intro R
  by_contra! ht
  have hp : 0 < truePlaceDegree F K R := by
    have := truePlaceDegree_nonneg F K R
    by_contra! hn
    have hh := le_antisymm hn this
    rw [hd R hh, he R hh] at ht
    omega
  have hl : E + Finsupp.single R 1 ≤ (E ⊔ D) := by
    intro S
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.sup_apply]
    split
    · subst S; omega
    · omega
  have hu := trueDegreeOf_nonneg F K (sub_nonneg.mpr hl)
  rw [true_degree_sub, trueDegreeOf_add, trueDegreeOf_single, one_mul] at hu
  omega

theorem exists_last_exception (hfull : FullConstantField F K)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b) :
    ∃ E, OnTruePlaces F K E ∧ sectionDefect F K E < b ∧
      ∀ D, OnTruePlaces F K D → sectionDefect F K D < b →
        trueDegreeOf F K D ≤ trueDegreeOf F K E := by
  obtain ⟨G, hg, he⟩ := hw
  let M := b + trueDegreeOf F K G
  have hbound (D) (hd : OnTruePlaces F K D) (hl : sectionDefect F K D < b) :
      trueDegreeOf F K D ≤ M := by
    by_contra! h
    obtain ⟨x, hx, hdx⟩ := exists_effective_translate F K hmax (onTrue_sub F K hd hg)
      (by rw [true_degree_sub]; unfold M at h; omega)
    have hle : G ≤ D + trueDivisorFinsupp F K x := by
      rw [← sub_nonneg, add_sub_right_comm]
      exact hdx
    have hh := sectionDefect_mono F K hfull hg hle
    rw [he, sectionDefect_principal F K D hx] at hh
    omega
  let p := fun n : ℕ => ∃ D, OnTruePlaces F K D ∧ sectionDefect F K D < b ∧
    M - trueDegreeOf F K D = (n : ℤ)
  have hex : ∃ n, p n := by
    obtain ⟨H, ht, hh⟩ := exists_degree_one_divisor F K hfull
    let k := (-b).toNat + 1
    let R := (0 : Place F K →₀ ℤ) - k • H
    have hr : OnTruePlaces F K R := by intro S hs; simp [R, ht S hs]
    have hl : sectionDefect F K R < b := by
      unfold sectionDefect R
      rw [true_degree_sub, trueDegreeOf_zero, trueDegreeOf_nsmul_graph, hh, mul_one]
      unfold k; omega
    exact ⟨_, R, hr, hl, (Int.toNat_of_nonneg (sub_nonneg.mpr (hbound _ hr hl))).symm⟩
  obtain ⟨E, he, hl, hen⟩ := Nat.find_spec hex
  refine ⟨E, he, hl, ?_⟩
  intro D hd hlt
  have ht := Int.toNat_of_nonneg (sub_nonneg.mpr (hbound _ hd hlt))
  have hmin := Nat.find_min' hex
    (show p (M - trueDegreeOf F K D).toNat from ⟨D, hd, hlt, ht.symm⟩)
  omega

end FormalDerivativeRiemann.GeneralFunctionField
