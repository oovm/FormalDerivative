import FormalDerivativeRiemann.ProjectionCover

/-!
# 由投影截面得到一致的黎曼不等式和高次数稳定性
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

/-- 投影矩形族给出的固定损失对所有真实除子同时成立。 -/
theorem exists_sectionDefect_bound (hfull : FullConstantField F K) :
    ∃ B : ℤ, ∀ D, OnTruePlaces F K D → sectionDefect F K D ≤ B := by
  let b := Field.powerBasisOfFiniteOfSeparable F⟮X⟯ K
  obtain ⟨E, he, hE, hx⟩ := exists_projection_pole F K
  obtain ⟨C, hc, hC⟩ := projection_family_sections F b he hx
  refine ⟨trueDegreeOf F K C, ?_⟩
  intro D hd
  obtain ⟨n, x, hn, hl⟩ := projection_covers_divisor F K he hx hd
  have hle : D ≤ C + n • E + trueDivisorFinsupp F K x :=
    hl.trans (add_le_add_left (le_add_of_nonneg_left hc) _)
  have h := sectionDefect_mono F K hfull hd hle
  rw [sectionDefect_principal F K _ hn] at h
  apply h.trans
  have hr := projection_family_dim F hfull b n (add_nonneg hc (nsmul_nonneg he n)) (hC n)
  have hm : n * Module.finrank F⟮X⟯ K ≤
      Module.finrank F (trueRiemannRochSpace F K (C + n • E)) := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ n)).trans hr
  rw [sectionDefect, trueDegreeOf_add, trueDegreeOf_nsmul_graph, hE]
  rw [← Nat.cast_mul]
  omega

/-- 不借用曲线亏格。取整数亏量的最大值，并保留达到它的真实除子。 -/
theorem exists_max_sectionDefect (hfull : FullConstantField F K) :
    ∃ A, OnTruePlaces F K A ∧ ∀ D, OnTruePlaces F K D →
      sectionDefect F K D ≤ sectionDefect F K A := by
  obtain ⟨B, hb⟩ := exists_sectionDefect_bound F K hfull
  let p := fun n : ℕ => ∃ D, OnTruePlaces F K D ∧ B - sectionDefect F K D = (n : ℤ)
  have hex : ∃ n, p n := by
    have h0 : OnTruePlaces F K 0 := fun _ _ => rfl
    exact ⟨_, 0, h0, (Int.toNat_of_nonneg (sub_nonneg.mpr (hb 0 h0))).symm⟩
  obtain ⟨A, ha, he⟩ := Nat.find_spec hex
  refine ⟨A, ha, ?_⟩
  intro D hd
  have ht := Int.toNat_of_nonneg (sub_nonneg.mpr (hb D hd))
  have hmin := Nat.find_min' hex (show p (B - sectionDefect F K D).toNat from ⟨D, hd, ht.symm⟩)
  omega

theorem exists_effective_translate {B : ℤ}
    (hb : ∀ D, OnTruePlaces F K D → sectionDefect F K D ≤ B)
    {D : Place F K →₀ ℤ} (hd : OnTruePlaces F K D) (hn : B < trueDegreeOf F K D) :
    ∃ x : K, x ≠ 0 ∧ 0 ≤ D + trueDivisorFinsupp F K x := by
  have h := hb D hd
  unfold sectionDefect at h
  have ht : 0 < Module.finrank F (trueRiemannRochSpace F K D) := by omega
  have _ := Module.nontrivial_of_finrank_pos ht
  obtain ⟨x, hx⟩ := exists_ne (0 : trueRiemannRochSpace F K D)
  have hx0 : x.val ≠ 0 := fun hz => hx (Subtype.ext hz)
  exact ⟨x.val, hx0, (mem_trueRiemannRochSpace_iff F K hx0).mp x.property⟩

/-- 高次数时每一类都有有效代表，且维数由次数精确决定。 -/
theorem exists_stable_section_rank (hfull : FullConstantField F K) :
    ∃ B N : ℤ, ∀ D, OnTruePlaces F K D → N ≤ trueDegreeOf F K D →
      (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) = trueDegreeOf F K D - B ∧
      ∃ x : K, x ≠ 0 ∧ 0 ≤ D + trueDivisorFinsupp F K x := by
  obtain ⟨A, ha, hmax⟩ := exists_max_sectionDefect F K hfull
  let B := sectionDefect F K A
  refine ⟨B, max B (B + trueDegreeOf F K A) + 1, ?_⟩
  intro D hd hn
  have hda : OnTruePlaces F K (D-A) := by
    intro P hp
    rw [Finsupp.sub_apply, hd P hp, ha P hp, sub_self]
  obtain ⟨x, hx, hle⟩ := exists_effective_translate F K hmax hda
    (by rw [true_degree_sub]; change B < _; omega)
  have hu : A ≤ D + trueDivisorFinsupp F K x := by
    rw [← sub_nonneg, add_sub_right_comm]
    exact hle
  have h := sectionDefect_mono F K hfull ha hu
  rw [sectionDefect_principal F K D hx] at h
  have heq : sectionDefect F K D = B := le_antisymm (hmax D hd) h
  refine ⟨?_, exists_effective_translate F K hmax hd (by change B < _; omega)⟩
  unfold sectionDefect at heq
  omega

end FormalDerivativeRiemann.GeneralFunctionField
