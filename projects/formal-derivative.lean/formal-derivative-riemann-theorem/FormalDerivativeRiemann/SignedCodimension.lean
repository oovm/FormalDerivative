import FormalDerivativeRiemann.SignedSections

/-!
# 任意真实除子的单点余维界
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

variable {D E : Place F K →₀ ℤ} {P : Place F K}

private theorem full_le_true (hd : OnTruePlaces F K D)
    (he : ∀ Q, truePlaceDegree F K Q ≠ 0 → E Q = D Q) :
    riemannRochSpace F K E ≤ trueRiemannRochSpace F K D := by
  intro x hx
  by_cases h : x = 0
  · subst x; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K h).mpr
  intro Q
  by_cases hq : truePlaceDegree F K Q = 0
  · rw [hd Q hq, trueDivisor_eq_zero_at_duplicate F K Q hq, add_zero]
  rw [true_place_order_full F K h hq, ← he Q hq]
  exact (mem_riemannRochSpace_iff F K h).mp hx Q

/-- 实际位置的系数保持不动。只在交叠副本上放宽两图空间的限制。 -/
theorem signed_full_budget (hfull : FullConstantField F K) (hd : OnTruePlaces F K D) :
    ∃ E : Place F K →₀ ℤ, (∀ Q, truePlaceDegree F K Q ≠ 0 → E Q = D Q) ∧
      trueRiemannRochSpace F K D = riemannRochSpace F K E := by
  obtain ⟨B, _, _, hb⟩ := exists_full_section_budget F K hfull
    (show 0 ≤ D ⊔ 0 from le_sup_right)
  let E := D + B.filter (fun Q => truePlaceDegree F K Q = 0)
  have he (Q) (hq : truePlaceDegree F K Q ≠ 0) : E Q = D Q := by
    simp [E, hq]
  refine ⟨E, he, le_antisymm ?_ (full_le_true F K hd he)⟩
  intro x hx
  by_cases h : x = 0
  · subst x; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff F K h).mpr
  intro Q
  by_cases hq : truePlaceDegree F K Q = 0
  · have hu : x ∈ riemannRochSpace F K B := hb (trueSection_mono F le_sup_left hx)
    have hE : E Q = B Q := by simp [E, hd Q hq, hq]
    rw [hE]
    exact (mem_riemannRochSpace_iff F K h).mp hu Q
  rw [he Q hq, ← true_place_order_full F K h hq]
  exact (mem_trueRiemannRochSpace_iff F K h).mp hx Q

private theorem true_rank_step_pos (hfull : FullConstantField F K)
    (hd : OnTruePlaces F K D) (hp : 0 < truePlaceDegree F K P) (hpos : 0 < D P) :
    Module.finrank F (trueRiemannRochSpace F K D) ≤
      Module.finrank F (trueRiemannRochSpace F K (D - Finsupp.single P 1)) +
      (truePlaceDegree F K P).toNat := by
  obtain ⟨B, hb, hB⟩ := signed_full_budget F K hfull hd
  let A := B - Finsupp.single P 1
  have hsub : riemannRochSpace F K A ≤ riemannRochSpace F K B := by
    apply riemannRochSpace_mono
    intro Q
    unfold A
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split <;> omega
  have ht : riemannRochSpace F K A ≤ trueRiemannRochSpace F K (D - Finsupp.single P 1) := by
    apply full_le_true
    · intro Q hq
      have hn : Q ≠ P := by rintro rfl; omega
      rw [Finsupp.sub_apply, hd Q hq, Finsupp.single_eq_of_ne hn, sub_zero]
    · intro Q hq
      rw [Finsupp.sub_apply, Finsupp.sub_apply, hb Q hq]
  let _ := finiteDimensional_riemannRochSpace F K B
  let _ := finiteDimensional_riemannRochSpace F K A
  let _ := finite_signed_sections F K hfull (D - Finsupp.single P 1)
  have hle := Submodule.finrank_mono ht
  have hc := riemannRochSpace_quotient_finrank_le' (F := F) (K := K) B P
    (by rwa [hb P hp.ne'])
  rw [placeDegreeFull_eq_toNat_truePlaceDegree F K hp] at hc
  let U := (riemannRochSpace F K A).comap (riemannRochSpace F K B).subtype
  have hm := Submodule.finrank_quotient_add_finrank U
  have hu : Module.finrank F U = Module.finrank F (riemannRochSpace F K A) := by
    rw [← Submodule.finrank_map_subtype_eq (riemannRochSpace F K B) U]
    unfold U
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hsub]
  change Module.finrank F (↥(riemannRochSpace F K B) ⧸ U) ≤ _ at hc
  rw [hB]
  omega

/-- 把 P 的系数平移为正，同时平移相邻的两个截面空间。 -/
theorem true_rank_step (hfull : FullConstantField F K)
    (hd : OnTruePlaces F K D) (hp : 0 < truePlaceDegree F K P) :
    Module.finrank F (trueRiemannRochSpace F K D) ≤
      Module.finrank F (trueRiemannRochSpace F K (D - Finsupp.single P 1)) +
      (truePlaceDegree F K P).toNat := by
  obtain ⟨x, hx, hv⟩ := true_uniformizer F K hp.ne'
  let n := (1 - D P).toNat
  have hn := pow_ne_zero n hx
  let G := trueDivisorFinsupp F K (x^n)
  have hD : OnTruePlaces F K (D+G) := by
    intro Q hq
    rw [Finsupp.add_apply, hd Q hq, trueDivisor_eq_zero_at_duplicate F K Q hq, add_zero]
  have ht : 0 < (D+G) P := by
    rw [Finsupp.add_apply, trueOrder_pow F K hx, hv, mul_one]
    unfold n
    omega
  have h := true_rank_step_pos F K hfull hD hp ht
  rw [show D+G-Finsupp.single P 1 = D-Finsupp.single P 1+G by abel,
    section_rank_principal F K _ hn, section_rank_principal F K _ hn] at h
  exact h

end FormalDerivativeRiemann.GeneralFunctionField
