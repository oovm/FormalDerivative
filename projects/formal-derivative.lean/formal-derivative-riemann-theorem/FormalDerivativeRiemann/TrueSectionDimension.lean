import FormalDerivativeRiemann.ResidualJetBound

/-!
# 真实位置截面的维数上界

两图交叠的第二份记录不计次数，却可能限制截面。先为有限个截面补足
这些位置的极点，再只对正权重位置使用剩余域余维界。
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

private theorem true_order_eq_full {x : K} (hx : x ≠ 0) {P : Place F K}
    (hp : truePlaceDegree F K P ≠ 0) :
    trueDivisorFinsupp F K x P = placeOrderFull F K P x := by
  rcases P with P | Q
  · rw [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P hx, placeOrderFull_inl]
  · have hQ : Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
      by_contra h
      exact hp (by rw [truePlaceDegree_inr, ite_eq_right h])
    rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, ite_eq_left hQ,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hx, placeOrderFull_inr]

/-- 有限个真实截面同时嵌入两图空间；只在零权重处补足约束。 -/
theorem exists_full_section_budget (hfull : FullConstantField F K)
    {D : Place F K →₀ ℤ} (hd : 0 ≤ D) :
    ∃ E : Place F K →₀ ℤ, 0 ≤ E ∧ trueDegreeOf F K E = trueDegreeOf F K D ∧
      trueRiemannRochSpace F K D ≤ riemannRochSpace F K E := by
  let L := trueRiemannRochSpace F K D
  let _ : Module.Finite F L := finite_effective_sections F hfull hd
  let _ : Finite L := Module.finite_of_finite F (M := L)
  let _ : Fintype L := Fintype.ofFinite _
  let B (x : L) := ((-fullPrincipalDivisorFinsupp F K x.val) ⊔ 0).filter
    (fun P => truePlaceDegree F K P = 0)
  have hb (x : L) : 0 ≤ B x := by
    intro P
    unfold B
    rw [Finsupp.filter_apply]
    split
    · exact (show 0 ≤ -fullPrincipalDivisorFinsupp F K x.val ⊔ 0 from le_sup_right) P
    · exact le_rfl
  let T := ∑ x : L, B x
  have ht : 0 ≤ T := sum_nonneg fun x _ => hb x
  have hz : trueDegreeOf F K T = 0 := by
    unfold trueDegreeOf Finsupp.sum
    apply Finset.sum_eq_zero
    intro P _
    change T P * truePlaceDegree F K P = 0
    by_cases hp : truePlaceDegree F K P = 0
    · rw [hp, mul_zero]
    · have e : T P = 0 := by
        unfold T
        rw [Finsupp.finsetSum_apply]
        exact sum_eq_zero fun x _ => by simp [B, hp]
      rw [e, zero_mul]
  refine ⟨D+T, add_nonneg hd ht, by rw [trueDegreeOf_add, hz, add_zero], ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff F K hx0).mpr
  intro P
  rw [Finsupp.add_apply]
  by_cases hp : truePlaceDegree F K P = 0
  · let y : L := ⟨x, hx⟩
    have h₁ : B y ≤ T := single_le_sum (f := B) (fun z _ => hb z) (mem_univ y)
    have h₂ : -placeOrderFull F K P x ≤ B y P := by
      unfold B
      rw [Finsupp.filter_apply, ite_eq_left hp, ← fullPrincipalDivisorFinsupp_apply_placeOrderFull F K hx0]
      exact (show -fullPrincipalDivisorFinsupp F K x ≤ -fullPrincipalDivisorFinsupp F K x ⊔ 0
        from le_sup_left) P
    have h₃ : 0 ≤ D P := hd P
    have h₄ := h₂.trans (h₁ P)
    omega
  · have h := (mem_trueRiemannRochSpace_iff F K hx0).mp hx P
    rw [true_order_eq_full F K hx0 hp] at h
    have ht' : 0 ≤ T P := ht P
    omega

private theorem full_sections_at_zero_weight (hfull : FullConstantField F K)
    {D : Place F K →₀ ℤ} (hz : ∀ P, 0 < truePlaceDegree F K P → D P ≤ 0) :
    Module.finrank F (riemannRochSpace F K D) ≤ 1 := by
  have hle : riemannRochSpace F K D ≤ twoChartH0 F K := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x; exact Submodule.zero_mem _
    have ht : x ∈ trueRiemannRochSpace F K 0 := by
      apply (mem_trueRiemannRochSpace_iff F K hx0).mpr
      intro P
      by_cases hp : truePlaceDegree F K P = 0
      · rw [trueDivisor_eq_zero_at_duplicate F K P hp]; simp
      have h := (mem_riemannRochSpace_iff F K hx0).mp hx P
      have h' := hz P (lt_of_le_of_ne (truePlaceDegree_nonneg F K P) (Ne.symm hp))
      rw [Finsupp.zero_apply, true_order_eq_full F K hx0 hp]
      omega
    apply mem_twoChartH0_of_trueDivisor_eq_zero F K hx0
    ext P
    by_cases hp : truePlaceDegree F K P = 0
    · exact trueDivisor_eq_zero_at_duplicate F K P hp
    have h := section_order_lt F K (Q := 1) hx0 ht (by simp [trueDegreeOf_zero])
      (lt_of_le_of_ne (truePlaceDegree_nonneg F K P) (Ne.symm hp))
    have h' := (mem_trueRiemannRochSpace_iff F K hx0).mp ht P
    simp only [Finsupp.zero_apply, Int.natCast_one] at h h' ⊢
    omega
  rw [← riemannRochSpace_zero_eq_twoChartH0_of_fullConstantField F K hfull] at hle
  let _ := finiteDimensional_riemannRochSpace F K 0
  exact (Submodule.finrank_mono hle).trans_eq
    (riemannRochSpace_zero_finrank_of_fullConstantField F K hfull)

/-- 允许在交叠副本上有正预算：只按真实权重递减。 -/
theorem full_section_dim_le (hfull : FullConstantField F K) (D : Place F K →₀ ℤ) (hd : 0 ≤ D) :
    Module.finrank F (riemannRochSpace F K D) ≤ (trueDegreeOf F K D).toNat + 1 := by
  generalize hn : (trueDegreeOf F K D).toNat = n
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases h : ∃ P, 0 < truePlaceDegree F K P ∧ 0 < D P
    · obtain ⟨P, hp, hv⟩ := h
      let E := D - Finsupp.single P 1
      have he : 0 ≤ E := by
        intro Q
        change 0 ≤ (D - Finsupp.single P 1 : Place F K →₀ ℤ) Q
        rw [Finsupp.sub_apply]
        by_cases hq : Q = P
        · subst Q; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hq, sub_zero]; exact hd Q
      have hle : riemannRochSpace F K E ≤ riemannRochSpace F K D := by
        apply riemannRochSpace_mono
        intro Q
        unfold E
        rw [Finsupp.sub_apply]
        by_cases hq : Q = P
        · subst Q; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hq, sub_zero]
      have hadd := trueDegreeOf_add F K E (Finsupp.single P 1)
      rw [show E + Finsupp.single P 1 = D from sub_add_cancel _ _, trueDegreeOf_single,
        one_mul] at hadd
      have hnE := trueDegreeOf_nonneg F K he
      have hi := ih (trueDegreeOf F K E).toNat (by omega) E he rfl
      let _ := finiteDimensional_riemannRochSpace F K D
      let _ := finiteDimensional_riemannRochSpace F K E
      have hc := riemannRochSpace_quotient_finrank_le' (F := F) (K := K) D P hv
      rw [placeDegreeFull_eq_toNat_truePlaceDegree F K hp] at hc
      let U := (riemannRochSpace F K E).comap (riemannRochSpace F K D).subtype
      have hm := Submodule.finrank_quotient_add_finrank U
      have hu : Module.finrank F U = Module.finrank F (riemannRochSpace F K E) := by
        rw [← Submodule.finrank_map_subtype_eq (riemannRochSpace F K D) U]
        unfold U
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
      change Module.finrank F (↥(riemannRochSpace F K D) ⧸ U) ≤ _ at hc
      omega
    · push Not at h
      exact (full_sections_at_zero_weight F K hfull h).trans (by omega)

/-- 对任意有效预算，真实线性系维数至多是真实次数加一。 -/
theorem true_section_dim_le (hfull : FullConstantField F K) {D : Place F K →₀ ℤ}
    (hd : 0 ≤ D) :
    Module.finrank F (trueRiemannRochSpace F K D) ≤ (trueDegreeOf F K D).toNat + 1 := by
  obtain ⟨E, he, hdeg, hle⟩ := exists_full_section_budget F K hfull hd
  let _ := finiteDimensional_riemannRochSpace F K E
  rw [← hdeg]
  exact (Submodule.finrank_mono hle).trans (full_section_dim_le F K hfull E he)

end FormalDerivativeRiemann.GeneralFunctionField
