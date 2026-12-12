import FormalDerivativeRiemann.SectionDefect

/-!
# 投影极点的倍数在主除子平移下覆盖任意真实除子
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

variable {E : Place F K →₀ ℤ}

/-- 每个真实位置都可用投影线性系的一项覆盖。 -/
theorem projection_covers_place (he : 0 ≤ E)
    (hx : functionFieldX F K ∈ trueRiemannRochSpace F K E)
    (P : Place F K) (hp : truePlaceDegree F K P ≠ 0) :
    ∃ (n : ℕ) (x : K), x ≠ 0 ∧ Finsupp.single P (1 : ℤ) ≤
      n • E + trueDivisorFinsupp F K x := by
  have h1 : trueDivisorFinsupp F K (1 : K) = 0 := by
    simpa only [map_one] using trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
  have hs (n : ℕ) (x : K) (hn : x ≠ 0) (hm : x ∈ trueRiemannRochSpace F K (n • E))
      (ho : 1 ≤ (n • E + trueDivisorFinsupp F K x) P) :
      Finsupp.single P (1 : ℤ) ≤ n • E + trueDivisorFinsupp F K x := by
    intro Q
    by_cases h : Q = P
    · subst Q; rwa [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h]
    exact (mem_trueRiemannRochSpace_iff F K hn).mp hm Q
  rcases P with p | p
  · let r := placeDegree F K p
    let q := Fintype.card F ^ r
    let X := functionFieldX F K
    have hr : 0 < r := placeDegree_pos F K p
    have hq : 1 < q := one_lt_pow₀ Fintype.one_lt_card hr.ne'
    have hne : X^q - X ≠ 0 := by
      have h := projectionElement_ne_zero F K hr
      have hin : Function.Injective (algebraMap (ringOfIntegers F K) K) :=
        IsFractionRing.injective _ _
      have hh := (map_ne_zero_iff _ hin).mpr h
      rw [projectionElement, projectionPolynomial, map_sub, map_pow, map_sub, map_pow,
        ← functionFieldX_eq_algebraMap_X] at hh
      exact hh
    have hm : X^q ∈ trueRiemannRochSpace F K (q • E) := by
      apply (mem_trueRiemannRochSpace_iff F K (pow_ne_zero q (functionFieldX_ne_zero F K))).mpr
      intro Q
      rw [Finsupp.smul_apply, nsmul_eq_mul, trueOrder_pow F K (functionFieldX_ne_zero F K),
        ← mul_add]
      exact mul_nonneg (by positivity)
        ((mem_trueRiemannRochSpace_iff F K (functionFieldX_ne_zero F K)).mp hx Q)
    have hle : E ≤ q • E := by simpa using nsmul_le_nsmul_left he hq.le
    have hi : orderAtLeast F K (.inl p) 0 X := by
      unfold X
      rw [functionFieldX_eq_algebraMap_X]
      exact finite_integral_order p _
    have hv := (finite_frobenius_error p X hi (dvd_refl r)).resolve_left hne
    refine ⟨q, X^q-X, hne, hs _ _ hne (Submodule.sub_mem _ hm (trueSection_mono F hle hx)) ?_⟩
    rw [Finsupp.add_apply]
    exact hv.trans (le_add_of_nonneg_left ((show 0 ≤ q • E from he.trans hle) _))
  · have hover : p.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
      by_contra h
      exact hp (by rw [truePlaceDegree_inr, ite_eq_right h])
    have hpos : 0 < (p.asIdeal.ramificationIdx ↥(infinityPolynomials F K) : ℤ) := by
      have _ : p.asIdeal.IsPrime := p.isPrime
      exact_mod_cast Ideal.ramificationIdx_pos ↥(infinityPolynomials F K) p.asIdeal
    have hX := functionFieldX_ne_zero F K
    have hu := (mem_trueRiemannRochSpace_iff F K hX).mp hx (.inr p)
    have hv := infinityOrder_functionFieldXInv_eq_ramificationIdx F K p hover
    have ho := true_place_order_full F K (inv_ne_zero hX) hp
    rw [true_divisor_inv F K hX, Finsupp.neg_apply, placeOrderFull_inr] at ho
    unfold functionFieldXInv at hv
    have hh : 0 < infinityOrder F K p (functionFieldX F K)⁻¹ := lt_of_lt_of_eq hpos hv.symm
    refine ⟨1, 1, one_ne_zero, ?_⟩
    rw [one_smul, h1, add_zero]
    intro Q
    by_cases h : Q = Sum.inr p
    · subst Q; rw [Finsupp.single_eq_same]; rw [← ho] at hh; omega
    rw [Finsupp.single_eq_of_ne h]
    exact he Q

/-- 只遍历原除子的有限支撑，所有局部见证取乘积。 -/
theorem projection_covers_divisor (he : 0 ≤ E)
    (hx : functionFieldX F K ∈ trueRiemannRochSpace F K E)
    {D : Place F K →₀ ℤ} (hd : OnTruePlaces F K D) :
    ∃ (n : ℕ) (x : K), x ≠ 0 ∧ D ≤ n • E + trueDivisorFinsupp F K x := by
  have hs (s : Finset (Place F K)) :
      ∃ (n : ℕ) (x : K), x ≠ 0 ∧ 0 ≤ n • E + trueDivisorFinsupp F K x ∧
        ∀ P ∈ s, D P ≤ (n • E + trueDivisorFinsupp F K x) P := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 : trueDivisorFinsupp F K (1 : K) = 0 := by
        simpa only [map_one] using trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
      exact ⟨0, 1, one_ne_zero, by simp [h1], by simp⟩
    | @insert P s _ ih =>
      obtain ⟨n, x, hn, hb, ht⟩ := ih
      by_cases h : D P ≤ 0
      · refine ⟨n, x, hn, hb, ?_⟩
        intro Q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact h.trans (hb _)
        exact ht Q hq
      have hp : truePlaceDegree F K P ≠ 0 := fun hz => h (hd P hz).le
      obtain ⟨k, y, hy, hy'⟩ := projection_covers_place F K he hx P hp
      let m := (D P).toNat
      let A := n • E + trueDivisorFinsupp F K x
      let B := k • E + trueDivisorFinsupp F K y
      have hb' : 0 ≤ B := by
        refine le_trans ?_ hy'
        intro Q
        rw [Finsupp.single_apply]; split <;> simp
      have hpow : trueDivisorFinsupp F K (y^m) = m • trueDivisorFinsupp F K y := by
        ext Q
        rw [trueOrder_pow F K hy, Finsupp.smul_apply, nsmul_eq_mul]
      have heq : (n + m*k) • E + trueDivisorFinsupp F K (x * y^m) = A + m • B := by
        rw [trueDivisorFinsupp_mul F K hn (pow_ne_zero _ hy),
          hpow, add_smul, mul_smul]
        unfold A B
        rw [smul_add]
        abel
      refine ⟨n + m*k, x * y^m, mul_ne_zero hn (pow_ne_zero _ hy), ?_⟩
      rw [heq]
      have hm : 0 ≤ m • B := nsmul_nonneg hb' _
      refine ⟨add_nonneg hb hm, ?_⟩
      intro Q hq
      rw [Finsupp.add_apply]
      rcases mem_insert.mp hq with rfl | hq
      · apply le_add_of_nonneg_of_le (hb _)
        have hu : (1 : ℤ) ≤ B Q := by simpa only [Finsupp.single_eq_same] using hy' Q
        rw [Finsupp.smul_apply, nsmul_eq_mul]
        exact (show D Q ≤ (m : ℤ) by unfold m; omega).trans
          (le_mul_of_one_le_right (by positivity) hu)
      exact (ht Q hq).trans (le_add_of_nonneg_right (hm _))
  obtain ⟨n, x, hn, hb, ht⟩ := hs D.support
  refine ⟨n, x, hn, fun P => ?_⟩
  by_cases h : P ∈ D.support
  · exact ht P h
  rw [Finsupp.notMem_support_iff.mp h]
  exact hb P

end FormalDerivativeRiemann.GeneralFunctionField
