import FormalDerivativeElementary.FunctionField.TrueDegree
import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import FormalDerivative.Algebra.FunctionFieldTraceIntegralityConverse

/-!
# 只在真实位置限制极点的线性系

主除子经乘法变为和，次数读数由乘积公式消去。倒数图上不在 Y=0
之上的副本已在有限图检查，不能再附加一条无极点约束。
-/

namespace FormalDerivative

open FormalDerivative FunctionField
open scoped Polynomial RatFunc

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

theorem trueDivisorFinsupp_const {c : F} (hc : c ≠ 0) :
    trueDivisorFinsupp F K (algebraMap F K c) = 0 := by
  have h : algebraMap F K c ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hc
  ext P
  rcases P with P | Q
  · rw [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P h,
      placeOrder_algebraMap_const F K P hc, Finsupp.zero_apply]
  · rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply,
      infinityPrincipalDivisor_eq_infinityOrder F K Q h,
      infinityOrder_algebraMap_const F K Q hc, ite_self, Finsupp.zero_apply]

/-- 在真实主除子上，和的阶至少是两项阶的下界；冗余副本恒为零。 -/
theorem trueDivisorFinsupp_add_ge_min {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) (P : Place F K) :
    min (trueDivisorFinsupp F K x P) (trueDivisorFinsupp F K y P) ≤
      trueDivisorFinsupp F K (x + y) P := by
  have h := placeOrderFull_add_ge_min F K P (x := x) (y := y) hxy
  rcases P with P | Q
  · rw [trueDivisorFinsupp_inl, trueDivisorFinsupp_inl, trueDivisorFinsupp_inl,
      principalDivisor_eq_placeOrder F K P hx, principalDivisor_eq_placeOrder F K P hy,
      principalDivisor_eq_placeOrder F K P hxy]
    exact h
  · simp only [trueDivisorFinsupp_inr, infinityPartFinsupp_apply,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hx,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hy,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hxy]
    split_ifs
    · exact h
    · simp

/-- 对无冗余的 D，非零截面恰好由 D + div f 逐点非负定义。 -/
noncomputable def trueRiemannRochSpace (D : Place F K →₀ ℤ) : Submodule F K where
  carrier := {x | x = 0 ∨ ∀ P, 0 ≤ D P + trueDivisorFinsupp F K x P}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · rwa [hx0, zero_add]
    by_cases hy0 : y = 0
    · rwa [hy0, add_zero]
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    refine Or.inr fun P => ?_
    have h1 := Or.resolve_left hx hx0 P
    have h2 := Or.resolve_left hy hy0 P
    have h3 := trueDivisorFinsupp_add_ge_min F K hx0 hy0 hxy P
    omega
  smul_mem' := by
    intro c x hx
    rw [Algebra.smul_def]
    by_cases hc : c = 0
    · exact Or.inl (by rw [hc, map_zero, zero_mul])
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    have hc' : algebraMap F K c ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hc
    refine Or.inr fun P => ?_
    rw [trueDivisorFinsupp_mul F K hc' hx0, trueDivisorFinsupp_const F K hc, zero_add]
    exact Or.resolve_left hx hx0 P

theorem mem_trueRiemannRochSpace_iff {D : Place F K →₀ ℤ} {x : K} (hx : x ≠ 0) :
    x ∈ trueRiemannRochSpace F K D ↔ ∀ P, 0 ≤ D P + trueDivisorFinsupp F K x P :=
  ⟨fun h => Or.resolve_left h hx, fun h => Or.inr h⟩

/-- 有限图整元在交叠处无极点：清掉 Y 的幂，而 Y 在交叠处为单位。 -/
theorem infinityOrder_nonneg_on_overlap {x : K} (hx : x ≠ 0)
    (h0 : x ∈ twoChartB0 F K) (Q : InfinityPlace F K)
    (hQ : Q.asIdeal ∉ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    0 ≤ infinityOrder F K Q x := by
  obtain ⟨n, hn⟩ := exists_pow_functionFieldXInv_mul_mem_BInf_of_mem_B0 F K h0
  have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
  have hu : infinityOrder F K Q (functionFieldXInv F K) = 0 := by
    rw [← infinityCoord_eq]
    exact infinityOrder_infinityCoord_eq_zero_of_not_mem F K Q hQ
  obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff
    (A := InfinityIntegers F K) (R := infinityPolynomials F K) (B := K)).mp
      ((mem_twoChartBInf F K).mp hn)
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, map_zero] at hb
    exact mul_ne_zero (pow_ne_zero n hY) hx hb.symm
  have h : 0 ≤ infinityOrder F K Q (functionFieldXInv F K ^ n * x) := by
    rw [← hb, infinityOrder_algebraMap_eq_multiplicity F K Q hb0]
    exact Nat.cast_nonneg _
  rwa [infinityOrder_mul F K Q (pow_ne_zero n hY) hx, infinityOrder_pow F K Q hY,
    hu, mul_zero, zero_add] at h

/-- 主除子为零的非零函数属于两图的公共整元空间。 -/
theorem mem_twoChartH0_of_trueDivisor_eq_zero {x : K} (hx : x ≠ 0)
    (he : trueDivisorFinsupp F K x = 0) : x ∈ twoChartH0 F K := by
  have h0 : x ∈ twoChartB0 F K := by
    rw [mem_twoChartB0]
    apply isIntegral_of_forall_placeOrder_nonneg F K
    intro P
    rw [← principalDivisor_eq_placeOrder F K P hx, ← trueDivisorFinsupp_inl, he]
    exact le_rfl
  refine Submodule.mem_inf.mpr ⟨h0, ?_⟩
  change x ∈ twoChartBInf F K
  rw [mem_twoChartBInf]
  refine (IsIntegralClosure.isIntegral_iff (A := InfinityIntegers F K)
    (R := infinityPolynomials F K) (B := K)).mpr
    (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x ?_)
  intro Q
  apply (infinityOrder_nonneg_iff_valuation_le_one F K Q hx).mp
  by_cases hQ : Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
  · have h := DFunLike.congr_fun he (Sum.inr Q)
    rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, ite_eq_left hQ,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hx, Finsupp.zero_apply] at h
    exact le_of_eq h.symm
  · exact infinityOrder_nonneg_on_overlap F K hx h0 Q hQ

end FormalDerivative
