import FormalDerivativeRiemann.EulerRational

/-!
# 实际位置 ζ 的有限谱和逐个逆根的无条件上界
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

open PowerSeries

theorem numerator_eq_reverse_roots {P : ℂ[X]} (h : P.coeff 0 = 1) :
    P = eulerNumeratorPoly P.reverse.roots ∧ ∀ c ∈ P.reverse.roots, c ≠ 0 := by
  have hn : P ≠ 0 := by intro he; simp [he] at h
  have hdeg : P.reverse.natDegree = P.natDegree := by
    refine le_antisymm (Polynomial.reverse_natDegree_le P) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, h]
    exact one_ne_zero
  have hm : P.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_reverse,
      Polynomial.revAt_le le_rfl, Nat.sub_self, h]
  have hr : P.reverse.reverse = P := by
    rw [Polynomial.reverse, hdeg, Polynomial.reverse, Polynomial.reflect_reflect]
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _))
  constructor
  · rw [eulerNumeratorPoly, ← reverse_prod_X_sub_C, hp, hr]
  · rintro c hc rfl
    have hzero := (Polynomial.mem_roots hm.ne_zero).mp hc
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_reverse] at hzero
    exact (Polynomial.leadingCoeff_ne_zero.mpr hn) hzero

theorem placeZeta_has_spectrum (hfull : FullConstantField F K) :
    ∃ s : Multiset ℂ, (∀ c ∈ s, c ≠ 0) ∧ placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ) := by
  obtain ⟨P, h0, hp⟩ := placeZeta_rational F K hfull
  obtain ⟨he, hn⟩ := numerator_eq_reverse_roots h0
  refine ⟨P.reverse.roots, hn, ?_⟩
  have h1 : geomOne * (1-X : PowerSeries ℂ) = 1 := by
    have hg : (geomOne : PowerSeries ℂ) = geomGeom 1 := by
      ext n
      rw [coeff_geomOne, coeff_geomGeom, one_pow]
    rw [hg]
    simpa only [map_one, one_mul] using geomGeom_mul_one_sub (1 : ℂ)
  rw [← coe_eulerNumeratorPoly, ← he, ← hp]
  calc
    _ = placeZetaSer F K * (geomOne * (1-X)) *
        (geomGeom (Fintype.card F : ℂ) * (1-C (Fintype.card F : ℂ)*X)) := by
          rw [h1, geomGeom_mul_one_sub, mul_one, mul_one]
    _ = _ := by ring

/-- 逐个逆根的上界不要求分子的次数、最高系数或函数方程。 -/
theorem spectrum_norm_le (hfull : FullConstantField F K) {s : Multiset ℂ}
    (hz : placeZetaSer F K = eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ)) :
    ∀ c ∈ s, ‖c‖ ≤ Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨C, M, h⟩ := exists_eulerB_even_error F hfull
  intro c hc
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (by rwa [Multiset.mem_toList] : c ∈ s.toList)
  let _ : Nonempty (Fin s.toList.length) := ⟨i⟩
  rw [← hi]
  apply norm_le_sqrt_of_eventual_even_powerSum_bound (α := multisetSpectrumFun s)
    (S := M+1) (C := (C : ℝ)) (by omega) (by positivity) (by positivity) _ i
  intro n hn
  have ht := h n (by omega) (by omega)
  rw [eulerB_eq_eigen_of_placeZetaSer_eq_closedForm F K hz (2*n) (by omega),
    sub_right_comm, sub_self, zero_sub, norm_neg, pow_mul, Real.sq_sqrt (by positivity)] at ht
  simp_rw [← pow_mul]
  rw [sum_pow_multisetSpectrumFun]
  exact ht

theorem exists_bounded_euler_spectrum (hfull : FullConstantField F K) :
    ∃ s : Multiset ℂ, (∀ c ∈ s, c ≠ 0 ∧ ‖c‖ ≤ Real.sqrt (Fintype.card F : ℝ)) ∧
      placeZetaSer F K = eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ) := by
  obtain ⟨s, hn, hz⟩ := placeZeta_has_spectrum F K hfull
  exact ⟨s, fun c hc => ⟨hn c hc, spectrum_norm_le F K hfull hz c hc⟩, hz⟩

end FormalDerivativeRiemann.GeneralFunctionField
