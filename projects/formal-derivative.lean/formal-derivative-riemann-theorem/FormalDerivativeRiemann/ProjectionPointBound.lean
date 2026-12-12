import FormalDerivativeRiemann.ResidualExceptionBudget

/-!
# 一般可分函数域的双侧平方根点数估计
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

variable (F)

/-- 同一投影的剩余计数上界。常数和阈值不依赖扩域层。 -/
theorem exists_residual_count_upper (hfull : FullConstantField F K) :
    ∃ C M : ℕ, ∀ m r : ℕ, ∀ hr : 0 < r, M ≤ m → Fintype.card F ^ r = m^2 →
      residualPlaceCount F K hr ≤ (Module.finrank F⟮X⟯ K - 1) * m^2 + C*m := by
  let b := Field.powerBasisOfFiniteOfSeparable F⟮X⟯ K
  obtain ⟨σ, sv, sx, sc, c, M, h⟩ := exists_residual_projection_witness F hfull b
  obtain ⟨D, hD, hgood⟩ := residual_exception_budget b (cofinite_residual_graph_order b σ sv sx sc)
  refine ⟨c + (trueDegreeOf F K D).toNat + 1, max 2 M, ?_⟩
  intro m r hr hm hq
  obtain ⟨N, A, B, a, _, hB, _, _, ha, _, hv, hf, hmem, hdeg⟩ := h m r (by omega) hq
  have ht : trueDegreeOf F K (residualPlaceDivisor F K hr) = (residualPlaceCount F K hr : ℤ) :=
    (Int.toNat_of_nonneg (trueDegreeOf_nonneg F K (residualPlaceDivisor_effective F K hr).1)).symm
  apply count_le_of_exceptional_orders F K ht (by omega : 0 < m) hf hB hD hmem hdeg
  intro P
  rcases hgood r hr P with hd | ⟨ht, hg, hz, hy⟩
  · exact Or.inl hd
  refine Or.inr ⟨ht, ?_⟩
  have hlocal := hg r m (by omega) hz hy N A a ha hv
  rwa [hq] at hlocal

/-- 两个独立上界与精确总数给出双侧估计，无需预设任何点数或谱条件。 -/
theorem exists_square_point_error (hfull : FullConstantField F K) :
    ∃ C M : ℕ, ∀ m r : ℕ, 0 < r → M ≤ m → Fintype.card F ^ r = m^2 →
      |((∑ d ∈ r.divisors, d * placeCount F K d : ℕ) : ℝ) - ((m : ℝ)^2 + 1)| ≤
        (C : ℝ) * m := by
  obtain ⟨c, M, hu⟩ := exists_fixed_count_upper F hfull
  obtain ⟨d, N, hl⟩ := exists_residual_count_upper F hfull
  refine ⟨max c d, max M N, ?_⟩
  intro m r hr hm hq
  have ht := fixed_add_residual_degree F K hr
  rw [hq] at ht
  apply point_error_of_residual_intersection (R := residualPlaceCount F K hr)
    (e := Module.finrank F⟮X⟯ K - 1)
  · rwa [Nat.sub_add_cancel (show 1 ≤ Module.finrank F⟮X⟯ K from Module.finrank_pos)]
  · exact (hu m r hr (by omega) hq).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right m (le_max_left c d)) _)
  · exact (hl m r hr (by omega) hq).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right m (le_max_right c d)) _)

end FormalDerivativeRiemann.GeneralFunctionField
