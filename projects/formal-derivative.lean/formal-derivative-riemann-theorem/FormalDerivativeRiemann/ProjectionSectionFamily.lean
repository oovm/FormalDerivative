import FormalDerivativeRiemann.TrueSectionDimension

/-!
# 投影极点与幂基矩形族的维数下界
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

/-- x 的极点恰由无穷远纤维支付，次数为扩张次数。 -/
theorem exists_projection_pole :
    ∃ E : Place F K →₀ ℤ, 0 ≤ E ∧
      trueDegreeOf F K E = (Module.finrank F⟮X⟯ K : ℤ) ∧
      algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E := by
  let E : Place F K →₀ ℤ := (infinityPartFinsupp F K (functionFieldXInv F K)).embDomain Function.Embedding.inr
  have hinl (P : FinitePlace F K) : E (.inl P) = 0 :=
    Finsupp.embDomain_of_notMem_range Function.Embedding.inr _ _ (by simp)
  have hinr (P : InfinityPlace F K) :
      E (.inr P) = trueDivisorFinsupp F K (functionFieldXInv F K) (.inr P) := by
    rw [trueDivisorFinsupp_inr]
    exact Finsupp.embDomain_apply_self Function.Embedding.inr _ P
  have hx := functionFieldX_ne_zero F K
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro (P|P)
    · exact le_of_eq (hinl P).symm
    · have h := (projectionPullback_effective F K (r := 1) Nat.zero_lt_one).1 (.inr P)
      rw [projectionPullback, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range
        Function.Embedding.inl _ _ (by simp), zero_add] at h
      exact h
  · unfold E
    rw [trueDegreeOf_embDomain_inr F K _ (fun _ h => infinityPartFinsupp_mem_primesOver F K h)]
    change infinityPartDegree F K (functionFieldXInv F K) = _
    have h := productFormula F K (inv_ne_zero hx)
    rw [principalDivisorDegree_inv, principalDivisorDegree_functionFieldX] at h
    unfold functionFieldXInv
    linarith
  · apply (mem_trueRiemannRochSpace_iff F K hx).mpr
    rintro (P|P)
    · rw [hinl, zero_add, trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P hx]
      by_cases hp : P.asIdeal ∈ (Ideal.span {(Polynomial.X : Polynomial F)}).primesOver
          (ringOfIntegers F K)
      · rw [placeOrder_functionFieldX_eq_ramificationIdx F K P hp]; positivity
      · rw [placeOrder_functionFieldX_eq_zero_of_not_mem F K P hp]
    · have h := trueDivisorFinsupp_mul F K (inv_ne_zero hx) hx
      have h1 := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
      rw [map_one] at h1
      rw [inv_mul_cancel₀ hx, h1] at h
      rw [hinr, functionFieldXInv, ← Finsupp.add_apply, ← h, Finsupp.zero_apply]

private theorem independent_projection_powers (n : ℕ) :
    LinearIndependent F (fun j : Fin n => (RatFunc.X : F⟮X⟯)^j.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h j
  let p := ∑ k : Fin n, Polynomial.C (a k) * Polynomial.X ^ k.val
  have hp : p = 0 := by
    apply RatFunc.algebraMap_injective F
    unfold p
    have hc (c : F) : RatFunc.C c = algebraMap F F⟮X⟯ c := by
      rw [← RatFunc.algebraMap_C, IsScalarTower.algebraMap_apply F F[X] F⟮X⟯]
      rfl
    simpa only [map_zero, map_sum, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, hc, Algebra.smul_def] using h
  have he := congrArg (fun q : F[X] => q.coeff j.val) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Fin.val_inj] using he

variable {K}

noncomputable def projectionFamily (b : PowerBasis F⟮X⟯ K) (N : ℕ)
    (i : Fin b.dim × Fin (N+1)) : K :=
  (algebraMap F⟮X⟯ K RatFunc.X)^i.2.val * b.basis i.1

/-- 按幂基收集系数，再在有理函数域逐次读回底域系数。 -/
theorem independent_projectionFamily (b : PowerBasis F⟮X⟯ K) (N : ℕ) :
    LinearIndependent F (projectionFamily F b N) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h
  let c (i : Fin b.dim) := ∑ j : Fin (N+1), a (i,j) • (RatFunc.X : F⟮X⟯)^j.val
  have hc : ∑ i, c i • b.basis i = 0 := by
    rw [← h, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [Finset.sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_assoc, Algebra.smul_def (RatFunc.X ^ j.val : F⟮X⟯), map_pow]
    rfl
  rintro ⟨i,j⟩
  exact Fintype.linearIndependent_iff.mp (independent_projection_powers F (N+1))
    (fun k => a (i,k)) (Fintype.linearIndependent_iff.mp b.basis.linearIndependent c hc i) j

/-- 基向量的固定极点只支付一次，截断次数增加时每一层恰好新增 d 个向量。 -/
theorem projection_family_sections (b : PowerBasis F⟮X⟯ K)
    {E : Place F K →₀ ℤ} (he : 0 ≤ E)
    (hx : algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E) :
    ∃ C : Place F K →₀ ℤ, 0 ≤ C ∧ ∀ N i,
      projectionFamily F b N i ∈ trueRiemannRochSpace F K (C + N • E) := by
  obtain ⟨C, hC, hb⟩ := finite_section_budget F b.basis
  refine ⟨C, hC, fun N i => ?_⟩
  unfold projectionFamily
  rw [mul_comm]
  have hle : C + i.2.val • E ≤ C + N • E :=
    add_le_add_right (nsmul_le_nsmul_left he (Nat.le_of_lt_succ i.2.isLt)) _
  apply trueSection_mono F hle
  by_cases hz : i.2.val = 0
  · simpa [hz] using hb i.1
  exact graphTerm_mem F K (hb i.1) hx (Nat.pos_of_ne_zero hz)

theorem projection_family_dim (hfull : FullConstantField F K)
    (b : PowerBasis F⟮X⟯ K) (N : ℕ) {A : Place F K →₀ ℤ} (ha : 0 ≤ A)
    (hm : ∀ i, projectionFamily F b N i ∈ trueRiemannRochSpace F K A) :
    Module.finrank F⟮X⟯ K * (N+1) ≤ Module.finrank F (trueRiemannRochSpace F K A) := by
  let _ := finite_effective_sections F hfull ha
  let v := fun i => (⟨projectionFamily F b N i, hm i⟩ : trueRiemannRochSpace F K A)
  have hi : LinearIndependent F v := LinearIndependent.of_comp
    (trueRiemannRochSpace F K A).subtype (independent_projectionFamily F b N)
  simpa only [Fintype.card_prod, Fintype.card_fin, b.finrank] using hi.fintype_card_le_finrank

end FormalDerivativeRiemann.GeneralFunctionField
