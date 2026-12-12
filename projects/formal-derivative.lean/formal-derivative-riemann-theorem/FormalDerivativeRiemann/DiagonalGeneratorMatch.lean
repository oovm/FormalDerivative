import FormalDerivativeRiemann.JetRationalMatch

/-!
# 对角线原始元的高阶局部同余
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

open Filter

variable (τ : K →+* PowerSeries K)
    (h0 : ∀ a : K, constantCoeff (τ a) = a)
    (hx : τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c)))

include h0 hx hc

/-- 可分性给出 g(α) ≠ 0。把 g(α) 的零极点与系数的极点一次性排除。 -/
theorem cofinite_eval_near_unit (g : K[X]) (a : K) (hga : g.eval a ≠ 0) :
    ∀ᶠ P : Place F K in cofinite, ∀ y : K, orderAtLeast F K P 1 (y-a) →
      JetIntegral P ((g.map τ).eval (C y)) ∧
      ¬ orderAtLeast F K P 1 (constantCoeff ((g.map τ).eval (C y))) := by
  have hi : ∀ᶠ P : Place F K in cofinite, ∀ i ∈ range (g.natDegree+1),
      JetIntegral P (τ (g.coeff i)) :=
    (eventually_all_finset _).mpr fun i _ =>
      (linearTaylorPoles_projection F τ h0 hx hc (g.coeff i)).cofinite_integral
  filter_upwards [hi, cofinite_integral F a, cofinite_integral F (g.eval a)⁻¹] with P ht ha hg
  intro y hy
  have hy0 := (hy.weaken (b := 0) (by decide)).add ha
  rw [sub_add_cancel] at hy0
  have hcoeff (i : ℕ) (hi : i ∈ range (g.natDegree+1)) :
      JetMatch P 0 1 (τ (g.coeff i)) ((RingHom.id K) (g.coeff i)) := by
    have h := ht i hi 0
    rw [coeff_zero_eq_constantCoeff, h0] at h
    exact ⟨ht i hi, h, Or.inl (by simp [jetValue, coeff_zero_eq_constantCoeff, h0])⟩
  have harg : JetMatch P 0 1 (C y) a := by
    refine ⟨(jetMatch_const hy0 0 (by decide : 0 < 1)).series, ha, ?_⟩
    simpa [jetValue, coeff_zero_eq_constantCoeff] using hy.neg
  have h := jetMatch_eval_map g τ (RingHom.id K) (by decide : 0 < 1)
    (show orderAtLeast F K P 1 0 from Or.inl rfl) hcoeff harg
  refine ⟨h.series, not_positive_of_near_unit hga hg ?_⟩
  simpa [jetValue, coeff_zero_eq_constantCoeff] using h.error

/-- 有理系数经展开后，在 α 的 Frobenius 像上仍给出模 m 阶的根。 -/
theorem cofinite_fiber_root (b : PowerBasis F⟮X⟯ K) :
    ∀ᶠ P : Place F K in cofinite, ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      orderAtLeast F K P m (jetValue ((functionFieldX F K)^(Fintype.card F ^ r) -
        functionFieldX F K) m (((fiberPolynomial b).map τ).eval (C (b.gen^(Fintype.card F ^ r))))) := by
  let f := minpoly F⟮X⟯ b.gen
  let j := algebraMap F⟮X⟯ K
  have hi : ∀ᶠ P : Place F K in cofinite, ∀ i ∈ range (f.natDegree+1), ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      JetMatch P ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) m
        (τ (j (f.coeff i))) ((j (f.coeff i))^(Fintype.card F ^ r)) :=
    (eventually_all_finset _).mpr fun i _ => cofinite_jetMatch_ratFunc τ h0 hx hc (f.coeff i)
  filter_upwards [hi, cofinite_integral F b.gen] with P ht ha
  intro r m hm hz
  let φ := (FiniteField.frobeniusAlgHom F K ^ r).toRingHom
  have hφ (a : K) : φ a = a^(Fintype.card F ^ r) := iterate_finiteFrobenius_apply F K r a
  have h := jetMatch_eval_map f (τ.comp j) (φ.comp j) (by omega : 0 < m) hz
    (fun i h => by rw [RingHom.comp_apply, RingHom.comp_apply, hφ]; exact ht i h r m hm hz)
    (jetMatch_const (ha.pow_integral (Fintype.card F ^ r)) _ (by omega : 0 < m))
  have he : (f.map (φ.comp j)).eval (b.gen^(Fintype.card F ^ r)) = 0 := by
    rw [← hφ, ← Polynomial.map_map, Polynomial.eval_map_apply, Polynomial.eval_map_algebraMap,
      minpoly.aeval, map_zero]
  have herr := h.error
  rw [he, zero_sub] at herr
  rw [fiberPolynomial, Polynomial.map_map]
  simpa only [neg_neg] using herr.neg

/-- 两个坐标的一阶同余结合可分性，强制原始元的任意阶同余。 -/
theorem cofinite_generator_match (b : PowerBasis F⟮X⟯ K) :
    ∀ᶠ P : Place F K in cofinite, ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen) →
      JetMatch P ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) m
        (τ b.gen) (b.gen^(Fintype.card F ^ r)) := by
  filter_upwards [cofinite_fiber_root τ h0 hx hc b,
    cofinite_eval_near_unit τ h0 hx hc (residualFactor b) b.gen (residualFactor_eval_ne_zero b),
    (linearTaylorPoles_projection F τ h0 hx hc b.gen).cofinite_integral,
    cofinite_integral F b.gen] with P hp hg ht ha
  intro r m hm hz hy
  obtain ⟨hv, hunit⟩ := hg _ hy
  have h := hp r m hm hz
  rw [← fiber_factorization, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at h
  have haQ := ha.pow_integral (Fintype.card F ^ r)
  have hu : JetIntegral P (C (b.gen^(Fintype.card F ^ r)) - τ b.gen) := by
    intro n
    rw [map_sub]
    exact ((jetMatch_const haQ 0 (by decide : 0 < 1)).series n).sub (ht n)
  refine ⟨ht, haQ, ?_⟩
  have ho := jetValue_cancel_right hu hv hz (by omega : 0 < m) h hunit
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [jetValue_eq_eval, map_sub, trunc_C, Polynomial.eval_sub, Polynomial.eval_C,
    ← jetValue_eq_eval] at ho
  exact ho

end FormalDerivativeRiemann.GeneralFunctionField
