import FormalDerivativeRiemann.CoordinateMotion

/-!
# 从有限组坐标的同余推出整环上的同余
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

variable {n : ℕ} {φ : K →ₐ[F] K}

private theorem motion_mul
    (hx : orderAtLeast F K P 0 (φ x)) (hy : orderAtLeast F K P 0 y)
    (h : orderAtLeast F K P n (φ x - x)) (h' : orderAtLeast F K P n (φ y - y)) :
    orderAtLeast F K P n (φ (x*y) - x*y) := by
  rw [map_mul]
  have hu := (hx.mul h').weaken (b := (n : ℤ)) (by simp)
  have hv := (h.mul hy).weaken (b := (n : ℤ)) (by simp)
  convert hu.add hv using 1
  ring

private theorem motion_poly (p : FinitePlace F K) (f : F[X]) (r n : ℕ)
    (hz : orderAtLeast F K (.inl p) n ((functionFieldX F K)^(Fintype.card F ^ r) -
      functionFieldX F K)) :
    orderAtLeast F K (.inl p) n ((algebraMap F[X] K f)^(Fintype.card F ^ r) -
      algebraMap F[X] K f) := by
  let φ := FiniteField.frobeniusAlgHom F K ^ r
  have hφ (a : K) : φ a = a^(Fintype.card F ^ r) := iterate_finiteFrobenius_apply F K r a
  have hi (g : F[X]) : orderAtLeast F K (.inl p) 0 (algebraMap F[X] K g) := by
    rw [IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    exact finite_integral_order p _
  rw [← hφ]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | monomial k c =>
    induction k with
    | zero =>
      have hc : algebraMap F[X] K (Polynomial.C c) = algebraMap F K c := by
        rw [IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K, RatFunc.algebraMap_C,
          IsScalarTower.algebraMap_apply F F⟮X⟯ K]
        rfl
      exact Or.inl (by rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, hc, φ.commutes, sub_self])
    | succ k ih =>
      rw [← Polynomial.monomial_mul_X, map_mul]
      apply motion_mul (by rw [hφ]; exact (hi _).pow_integral _) (hi _) ih
      rw [hφ]
      rw [IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K, RatFunc.algebraMap_X]
      exact hz

/-- 整数环在多项式环上有限，所以只需一次固定的有限组函数位移估计。 -/
theorem cofinite_all_integral_motion (b : PowerBasis F⟮X⟯ K) :
    ∀ᶠ P : Place F K in cofinite, ∀ p : FinitePlace F K, P = .inl p →
      ∀ r n : ℕ, 1 ≤ n → n ≤ 2 →
      orderAtLeast F K P n ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen) →
      ∀ a : ringOfIntegers F K, a^(Fintype.card F ^ r) - a ∈ p.asIdeal ^ n := by
  have _ : Module.IsTorsionFree F[X] (ringOfIntegers F K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (ringOfIntegers.algebraMap_injective F K)
  have _ : Module.IsTorsionFree F[X] K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FunctionField.algebraMap_injective F K)
  have _ : Module.Finite F[X] (ringOfIntegers F K) :=
    IsIntegralClosure.finite F[X] F⟮X⟯ K (ringOfIntegers F K)
  have _ : Module.Free F[X] (ringOfIntegers F K) :=
    IsIntegralClosure.module_free F[X] F⟮X⟯ K (ringOfIntegers F K)
  let ι := Module.Free.ChooseBasisIndex F[X] (ringOfIntegers F K)
  let _ : Fintype ι := Fintype.ofFinite _
  let U := Module.Free.chooseBasis F[X] (ringOfIntegers F K)
  let j := algebraMap (ringOfIntegers F K) K
  have hall := Filter.eventually_all.mpr (fun i : ι => cofinite_coordinate_motion b (j (U i)))
  filter_upwards [hall] with P h
  rintro p rfl r n hn hn' hz hy a
  rw [← integral_order_iff_mem_pow, map_sub, map_pow]
  let φ := FiniteField.frobeniusAlgHom F K ^ r
  have hφ (a : K) : φ a = a^(Fintype.card F ^ r) := iterate_finiteFrobenius_apply F K r a
  rw [← hφ, ← U.sum_repr a, map_sum, map_sum, ← sum_sub_distrib]
  apply orderAtLeast.sum
  intro i _
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
  apply motion_mul _ (finite_integral_order p _)
  · rw [hφ]
    exact motion_poly p _ r n hz
  · rw [hφ]
    exact h i r n hn hn' hz hy
  · rw [hφ, IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    exact (finite_integral_order p _).pow_integral _

end FormalDerivativeRiemann.GeneralFunctionField
