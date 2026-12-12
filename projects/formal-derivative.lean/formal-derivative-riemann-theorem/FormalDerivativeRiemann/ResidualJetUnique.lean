import FormalDerivativeRiemann.DiagonalPointBound

/-!
# 剩余分支上低次多项式的逐阶唯一性
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open Polynomial

variable (b : PowerBasis k K)

/-- 去掉最高幂后，剩余分支已足以检测其余系数。包括 dim = 1 的情形。 -/
theorem residual_low_coeff_zero (u : Fin b.dim → K)
    (htop : ∀ i : Fin b.dim, i.val = b.dim - 1 → u i = 0)
    (he : ∑ i : Fin b.dim, algebraMap K (ResidualFiber b) (u i) *
        (AdjoinRoot.root (residualFactor b))^i.val = 0) :
    ∀ i, u i = 0 := by
  let p := ∑ i : Fin b.dim, Polynomial.C (u i) * Polynomial.X^i.val
  have hd : residualFactor b ∣ p := by
    apply AdjoinRoot.mk_eq_zero.mp
    unfold p
    rw [map_sum]
    simp only [map_mul, map_pow]
    exact he
  have hp : p = 0 := by
    by_cases h : b.dim ≤ 1
    · apply sum_eq_zero
      intro i _
      rw [htop i (by omega), map_zero, zero_mul]
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hd
    rw [residualFactor_natDegree, b.finrank]
    apply lt_of_le_of_lt (b := b.dim - 2) _ (by omega)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    by_cases hi : i.val = b.dim - 1
    · simp [htop i hi]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  intro i
  have h := congrArg (fun q : K[X] => q.coeff i.val) hp
  simpa [p, Polynomial.coeff_C_mul_X_pow, Fin.ext_iff.symm] using h

variable {R : Type*} [CommRing R] [Algebra K R]

/-- 读出次数 j 的乘积；若左因子低阶读数均为零，只有当前阶和右侧常数项参与。 -/
theorem coeff_map_mul_first (u : PowerSeries K) (v : PowerSeries R) (j : ℕ)
    (hu : ∀ i < j, PowerSeries.coeff i u = 0) :
    PowerSeries.coeff j (PowerSeries.map (algebraMap K R) u * v) =
      algebraMap K R (PowerSeries.coeff j u) * constantCoeff v := by
  rw [PowerSeries.coeff_mul, sum_eq_single (j,0)]
  · rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff]
  · rintro ⟨i,l⟩ h hl
    have hij : i+l = j := mem_antidiagonal.mp h
    have hlt : i < j := by
      by_contra! hh
      exact hl (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp only [PowerSeries.coeff_map, hu i hlt, map_zero, zero_mul]
  · simp

noncomputable def branchEval {d : ℕ} (u : Fin d → PowerSeries K) (v : PowerSeries R) :
    PowerSeries R := ∑ i, PowerSeries.map (algebraMap K R) (u i) * v^i.val

/-- 每阶只使用一次剩余代数的幂基独立性，无需分裂或枚举剩余根。 -/
theorem residual_jet_unique (u : Fin b.dim → PowerSeries K) (v : PowerSeries (ResidualFiber b))
    (hv : constantCoeff v = AdjoinRoot.root (residualFactor b))
    (htop : ∀ i : Fin b.dim, i.val = b.dim - 1 → u i = 0) {m : ℕ}
    (he : ∀ j < m, PowerSeries.coeff j (branchEval u v) = 0) :
    ∀ j < m, ∀ i, PowerSeries.coeff j (u i) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    apply residual_low_coeff_zero b
    · intro i hi
      rw [htop i hi, map_zero]
    have h := he j hj
    rw [branchEval, map_sum] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    rw [coeff_map_mul_first (u i) (v^i.val) j (fun l hl => ih l hl (hl.trans hj) i),
      map_pow, hv]

end FormalDerivativeRiemann.GeneralFunctionField
