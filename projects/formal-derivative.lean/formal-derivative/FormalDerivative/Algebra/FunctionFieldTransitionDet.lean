import FormalDerivative.Algebra.FunctionFieldTransitionReverse

/-!
# 两图过渡矩阵的行列式

使用反向整坐标矩阵 `Q`，证明 `Q * P = Y^(N+L) • 1`，因此
`det P * det Q = Y^(r*(N+L))` 且 `det P ≠ 0`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField Module Matrix

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
  (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

abbrev TransitionY : ↥(infinityPolynomials F K) := infinityChartX F K

theorem transitionY_val :
    algebraMap ↥(infinityPolynomials F K) K (TransitionY F K) =
      functionFieldXInv F K := by
  change (infinityPolynomialsAlgEquiv F K Polynomial.X : K) = _
  rw [twoChart_infinityPolynomialsAlgEquiv_apply_coe, Polynomial.aeval_X]

theorem transitionY_ne_zero : TransitionY F K ≠ 0 := by
  intro h
  have hv := transitionY_val F K
  rw [h, map_zero] at hv
  exact functionFieldX_ne_zero F K (inv_eq_zero.mp hv.symm)

theorem transitionY_pow_val (n : ℕ) :
    algebraMap ↥(infinityPolynomials F K) K (TransitionY F K ^ n) =
      functionFieldXInv F K ^ n := by
  rw [map_pow, transitionY_val]

/-! ## `Q * P` 的坐标比较 -/

/-- `bInf` 的 `A∞`-线性无关性经 `B∞ → K` 后仍成立。 -/
theorem twoChart_bInf_linearIndependent_K :
    LinearIndependent ↥(infinityPolynomials F K) (fun i => (bInf i : K)) := by
  exact bInf.linearIndependent.map'
    (IsScalarTower.toAlgHom ↥(infinityPolynomials F K) (InfinityIntegers F K) K).toLinearMap
    (by
      rw [LinearMap.ker_eq_bot]
      exact IsFractionRing.injective (InfinityIntegers F K) K)

/-- 同一 `K` 中向量和相等，则它们的 `bInf` 整坐标相同。 -/
theorem twoChart_bInf_coordinates_eq_of_sum_K {c d : ι → ↥(infinityPolynomials F K)}
    (h : ∑ i, algebraMap ↥(infinityPolynomials F K) K (c i) * (bInf i : K) =
      ∑ i, algebraMap ↥(infinityPolynomials F K) K (d i) * (bInf i : K)) :
    c = d := by
  have hli := twoChart_bInf_linearIndependent_K F K bInf
  rw [linearIndependent_iff'] at hli
  have hsum : ∑ i, (c i - d i) • (bInf i : K) = 0 := by
    calc
      ∑ i, (c i - d i) • (bInf i : K) =
          ∑ i, algebraMap ↥(infinityPolynomials F K) K (c i - d i) * (bInf i : K) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def]
      _ = ∑ i, algebraMap ↥(infinityPolynomials F K) K (c i) * (bInf i : K) -
          ∑ i, algebraMap ↥(infinityPolynomials F K) K (d i) * (bInf i : K) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_sub, sub_mul]
      _ = 0 := by rw [h, sub_self]
  have hzero := hli Finset.univ (fun i => c i - d i) hsum
  funext i
  exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))

/-- 核心矩阵恒等式：`Q * P = Y^(N+L) • 1`。 -/
theorem twoChartTransitionQ_mul_P :
    twoChartTransitionQ F K b0 bInf * twoChartTransitionP F K ι b0 bInf =
      TransitionY F K ^ (twoChartTransitionN F K ι b0 bInf +
        twoChartReverseL F K b0) • (1 : Matrix ι ι ↥(infinityPolynomials F K)) := by
  classical
  apply Matrix.ext
  intro i j
  have hsum :
      ∑ m, algebraMap ↥(infinityPolynomials F K) K
          ((twoChartTransitionQ F K b0 bInf *
            twoChartTransitionP F K ι b0 bInf) m j) * (bInf m : K) =
        ∑ m, algebraMap ↥(infinityPolynomials F K) K
          ((TransitionY F K ^ (twoChartTransitionN F K ι b0 bInf +
            twoChartReverseL F K b0) •
            (1 : Matrix ι ι ↥(infinityPolynomials F K))) m j) * (bInf m : K) :=
    calc
    ∑ m, algebraMap ↥(infinityPolynomials F K) K
          ((twoChartTransitionQ F K b0 bInf *
            twoChartTransitionP F K ι b0 bInf) m j) * (bInf m : K) =
        ∑ m, ∑ k, algebraMap ↥(infinityPolynomials F K) K
            (twoChartTransitionQ F K b0 bInf m k) *
          algebraMap ↥(infinityPolynomials F K) K
            (twoChartTransitionP F K ι b0 bInf k j) * (bInf m : K) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul]
      rw [Finset.sum_mul]
    _ = ∑ k, algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionP F K ι b0 bInf k j) *
        (∑ m, algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionQ F K b0 bInf m k) * (bInf m : K)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = ∑ k, algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionP F K ι b0 bInf k j) *
        (functionFieldXInv F K ^ twoChartReverseL F K b0 * (b0 k : K)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [twoChartTransitionQ_column_K F K b0 bInf k]
    _ = functionFieldXInv F K ^ twoChartReverseL F K b0 *
        (∑ k, algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionP F K ι b0 bInf k j) * (b0 k : K)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = functionFieldXInv F K ^ twoChartReverseL F K b0 *
        (functionFieldXInv F K ^ twoChartTransitionN F K ι b0 bInf * (bInf j : K)) := by
      rw [twoChartTransitionP_column_K F K ι b0 bInf j]
    _ = functionFieldXInv F K ^ (twoChartTransitionN F K ι b0 bInf +
          twoChartReverseL F K b0) * (bInf j : K) := by
      rw [pow_add]
      ring
    _ = ∑ m, algebraMap ↥(infinityPolynomials F K) K
          ((TransitionY F K ^ (twoChartTransitionN F K ι b0 bInf +
            twoChartReverseL F K b0) •
            (1 : Matrix ι ι ↥(infinityPolynomials F K))) m j) * (bInf m : K) := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · have hjj : j = j := rfl
        rw [if_pos hjj, mul_one, transitionY_pow_val]
      · intro m hm hmj
        simp only [if_neg hmj, mul_zero, map_zero, zero_mul]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
  exact congrFun (twoChart_bInf_coordinates_eq_of_sum_K F K bInf hsum) i

/-- 行列式乘积恒等式。 -/
theorem twoChartTransition_detP_mul_detQ :
    (twoChartTransitionP F K ι b0 bInf).det *
        (twoChartTransitionQ F K b0 bInf).det =
      TransitionY F K ^ (Fintype.card ι *
        (twoChartTransitionN F K ι b0 bInf + twoChartReverseL F K b0)) := by
  have h := congrArg Matrix.det (twoChartTransitionQ_mul_P F K b0 bInf)
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
  rw [mul_comm (twoChartTransitionP F K ι b0 bInf).det
    (twoChartTransitionQ F K b0 bInf).det, h, ← pow_mul, Nat.mul_comm]

theorem twoChartTransition_detP_ne_zero :
    (twoChartTransitionP F K ι b0 bInf).det ≠ 0 := by
  have hY : TransitionY F K ^ (Fintype.card ι *
      (twoChartTransitionN F K ι b0 bInf + twoChartReverseL F K b0)) ≠ 0 :=
    pow_ne_zero _ (transitionY_ne_zero F K)
  rw [← twoChartTransition_detP_mul_detQ F K b0 bInf] at hY
  exact (mul_ne_zero_iff.mp hY).1

#print axioms twoChartTransitionQ_mul_P
#print axioms twoChartTransition_detP_mul_detQ
#print axioms twoChartTransition_detP_ne_zero

end

end FormalDerivative
