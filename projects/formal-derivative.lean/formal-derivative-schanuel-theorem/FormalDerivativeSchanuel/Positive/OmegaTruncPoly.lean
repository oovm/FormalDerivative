import FormalDerivativeSchanuel.Positive.OmegaPolyBound

/-!
# 截断多项式与求值（25 号 · 第 2 步·求值层，q = 2）

把幂级数层的截断 `omegaTrunc` 实现为多项式 `omegaTruncPoly`，并给出：

* `omegaTrunc N = ↑(omegaTruncPoly N)`；
* **截断一致性**：`a ≤ N` 时 `coeff_a (S_N^k) = coeff_a (Ω^k)`（`k` 重卷积只用 ≤ a 的下标）；
* `polySubst P ↑q = ↑(P.eval q)`（求值与系数嵌入交换）；
* 多项式幂级数在 `c` 处的 `tsum` 等于多项式求值：`Σ_j coeff_j(↑q)·c^j = q.eval c`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- 截断的多项式版本 `S_N = Σ_{j≤N} a_j t^j ∈ k∞[t]`。 -/
noncomputable def omegaTruncPoly (N : ℕ) : Polynomial KInf :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C (omegaCoeff j) * Polynomial.X ^ j

/-- 截断的两种形式一致。 -/
theorem omegaTrunc_eq_coe (N : ℕ) :
    omegaTrunc N = (omegaTruncPoly N : PowerSeries KInf) := by
  simp only [omegaTrunc, omegaTruncPoly]
  rw [show ((∑ j ∈ Finset.range (N + 1), Polynomial.C (omegaCoeff j) * Polynomial.X ^ j :
      Polynomial KInf) : PowerSeries KInf)
      = Polynomial.coeToPowerSeries.ringHom
          (∑ j ∈ Finset.range (N + 1), Polynomial.C (omegaCoeff j) * Polynomial.X ^ j) from
    Polynomial.coeToPowerSeries.ringHom_apply.symm]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- **截断一致性**：`a ≤ N` 时 `coeff_a (S_N^k) = coeff_a (Ω^k)`。 -/
theorem coeff_omegaTrunc_pow_eq {N k a : ℕ} (ha : a ≤ N) :
    PowerSeries.coeff a (omegaTrunc N ^ k) = PowerSeries.coeff a (omegaSeries ^ k) := by
  induction k generalizing a with
  | zero =>
      rw [pow_zero, pow_zero]
  | succ k ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hxsum : x.1 + x.2 = a := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
      have hx1 : x.1 ≤ N := by omega
      have hx2 : x.2 ≤ N := by omega
      rw [ih hx1, coeff_omegaTrunc hx2, coeff_omegaSeries]

/-- **替换与系数嵌入交换**：`P(t, ↑q) = ↑(P.eval q)`。 -/
theorem polySubst_eq_coe (P : Polynomial (Polynomial KInf)) (q : Polynomial KInf) :
    polySubst P (q : PowerSeries KInf)
      = ((Polynomial.eval q P : Polynomial KInf) : PowerSeries KInf) := by
  rw [polySubst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [show ((Polynomial.eval q P : Polynomial KInf) : PowerSeries KInf)
      = Polynomial.coeToPowerSeries.ringHom (Polynomial.eval q P) from
    Polynomial.coeToPowerSeries.ringHom_apply.symm]
  have heval : Polynomial.eval q P = ∑ n ∈ P.support, P.coeff n * q ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heval, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, map_pow]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]

/-- **多项式幂级数在 `c` 处的 `tsum` 等于多项式求值**。 -/
theorem tsum_coeff_coe_eq_eval (q : Polynomial KInf) (c : KInf) :
    (∑' j, PowerSeries.coeff j (q : PowerSeries KInf) * c ^ j) = q.eval c := by
  rw [tsum_eq_sum (s := Finset.range (q.natDegree + 1)) ?_]
  · rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_coe]
  · intro j hj
    rw [Finset.mem_range] at hj
    have hcoeff : PowerSeries.coeff j (q : PowerSeries KInf) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff, zero_mul]

end Omega
end Positive
end FormalDerivativeSchanuel
