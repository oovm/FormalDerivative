import FormalDerivativeSchanuel.Positive.OmegaPolyEval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# `Ω(t)` 的超越性（25 号 · 第 2 步·超越层，q = 2）

把前两块拼起来，完成蓝图第 2 步的**无穷零点论证**：

1. 设 `P ∈ k∞[t][Y]` 非零且 `P(t,Ω(t)) = 0`。
2. 截断 `S_N = Σ_{j≤N} a_j t^j`，则 `coeff_j P(t,S_N)` 对固定 `j` 最终等于
   `coeff_j P(t,Ω) = 0`；配合一致系数界，`(P(t,S_N))(c) → 0`（`c = θ^{2^i}`，`i ≥ 1`）。
3. 另一方面 `S_N(c) → 0`，故 `(P(t,S_N))(c) → (P(t,0))(c) = (P.coeff 0)(c)`。
   于是 `(P.coeff 0)(θ^{2^i}) = 0` 对一切 `i ≥ 1` 成立。
4. `θ^{2^i}`（`i ≥ 0`）两两不同，故 `P.coeff 0` 有无穷多个零点，从而 `P.coeff 0 = 0`。
5. 于是 `X ∣ P`，写 `P = X·Q`；`polySubst` 是环同态且 `polySubst X Ω = Ω`，
   而 `Ω` 的常数项为 `1`，是幂级数环的单位，故 `polySubst Q Ω = 0`。
   对 `Q.natDegree < P.natDegree` 作强归纳得 `Q = 0`，与 `P ≠ 0` 矛盾。

结论：`polySubst P Ω = 0 ↔ P = 0`，即 **`Ω(t)` 在 `k∞[t]` 上超越**。
（`k̄`/`C∞` 的目标域提升仍需另行形式化，见研究进展文档。）
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-! ## 截断求值的极限 -/

/-- **截断求值趋于零**：`P(t,Ω)=0` 时 `(P(t,S_N))(c) → 0`（`c = θ^{2^i}`，`i ≥ 1`）。 -/
theorem tendsto_eval_polySubst_trunc_zero (P : Polynomial (Polynomial KInf))
    (hP : polySubst P omegaSeries = 0) {i : ℕ} (_hi1 : 1 ≤ i) :
    Tendsto (fun N => (Polynomial.eval (omegaTruncPoly N) P).eval (thetaInf ^ (2 ^ i)))
      atTop (𝓝 0) := by
  have hlim := tendsto_eval_zero_of_coeff_bound
    (f := fun N => polySubst P (omegaTrunc N))
    (C := WithZero.log (polyCoeffValSup P) + (2 * P.natDegree : ℤ) + (2 : ℤ) ^ (polyDegSup P))
    (d := P.natDegree + 1) (i := i) (by omega)
    (fun N j => v_coeff_polySubst_le P N j)
    (fun j => tendsto_coeff_polySubst_trunc P hP j)
  refine hlim.congr fun N => ?_
  rw [omegaTrunc_eq_coe, polySubst_eq_coe, tsum_coeff_coe_eq_eval]

/-- **常数项在每个零点处取零**：`P(t,Ω)=0` ⇒ `(P.coeff 0)(θ^{2^i}) = 0`（`i ≥ 1`）。 -/
theorem eval_coeff_zero_eq_zero_of_polySubst_eq_zero (P : Polynomial (Polynomial KInf))
    (hP : polySubst P omegaSeries = 0) {i : ℕ} (hi1 : 1 ≤ i) :
    (P.coeff 0).eval (thetaInf ^ (2 ^ i)) = 0 := by
  have h1 := tendsto_eval_polySubst_trunc_zero P hP hi1
  have h2 := tendsto_eval_eval_zero P (fun N => omegaTruncPoly N) (thetaInf ^ (2 ^ i))
    (tendsto_eval_omegaTruncPoly_zero hi1)
  exact (tendsto_nhds_unique h1 h2).symm

/-! ## 零点互异 -/

/-- **零点互异**：`i ↦ θ^{2^i}` 是单射（赋值 `exp(2^i)` 区分）。 -/
theorem thetaInf_pow_injective :
    Function.Injective (fun i : ℕ => thetaInf ^ (2 ^ i) : ℕ → KInf) := by
  intro i j h
  have hv : ((2 ^ i : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by
    have h' := congrArg Valued.v h
    rw [v_thetaInf_pow, v_thetaInf_pow, WithZero.exp_inj] at h'
    exact h'
  have h2 : (2 : ℕ) ^ i = 2 ^ j := by exact_mod_cast hv
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2

/-! ## 常数项为零与最终矛盾 -/

/-- **关于 `Y` 的常数项为零**：若 `P(t,Ω)=0`，则 `P.coeff 0 = 0`（无穷零点论证）。 -/
theorem coeff_zero_eq_zero_of_polySubst_eq_zero (P : Polynomial (Polynomial KInf))
    (hP : polySubst P omegaSeries = 0) : P.coeff 0 = 0 := by
  by_contra h0
  have hroot : ∀ i : ℕ, (P.coeff 0).IsRoot (thetaInf ^ (2 ^ (i + 1))) := by
    intro i
    exact eval_coeff_zero_eq_zero_of_polySubst_eq_zero P hP (i := i + 1) (by omega)
  have hinj : Function.Injective (fun i : ℕ => thetaInf ^ (2 ^ (i + 1)) : ℕ → KInf) := by
    intro i j h
    have := thetaInf_pow_injective h
    omega
  have hfin : Set.Finite {x : KInf | (P.coeff 0).IsRoot x} :=
    Polynomial.finite_setOfPred_isRoot h0
  have hinf : Set.Infinite (Set.range fun i : ℕ => thetaInf ^ (2 ^ (i + 1))) :=
    Set.infinite_range_of_injective hinj
  exact hinf (hfin.subset fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact hroot i)

/-- **`P(t,Ω)=0 ⇒ P=0`**：对 `Y` 的次数作强归纳。 -/
theorem eq_zero_of_polySubst_eq_zero (P : Polynomial (Polynomial KInf))
    (hP : polySubst P omegaSeries = 0) : P = 0 := by
  have H : ∀ n, ∀ Q : Polynomial (Polynomial KInf), Q.natDegree = n →
      polySubst Q omegaSeries = 0 → Q = 0 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih Q hdeg hQ
    by_contra hne
    have hc0 : Q.coeff 0 = 0 := coeff_zero_eq_zero_of_polySubst_eq_zero Q hQ
    have hdvd : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨R, hR⟩ := hdvd
    have hRne : R ≠ 0 := by
      intro hR0
      rw [hR0, mul_zero] at hR
      exact hne hR
    have hdegR : R.natDegree < m := by
      rw [hR, Polynomial.natDegree_X_mul hRne] at hdeg
      omega
    have hunit : IsUnit omegaSeries := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_zero_omegaSeries]
      exact isUnit_one
    have hsub : polySubst R omegaSeries = 0 := by
      have hmul : polySubst Q omegaSeries
          = polySubst (Polynomial.X : Polynomial (Polynomial KInf)) omegaSeries
            * polySubst R omegaSeries := by
        simp only [hR, polySubst, Polynomial.eval₂_mul]
      have hX : polySubst (Polynomial.X : Polynomial (Polynomial KInf)) omegaSeries
          = omegaSeries := by
        simp [polySubst]
      rw [hmul, hX] at hQ
      exact (IsUnit.mul_right_eq_zero hunit).mp hQ
    exact hRne (ih R.natDegree hdegR R rfl hsub)
  exact H P.natDegree P rfl hP

/-- **多项式替换为零当且仅当多项式为零**。 -/
theorem polySubst_eq_zero_iff (P : Polynomial (Polynomial KInf)) :
    polySubst P omegaSeries = 0 ↔ P = 0 := by
  constructor
  · exact eq_zero_of_polySubst_eq_zero P
  · rintro rfl
    simp [polySubst]

/-- **`Ω(t)` 在 `k∞[t]` 上超越**：不存在非平凡的多项式关系。 -/
theorem omegaSeries_transcendental :
    ∀ P : Polynomial (Polynomial KInf), P ≠ 0 → polySubst P omegaSeries ≠ 0 := by
  intro P hP hzero
  exact hP (eq_zero_of_polySubst_eq_zero P hzero)

end Omega
end Positive
end FormalDerivativeSchanuel
