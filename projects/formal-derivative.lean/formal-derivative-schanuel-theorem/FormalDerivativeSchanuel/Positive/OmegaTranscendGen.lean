import FormalDerivativeSchanuel.Positive.OmegaEvalGen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# 一般有限域上 `Ω(t)` 的超越性（25 号 · 「验收按所有 q」）

把已有各块拼成 blueprint 第 2 步的**无穷零点论证**（一般 `q = #F`）：

1. 设 `P ∈ k∞[t][Y]` 非零且 `P(t,Ω(t)) = 0`；
2. 截断 `S_N = Σ_{j≤N} a_j t^j`：`coeff_j P(t,S_N)` 对固定 `j` 最终为零，
   配合一致系数界 `v(coeff_j P(t,S_N)) ≤ exp(C_P − q^{⌊j/d⌋})` 得
   `(P(t,S_N))(c) → 0`（`c = θ^{q^i}`，`i ≥ 1`）；
3. 另一方面 `S_N(c) → Ω(c) = 0`，故 `(P(t,S_N))(c) → (P(t,0))(c) = (P.coeff 0)(c)`；
4. `θ^{q^i}`（`i ≥ 1`）两两不同，故 `P.coeff 0` 有无穷多零点，从而 `P.coeff 0 = 0`；
5. `X ∣ P`，写 `P = X·Q`；`polySubst` 是环同态、`polySubst X Ω = Ω`、`Ω` 的常数项为 `1`
   （幂级数环单位），故 `polySubst Q Ω = 0`；对 `deg_Y` 强归纳得 `Q = 0`，矛盾。

结论：`Ω(t)` 在 `k∞[t]` 上超越。这是 q=2 版 `Positive.OmegaTranscend` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## 截断的多项式形式 -/

/-- 截断的多项式版本 `S_N = Σ_{j≤N} a_j t^j ∈ k∞[t]`。 -/
noncomputable def omegaTruncPolyG (N : ℕ) : Polynomial (LaurentSeries F) :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C (omegaCoeffG F j) * Polynomial.X ^ j

/-- 截断的多项式求值等于部分和。 -/
theorem omegaTruncPolyG_eval (N : ℕ) (c : LaurentSeries F) :
    (omegaTruncPolyG F N).eval c
      = ∑ j ∈ Finset.range (N + 1), omegaCoeffG F j * c ^ j := by
  rw [omegaTruncPolyG, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- **截断在零点处求值趋于零**：`S_N(θ^{q^i}) → 0`（`i ≥ 1`）。 -/
theorem tendsto_eval_omegaTruncPolyG_zero {i : ℕ} (hi1 : 1 ≤ i) :
    Tendsto (fun N : ℕ => (omegaTruncPolyG F N).eval ((thetaG F) ^ (Fintype.card F ^ i)))
      atTop (𝓝 0) := by
  have h0 := (summable_omegaCoeffG_mul_pow F i).hasSum.tendsto_sum_nat
  rw [tsum_omegaCoeffG_mul_pow_eq_zero F i hi1] at h0
  have h1 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  refine h1.congr fun N => ?_
  exact (omegaTruncPolyG_eval F N _).symm

/-! ## 截断与系数嵌入 -/

/-- 截断的两种形式一致。 -/
theorem omegaTruncG_eq_coe (N : ℕ) :
    omegaTruncG F N = ((omegaTruncPolyG F N) : PowerSeries (LaurentSeries F)) := by
  simp only [omegaTruncG, omegaTruncPolyG]
  rw [show ((∑ j ∈ Finset.range (N + 1),
      Polynomial.C (omegaCoeffG F j) * Polynomial.X ^ j : Polynomial (LaurentSeries F))
      : PowerSeries (LaurentSeries F))
      = Polynomial.coeToPowerSeries.ringHom
          (∑ j ∈ Finset.range (N + 1),
            Polynomial.C (omegaCoeffG F j) * Polynomial.X ^ j) from
    Polynomial.coeToPowerSeries.ringHom_apply.symm]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- **替换与系数嵌入交换**：`P(t, ↑q) = ↑(P.eval q)`。 -/
theorem polySubstG_eq_coe (P : Polynomial (Polynomial (LaurentSeries F)))
    (q : Polynomial (LaurentSeries F)) :
    polySubstG F P (q : PowerSeries (LaurentSeries F))
      = ((P.eval q : Polynomial (LaurentSeries F)) : PowerSeries (LaurentSeries F)) := by
  rw [polySubstG, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [show ((P.eval q : Polynomial (LaurentSeries F)) : PowerSeries (LaurentSeries F))
      = Polynomial.coeToPowerSeries.ringHom (P.eval q) from
    Polynomial.coeToPowerSeries.ringHom_apply.symm]
  have heval : P.eval q = ∑ n ∈ P.support, P.coeff n * q ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heval, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, map_pow]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]

/-- **多项式幂级数在 `c` 处的 `tsum` 等于多项式求值**。 -/
theorem tsum_coeff_coe_eq_evalG (q : Polynomial (LaurentSeries F)) (c : LaurentSeries F) :
    (∑' j, PowerSeries.coeff j (q : PowerSeries (LaurentSeries F)) * c ^ j) = q.eval c := by
  rw [tsum_eq_sum (s := Finset.range (q.natDegree + 1)) ?_]
  · rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_coe]
  · intro j hj
    rw [Finset.mem_range] at hj
    have hcoeff : PowerSeries.coeff j (q : PowerSeries (LaurentSeries F)) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff, zero_mul]

/-! ## 截断求值的极限 -/

/-- **截断求值趋于零**：`P(t,Ω)=0` 时 `(P(t,S_N))(c) → 0`（`c = θ^{q^i}`，`i ≥ 1`）。 -/
theorem tendsto_eval_polySubstG_trunc_zero (P : Polynomial (Polynomial (LaurentSeries F)))
    (hP : polySubstG F P (omegaSeriesG F) = 0) {i : ℕ} (_hi1 : 1 ≤ i) :
    Tendsto (fun N => (P.eval (omegaTruncPolyG F N)).eval ((thetaG F) ^ (Fintype.card F ^ i)))
      atTop (𝓝 0) := by
  have hlim := tendsto_eval_zero_of_coeff_bound_q F
    (f := fun N => polySubstG F P (omegaTruncG F N))
    (C := WithZero.log (polyCoeffValSupG F P) + (P.natDegree : ℤ)
      + ((Fintype.card F : ℕ) : ℤ) ^ (polyDegSupG F P))
    (d := P.natDegree + 1) (i := i) (by omega)
    (fun N j => v_coeff_polySubstG_le F P N j)
    (fun j => tendsto_coeff_polySubstG_trunc F P hP j)
  refine hlim.congr fun N => ?_
  rw [omegaTruncG_eq_coe, polySubstG_eq_coe, tsum_coeff_coe_eq_evalG]

/-- **常数项在每个零点处取零**：`P(t,Ω)=0` ⇒ `(P.coeff 0)(θ^{q^i}) = 0`（`i ≥ 1`）。 -/
theorem eval_coeff_zero_eq_zero_of_polySubstG_eq_zero
    (P : Polynomial (Polynomial (LaurentSeries F)))
    (hP : polySubstG F P (omegaSeriesG F) = 0) {i : ℕ} (hi1 : 1 ≤ i) :
    (P.coeff 0).eval ((thetaG F) ^ (Fintype.card F ^ i)) = 0 := by
  have h1 := tendsto_eval_polySubstG_trunc_zero F P hP hi1
  have h2 := tendsto_eval_eval_zero_q F P (fun N => omegaTruncPolyG F N)
    ((thetaG F) ^ (Fintype.card F ^ i)) (tendsto_eval_omegaTruncPolyG_zero F hi1)
  exact (tendsto_nhds_unique h1 h2).symm

/-! ## 零点互异 -/

/-- **零点互异**：`i ↦ θ^{q^i}` 是单射（赋值 `exp(q^i)` 区分）。 -/
theorem thetaG_pow_pow_injective :
    Function.Injective
      (fun i : ℕ => (thetaG F) ^ (Fintype.card F ^ i) : ℕ → LaurentSeries F) := by
  intro i j h
  have hv : ((Fintype.card F ^ i : ℕ) : ℤ) = ((Fintype.card F ^ j : ℕ) : ℤ) := by
    have h' := congrArg Valued.v h
    rw [v_thetaG_pow, v_thetaG_pow, WithZero.exp_inj] at h'
    exact h'
  have h2 : (Fintype.card F) ^ i = Fintype.card F ^ j := by exact_mod_cast hv
  exact Nat.pow_right_injective (two_le_card F) h2

/-! ## 常数项为零与最终矛盾 -/

/-- **关于 `Y` 的常数项为零**：若 `P(t,Ω)=0`，则 `P.coeff 0 = 0`（无穷零点论证）。 -/
theorem coeff_zero_eq_zero_of_polySubstG_eq_zero
    (P : Polynomial (Polynomial (LaurentSeries F)))
    (hP : polySubstG F P (omegaSeriesG F) = 0) : P.coeff 0 = 0 := by
  by_contra h0
  have hroot : ∀ i : ℕ, (P.coeff 0).IsRoot ((thetaG F) ^ (Fintype.card F ^ (i + 1))) := by
    intro i
    exact eval_coeff_zero_eq_zero_of_polySubstG_eq_zero F P hP (i := i + 1) (by omega)
  have hinj : Function.Injective
      (fun i : ℕ => (thetaG F) ^ (Fintype.card F ^ (i + 1)) : ℕ → LaurentSeries F) := by
    intro i j h
    have := thetaG_pow_pow_injective F h
    omega
  have hfin : Set.Finite {x : LaurentSeries F | (P.coeff 0).IsRoot x} :=
    Polynomial.finite_setOfPred_isRoot h0
  have hinf : Set.Infinite (Set.range fun i : ℕ =>
      (thetaG F) ^ (Fintype.card F ^ (i + 1))) :=
    Set.infinite_range_of_injective hinj
  exact hinf (hfin.subset fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact hroot i)

/-- **`P(t,Ω)=0 ⇒ P=0`**：对 `Y` 的次数作强归纳。 -/
theorem eq_zero_of_polySubstG_eq_zero (P : Polynomial (Polynomial (LaurentSeries F)))
    (hP : polySubstG F P (omegaSeriesG F) = 0) : P = 0 := by
  have H : ∀ n, ∀ Q : Polynomial (Polynomial (LaurentSeries F)), Q.natDegree = n →
      polySubstG F Q (omegaSeriesG F) = 0 → Q = 0 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih Q hdeg hQ
    by_contra hne
    have hc0 : Q.coeff 0 = 0 := coeff_zero_eq_zero_of_polySubstG_eq_zero F Q hQ
    have hdvd : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨R, hR⟩ := hdvd
    have hRne : R ≠ 0 := by
      intro hR0
      rw [hR0, mul_zero] at hR
      exact hne hR
    have hdegR : R.natDegree < m := by
      rw [hR, Polynomial.natDegree_X_mul hRne] at hdeg
      omega
    have hunit : IsUnit (omegaSeriesG F) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_omegaSeriesG, omegaCoeffG_zero]
      exact isUnit_one
    have hsub : polySubstG F R (omegaSeriesG F) = 0 := by
      have hmul : polySubstG F Q (omegaSeriesG F)
          = polySubstG F (Polynomial.X : Polynomial (Polynomial (LaurentSeries F)))
              (omegaSeriesG F) * polySubstG F R (omegaSeriesG F) := by
        simp only [hR, polySubstG, Polynomial.eval₂_mul]
      have hX : polySubstG F (Polynomial.X : Polynomial (Polynomial (LaurentSeries F)))
          (omegaSeriesG F) = omegaSeriesG F := by
        simp [polySubstG]
      rw [hmul, hX] at hQ
      exact (IsUnit.mul_right_eq_zero hunit).mp hQ
    exact hRne (ih R.natDegree hdegR R rfl hsub)
  exact H P.natDegree P rfl hP

/-- **多项式替换为零当且仅当多项式为零**。 -/
theorem polySubstG_eq_zero_iff (P : Polynomial (Polynomial (LaurentSeries F))) :
    polySubstG F P (omegaSeriesG F) = 0 ↔ P = 0 := by
  constructor
  · exact eq_zero_of_polySubstG_eq_zero F P
  · rintro rfl
    simp [polySubstG]

/-- **`Ω(t)` 在 `k∞[t]` 上超越**：不存在非平凡的多项式关系。 -/
theorem omegaSeriesG_transcendental :
    ∀ P : Polynomial (Polynomial (LaurentSeries F)), P ≠ 0 →
      polySubstG F P (omegaSeriesG F) ≠ 0 := by
  intro P hP hzero
  exact hP (eq_zero_of_polySubstG_eq_zero F P hzero)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
