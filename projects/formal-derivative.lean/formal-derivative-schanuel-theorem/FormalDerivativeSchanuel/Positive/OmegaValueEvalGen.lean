import FormalDerivativeSchanuel.Positive.OmegaSeriesGen
import FormalDerivativeSchanuel.Positive.OmegaSummable

/-!
# 一般有限域上的 `Ω(θ)`：函数值 = 点值极限（25 号 · 「验收按所有 q」）

把 `OmegaSeriesGen` 构造的幂级数 `Ω(t) = Σ_j a_j t^j` 在 `t = θ` 处求值，
证明

`Σ'_j a_j·θ^j = lim_N ω_N = omegaAtThetaG`。

证明路线：
* `ω_N = (∏_{i≤N}(1 − t·u^{q^i}))(θ) = Σ_{j≤N} coeff_j(Ω_N)·θ^j`（次数 ≤ N）；
* 截断差 `Σ_{j≤N}(a_j − coeff_jΩ_N)·θ^j → 0`：由系数稳定速度
  `v(a_j − coeff_jΩ_N) ≤ exp(−q^{N+1})`（`j ≤ N`）与 `v(θ^j) = exp j` 得
  逐项 `≤ exp(−q^{N+1}+N) → 0`；
* 于是 `Σ_{j≤N}a_jθ^j → lim ω_N`，而它按定义也趋于 `tsum`，极限唯一。

这是 q=2 版 `Positive.OmegaValueEval` 的一般化（不含归一化因子 `u²`）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 有限和的赋值被逐项界控制（一般 `F`）。 -/
theorem v_sum_le_of_forall_intG {ι : Type*} {s : Finset ι}
    {g : ι → LaurentSeries F} {B : WithZero (Multiplicative ℤ)}
    (h : ∀ j ∈ s, Valued.v (g j) ≤ B) :
    Valued.v (∑ j ∈ s, g j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, map_zero]
      exact zero_le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (Valuation.map_add Valued.v _ _) (max_le (h a (Finset.mem_insert_self a s)) ?_)
      exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

/-! ## 系数稳定速度 -/

/-- 单步系数差异的赋值界。 -/
theorem v_coeff_omegaPolyG_succ_sub_le (N j : ℕ) (hj : j ≤ N) :
    Valued.v ((omegaPolyG F (N + 1)).coeff j - (omegaPolyG F N).coeff j)
      ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) := by
  rcases j with _ | k
  · have hzero : (omegaPolyG F (N + 1)).coeff 0 - (omegaPolyG F N).coeff 0 = 0 := by
      rw [coeff_zero_omegaPolyG, coeff_zero_omegaPolyG, sub_self]
    rw [hzero, map_zero]
    exact zero_le
  · have hdiff : (omegaPolyG F (N + 1)).coeff (k + 1) - (omegaPolyG F N).coeff (k + 1)
        = -((omegaPolyG F N).coeff k * (uG F) ^ (Fintype.card F ^ (N + 1))) := by
      rw [coeff_omegaPolyG_succ_succ F N k]
      ring
    rw [hdiff, Valuation.map_neg, Valuation.map_mul, v_uG_pow]
    calc Valued.v ((omegaPolyG F N).coeff k)
          * WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ))
        ≤ 1 * WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) :=
          mul_le_mul_left (v_coeff_omegaPolyG_le_one F N k) _
      _ = WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) := one_mul _

/-- **多步系数稳定速度**：`N ≤ M` 时 `v(coeff_jΩ_M − coeff_jΩ_N) ≤ exp(−q^{N+1})`。 -/
theorem v_coeff_omegaPolyG_sub_le (N M j : ℕ) (hj : j ≤ N) (hNM : N ≤ M) :
    Valued.v ((omegaPolyG F M).coeff j - (omegaPolyG F N).coeff j)
      ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) := by
  have htel : (omegaPolyG F M).coeff j - (omegaPolyG F N).coeff j
      = ∑ m ∈ Finset.range (M - N),
          ((omegaPolyG F (N + m + 1)).coeff j - (omegaPolyG F (N + m)).coeff j) := by
    have hsum := Finset.sum_range_sub (fun m => (omegaPolyG F (N + m)).coeff j) (M - N)
    rw [Nat.add_sub_cancel' hNM] at hsum
    simpa [add_comm, add_left_comm, add_assoc] using hsum.symm
  rw [htel]
  refine v_sum_le_of_forall_intG F fun m _ => ?_
  have h1 : j ≤ N + m := by omega
  refine le_trans (v_coeff_omegaPolyG_succ_sub_le F (N + m) j h1) ?_
  refine WithZero.exp_le_exp.mpr ?_
  have hq : Fintype.card F ^ (N + 1) ≤ Fintype.card F ^ (N + m + 1) :=
    pow_le_pow_right₀ (by have := two_le_card F; omega) (by omega)
  have hcast : ((Fintype.card F ^ (N + 1) : ℕ) : ℤ)
      ≤ ((Fintype.card F ^ (N + m + 1) : ℕ) : ℤ) := by exact_mod_cast hq
  linarith

/-- **极限系数稳定速度**：`j ≤ N` 时 `v(a_j − coeff_jΩ_N) ≤ exp(−q^{N+1})`。 -/
theorem v_omegaCoeffG_sub_coeff_le (N j : ℕ) (hj : j ≤ N) :
    Valued.v (omegaCoeffG F j - (omegaPolyG F N).coeff j)
      ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) := by
  have hlim : Tendsto (fun M => (omegaPolyG F M).coeff j - (omegaPolyG F N).coeff j)
      atTop (𝓝 (omegaCoeffG F j - (omegaPolyG F N).coeff j)) :=
    (tendsto_omegaCoeffG F j).sub tendsto_const_nhds
  by_cases ha : Valued.v (omegaCoeffG F j - (omegaPolyG F N).coeff j) = 0
  · rw [ha]
    exact zero_le
  · have hconst : {y : LaurentSeries F |
        Valued.v y = Valued.v (omegaCoeffG F j - (omegaPolyG F N).coeff j)} ∈
        𝓝 (omegaCoeffG F j - (omegaPolyG F N).coeff j) :=
      Valued.locally_const ha
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually hconst)
    refine le_of_eq_of_le ?_ (v_coeff_omegaPolyG_sub_le F N (max M₀ N) j hj (le_max_right _ _))
    rw [hM₀ (max M₀ N) (le_max_left _ _)]

/-! ## 次数界与求值展开 -/

/-- `Ω_N` 的次数不超过 `N`。 -/
theorem natDegree_omegaPolyG_le (N : ℕ) : (omegaPolyG F N).natDegree ≤ N :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun m hm => coeff_omegaPolyG_eq_zero_of_lt F N m hm

/-- **点值层的求值展开**：`ω_N = Σ_{j≤N} coeff_j(Ω_N)·θ^j`。 -/
theorem omegaPartG_eq_sum (N : ℕ) :
    omegaPartG F N = ∑ j ∈ Finset.range (N + 1),
      (omegaPolyG F N).coeff j * (thetaG F) ^ j := by
  rw [← omegaPolyG_eval_theta F N,
    Polynomial.eval_eq_sum_range' (n := N + 1) (Nat.lt_succ_of_le (natDegree_omegaPolyG_le F N))
      (thetaG F)]

/-! ## 求和：`Σ_j a_j θ^j` -/

/-- `v(θ^j) = exp j`。 -/
theorem v_thetaG_pow' (j : ℕ) :
    Valued.v ((thetaG F) ^ j) = WithZero.exp (j : ℤ) := v_thetaG_pow F j

/-- **可和性**：`Σ_j a_j·θ^j` 可和。 -/
theorem summable_omegaCoeffG_mul_theta :
    Summable (fun j : ℕ => omegaCoeffG F j * (thetaG F) ^ j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev : ∀ᶠ j : ℕ in atTop, -((geomSum F j : ℕ) : ℤ) + (j : ℤ) < K := by
    have hdom := Omega.eventually_pow_div_dominates 1 0 (le_refl 1) (-K + 1)
    have hone : ∀ᶠ j : ℕ in atTop, 1 ≤ j := Filter.eventually_atTop.mpr ⟨1, fun j hj => hj⟩
    filter_upwards [hdom, hone] with j hj hj1
    rw [Nat.div_one] at hj
    have h2_0 : (((2 ^ 0 : ℕ)) : ℤ) = 1 := by norm_num
    rw [h2_0, mul_one] at hj
    -- geomSum j ≥ q^j ≥ 2^j
    have hgeom : Fintype.card F ^ j ≤ geomSum F j := by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [geomSum_succ]
      exact Nat.le_add_left _ _
    have h2 : (2 : ℤ) ^ j ≤ ((Fintype.card F ^ j : ℕ) : ℤ) := by
      have h2' : (2 : ℕ) ^ j ≤ Fintype.card F ^ j :=
        pow_le_pow_left₀ (by norm_num) (two_le_card F) j
      have h2'' : (((2 : ℕ) ^ j : ℕ) : ℤ) ≤ ((Fintype.card F ^ j : ℕ) : ℤ) := by exact_mod_cast h2'
      rwa [Nat.cast_pow] at h2''
    have h3 : ((Fintype.card F ^ j : ℕ) : ℤ) ≤ ((geomSum F j : ℕ) : ℤ) := by
      exact_mod_cast hgeom
    linarith
  filter_upwards [hev] with j hj
  rw [hK, Set.mem_Iio, Valuation.map_mul, v_thetaG_pow']
  calc Valued.v (omegaCoeffG F j) * WithZero.exp (j : ℤ)
      ≤ WithZero.exp (-((geomSum F j : ℕ) : ℤ)) * WithZero.exp (j : ℤ) :=
        mul_le_mul_left (v_omegaCoeffG_le F j) _
    _ = WithZero.exp (-((geomSum F j : ℕ) : ℤ) + (j : ℤ)) := withZero_exp_mul _ _
    _ < WithZero.exp K := WithZero.exp_lt_exp.mpr hj

/-! ## 函数值 = 点值极限 -/

/-- **截断差趋于零**：`Σ_{j≤N}(a_j − coeff_jΩ_N)·θ^j → 0`。 -/
theorem tendsto_omegaEvalSumG_sub_omegaPartG :
    Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range (N + 1), omegaCoeffG F j * (thetaG F) ^ j)
        - ∑ j ∈ Finset.range (N + 1), (omegaPolyG F N).coeff j * (thetaG F) ^ j)
      atTop (𝓝 0) := by
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev : ∀ᶠ N : ℕ in atTop,
      -((Fintype.card F ^ (N + 1) : ℕ) : ℤ) + (N : ℤ) < K := by
    have hdom := Omega.eventually_pow_div_dominates 1 0 (le_refl 1) (-K + 1)
    filter_upwards [hdom] with N hN
    rw [Nat.div_one] at hN
    have h2_0 : (((2 ^ 0 : ℕ)) : ℤ) = 1 := by norm_num
    rw [h2_0, mul_one] at hN
    have hq2 : (2 : ℤ) ^ N ≤ (((2 : ℕ) ^ (N + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hq3 : (((2 : ℕ) ^ (N + 1) : ℕ) : ℤ) ≤ ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by
      have h : (2 : ℕ) ^ (N + 1) ≤ Fintype.card F ^ (N + 1) :=
        pow_le_pow_left₀ (by norm_num) (two_le_card F) (N + 1)
      exact_mod_cast h
    linarith
  filter_upwards [hev] with N hN
  rw [hK, Set.mem_Iio]
  have hd : (∑ j ∈ Finset.range (N + 1), omegaCoeffG F j * (thetaG F) ^ j)
        - ∑ j ∈ Finset.range (N + 1), (omegaPolyG F N).coeff j * (thetaG F) ^ j
      = ∑ j ∈ Finset.range (N + 1),
          ((omegaCoeffG F j - (omegaPolyG F N).coeff j) * (thetaG F) ^ j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd]
  refine lt_of_le_of_lt (v_sum_le_of_forall_intG F ?_) (WithZero.exp_lt_exp.mpr hN)
  intro j hj
  rw [Finset.mem_range] at hj
  have hjN : j ≤ N := by omega
  rw [Valuation.map_mul, v_thetaG_pow']
  calc Valued.v (omegaCoeffG F j - (omegaPolyG F N).coeff j) * WithZero.exp (j : ℤ)
      ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) * WithZero.exp (j : ℤ) :=
        mul_le_mul_left (v_omegaCoeffG_sub_coeff_le F N j hjN) _
    _ = WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ) + (j : ℤ)) := withZero_exp_mul _ _
    _ ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ) + (N : ℤ)) := by
        rw [WithZero.exp_le_exp]
        have : (j : ℤ) ≤ (N : ℤ) := by exact_mod_cast hjN
        linarith

/-- **函数值 = 点值极限**：`Σ'_j a_j·θ^j = lim_N ω_N = Ω(θ)`。 -/
theorem tsum_omegaCoeffG_mul_theta_eq_value :
    (∑' j : ℕ, omegaCoeffG F j * (thetaG F) ^ j) = omegaAtThetaG F := by
  have hS0 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      omegaCoeffG F j * (thetaG F) ^ j) atTop
      (𝓝 (∑' j : ℕ, omegaCoeffG F j * (thetaG F) ^ j)) :=
    (summable_omegaCoeffG_mul_theta F).hasSum.tendsto_sum_nat
  have hS : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      omegaCoeffG F j * (thetaG F) ^ j) atTop
      (𝓝 (∑' j : ℕ, omegaCoeffG F j * (thetaG F) ^ j)) :=
    hS0.comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      (omegaPolyG F N).coeff j * (thetaG F) ^ j) atTop (𝓝 (omegaAtThetaG F)) := by
    refine (tendsto_omegaPartG F).congr' ?_
    filter_upwards with N
    exact omegaPartG_eq_sum F N
  have hTS : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      omegaCoeffG F j * (thetaG F) ^ j) atTop (𝓝 (omegaAtThetaG F)) := by
    have h := hT.add (tendsto_omegaEvalSumG_sub_omegaPartG F)
    simpa [add_sub_cancel] using h
  exact tendsto_nhds_unique hS hTS

end OmegaGen
end Positive
end FormalDerivativeSchanuel
