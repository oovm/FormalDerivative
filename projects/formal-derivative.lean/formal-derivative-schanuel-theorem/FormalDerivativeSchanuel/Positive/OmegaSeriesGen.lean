import FormalDerivativeSchanuel.Positive.OmegaPolyGen
import FormalDerivativeSchanuel.Positive.CarlitzEvalGen

/-!
# 一般有限域上的 `Ω(t)` 作为幂级数（25 号 · 「验收按所有 q」）

有限层多项式 `Ω_N(t) = ∏_{i=1}^{N}(1 − t·u^{q^i})` 的每个系数随 `N` 收敛：
递推 `coeff (k+1) Ω_{N+1} = coeff (k+1) Ω_N − coeff k Ω_N·u^{q^{N+1}}`，
差异赋值被 `v(u^{q^{N+1}}) = exp(−q^{N+1}) → 0` 控制。极限记为 `omegaCoeffG k`，

`Ω(t) := Σ_k omegaCoeffG k · t^k ∈ k∞[[t]]`。

系数赋值界取几何和形式：`v(coeff_j Ω_N) ≤ exp(−Σ_{i=1}^{j} q^i)`（最低次项
`u^{q+…+q^j}`）。这是 q=2 版 `Positive.OmegaSeries` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 几何指数和 `Σ_{i=1}^{j} q^i`。 -/
noncomputable def geomSum (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, Fintype.card F ^ (i + 1)

/-- 递推：`geomSum (j+1) = geomSum j + q^{j+1}`。 -/
theorem geomSum_succ (j : ℕ) :
    geomSum F (j + 1) = geomSum F j + Fintype.card F ^ (j + 1) := by
  rw [geomSum, Finset.sum_range_succ, geomSum]

/-- `v(u^m) ≤ 1`。 -/
theorem v_uG_pow_le_one (m : ℕ) : Valued.v ((uG F) ^ m) ≤ 1 := by
  rw [v_uG_pow]
  calc WithZero.exp (-(m : ℤ)) ≤ WithZero.exp 0 := WithZero.exp_le_exp.mpr (by omega)
    _ = 1 := WithZero.exp_zero

/-! ## 系数递推与赋值界 -/

/-- **系数递推**：`coeff (k+1) Ω_{N+1} = coeff (k+1) Ω_N − coeff k Ω_N·u^{q^{N+1}}`。 -/
theorem coeff_omegaPolyG_succ_succ (N k : ℕ) :
    (omegaPolyG F (N + 1)).coeff (k + 1)
      = (omegaPolyG F N).coeff (k + 1)
        - (omegaPolyG F N).coeff k * (uG F) ^ (Fintype.card F ^ (N + 1)) := by
  have h : omegaPolyG F N * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))
        * Polynomial.X : Polynomial (LaurentSeries F))
      = omegaPolyG F N
        - (omegaPolyG F N * Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))) * Polynomial.X := by
    ring
  rw [omegaPolyG, Finset.prod_range_succ, ← omegaPolyG, h, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]

/-- `Ω_N` 的常数项为 `1`。 -/
theorem coeff_zero_omegaPolyG (N : ℕ) : (omegaPolyG F N).coeff 0 = 1 := by
  induction N with
  | zero => simp [omegaPolyG]
  | succ N ih =>
      have h : (omegaPolyG F (N + 1)).coeff 0 = (omegaPolyG F N).coeff 0 := by
        have h' : omegaPolyG F N * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))
              * Polynomial.X : Polynomial (LaurentSeries F))
            = omegaPolyG F N
              - (omegaPolyG F N * Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))) * Polynomial.X := by
          ring
        rw [omegaPolyG, Finset.prod_range_succ, ← omegaPolyG, h', Polynomial.coeff_sub,
          Polynomial.coeff_mul_X_zero, sub_zero]
      rw [h, ih]

/-- `Ω_N` 的每个系数赋值都不超过 `1`。 -/
theorem v_coeff_omegaPolyG_le_one (N j : ℕ) :
    Valued.v ((omegaPolyG F N).coeff j) ≤ 1 := by
  induction N generalizing j with
  | zero =>
      rcases j with _ | j
      · simp [omegaPolyG]
      · rw [omegaPolyG, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
          if_neg (Nat.succ_ne_zero j), map_zero]
        exact zero_le
  | succ N ih =>
      rcases j with _ | k
      · have h : (omegaPolyG F (N + 1)).coeff 0 = (omegaPolyG F N).coeff 0 := by
          have h' : omegaPolyG F N * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))
                * Polynomial.X : Polynomial (LaurentSeries F))
              = omegaPolyG F N
                - (omegaPolyG F N * Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1))))
                  * Polynomial.X := by
            ring
          rw [omegaPolyG, Finset.prod_range_succ, ← omegaPolyG, h', Polynomial.coeff_sub,
            Polynomial.coeff_mul_X_zero, sub_zero]
        rw [h]
        exact ih 0
      · rw [coeff_omegaPolyG_succ_succ F N k, sub_eq_add_neg]
        refine le_trans (Valuation.map_add Valued.v _ _) (max_le (ih (k + 1)) ?_)
        rw [Valuation.map_neg, Valuation.map_mul]
        calc Valued.v ((omegaPolyG F N).coeff k) * Valued.v ((uG F) ^ (Fintype.card F ^ (N + 1)))
            ≤ 1 * 1 :=
              mul_le_mul (ih k) (v_uG_pow_le_one F _) zero_le zero_le
          _ = 1 := mul_one 1

/-- **次数界**：`coeff j Ω_N = 0`（`j > N`）。 -/
theorem coeff_omegaPolyG_eq_zero_of_lt (N j : ℕ) (hj : N < j) :
    (omegaPolyG F N).coeff j = 0 := by
  induction N generalizing j with
  | zero =>
      rw [omegaPolyG, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
        if_neg (Nat.ne_of_gt hj)]
  | succ N ih =>
      rcases j with _ | k
      · omega
      · rw [coeff_omegaPolyG_succ_succ F N k]
        have h1 : (omegaPolyG F N).coeff (k + 1) = 0 := ih (k + 1) (by omega)
        have h2 : (omegaPolyG F N).coeff k = 0 := ih k (by omega)
        rw [h1, h2, zero_mul, sub_zero]

/-- **系数赋值上界**：`v(coeff_j Ω_N) ≤ exp(−Σ_{i=1}^{j} q^i)`。 -/
theorem v_coeff_omegaPolyG_bound (N j : ℕ) :
    Valued.v ((omegaPolyG F N).coeff j)
      ≤ WithZero.exp (-((geomSum F j : ℕ) : ℤ)) := by
  induction N generalizing j with
  | zero =>
      rcases j with _ | j
      · rw [omegaPolyG, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
          if_pos rfl, map_one]
        have h : ((geomSum F 0 : ℕ) : ℤ) = 0 := by simp [geomSum]
        rw [h, neg_zero, WithZero.exp_zero]
      · rw [omegaPolyG, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
          if_neg (Nat.succ_ne_zero j), map_zero]
        exact zero_le
  | succ N ih =>
      rcases j with _ | k
      · rw [coeff_zero_omegaPolyG, map_one]
        have h : ((geomSum F 0 : ℕ) : ℤ) = 0 := by simp [geomSum]
        rw [h, neg_zero, WithZero.exp_zero]
      · by_cases hdeg : N + 1 < k + 1
        · rw [coeff_omegaPolyG_eq_zero_of_lt F (N + 1) (k + 1) hdeg, map_zero]
          exact zero_le
        · rw [coeff_omegaPolyG_succ_succ F N k, sub_eq_add_neg]
          refine le_trans (Valuation.map_add Valued.v _ _) (max_le (ih (k + 1)) ?_)
          rw [Valuation.map_neg, Valuation.map_mul, v_uG_pow]
          calc Valued.v ((omegaPolyG F N).coeff k)
                * WithZero.exp (-(((Fintype.card F ^ (N + 1) : ℕ)) : ℤ))
              ≤ WithZero.exp (-((geomSum F k : ℕ) : ℤ))
                  * WithZero.exp (-(((Fintype.card F ^ (N + 1) : ℕ)) : ℤ)) :=
                mul_le_mul_left (ih k) _
            _ = WithZero.exp (-((geomSum F k : ℕ) : ℤ)
                  + -(((Fintype.card F ^ (N + 1) : ℕ)) : ℤ)) := withZero_exp_mul _ _
            _ ≤ WithZero.exp (-((geomSum F (k + 1) : ℕ) : ℤ)) := by
                rw [WithZero.exp_le_exp]
                have hk : k ≤ N := by omega
                have hbc : Fintype.card F ^ (k + 1) ≤ Fintype.card F ^ (N + 1) :=
                  pow_le_pow_right₀ (by have := two_le_card F; omega) (by omega)
                have hgs : geomSum F (k + 1) = geomSum F k + Fintype.card F ^ (k + 1) :=
                  geomSum_succ F k
                rw [hgs]
                push_cast
                have hb : ((Fintype.card F ^ (k + 1) : ℕ) : ℤ)
                    ≤ ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast hbc
                linarith

/-! ## 系数序列的极限 -/

/-- `exp(−q^{N+1}) → 0`。 -/
theorem tendsto_exp_neg_card_pow :
    Tendsto (fun N : ℕ =>
      WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ))) atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = (WithZero.exp k : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  rw [hk]
  by_cases hk0 : k < 0
  · refine Filter.eventually_atTop.mpr ⟨(-k).toNat, fun N hN => ?_⟩
    rw [Set.mem_Iio, WithZero.exp_lt_exp]
    have hN' : ((-k).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have htoNat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hqge : 2 ^ (N + 1) ≤ Fintype.card F ^ (N + 1) :=
      pow_le_pow_left₀ (by norm_num) (two_le_card F) (N + 1)
    have hlt : (N + 1 : ℕ) < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have h1 : ((2 ^ (N + 1) : ℕ) : ℤ)
        ≤ ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast hqge
    have h2 : ((N + 1 : ℕ) : ℤ) < ((2 ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
    have h3 : (-k : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by
      have hN1 : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
      linarith
    linarith
  · refine Filter.eventually_atTop.mpr ⟨0, fun N _ => ?_⟩
    rw [Set.mem_Iio, WithZero.exp_lt_exp]
    have hpos : (0 : ℤ) < ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by
      have hq : 0 < Fintype.card F := by have := two_le_card F; omega
      exact_mod_cast pow_pos hq (N + 1)
    linarith

/-- 系数差异的赋值趋于零：被 `exp(−q^{N+1})` 控制。 -/
theorem tendsto_valuation_coeff_omegaPolyG_succ_sub (k : ℕ) :
    Tendsto (fun N => Valued.v ((omegaPolyG F (N + 1)).coeff (k + 1)
      - (omegaPolyG F N).coeff (k + 1))) atTop (𝓝 0) := by
  have hb := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_neg_card_pow F)
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  filter_upwards [hb g hg] with N hN
  refine lt_of_le_of_lt ?_ (Set.mem_Iio.mp hN)
  have hdiff : (omegaPolyG F (N + 1)).coeff (k + 1)
      - (omegaPolyG F N).coeff (k + 1)
      = -((omegaPolyG F N).coeff k * (uG F) ^ (Fintype.card F ^ (N + 1))) := by
    rw [coeff_omegaPolyG_succ_succ F N k]
    ring
  rw [hdiff, Valuation.map_neg, Valuation.map_mul, v_uG_pow]
  calc Valued.v ((omegaPolyG F N).coeff k)
        * WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ))
      ≤ 1 * WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) :=
        mul_le_mul_left (v_coeff_omegaPolyG_le_one F N k) _
    _ = WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)) := one_mul _

/-- **系数差异趋于零**（`k = 0` 时为恒零序列）。 -/
theorem tendsto_coeff_omegaPolyG_succ_sub (k : ℕ) :
    Tendsto (fun N => (omegaPolyG F (N + 1)).coeff k
      - (omegaPolyG F N).coeff k) atTop (𝓝 0) := by
  rcases k with _ | k
  · have hzero : (fun N => (omegaPolyG F (N + 1)).coeff 0
        - (omegaPolyG F N).coeff 0) = fun _ => 0 := by
      funext N
      rw [coeff_zero_omegaPolyG, coeff_zero_omegaPolyG, sub_self]
    rw [hzero]
    exact tendsto_const_nhds
  · exact Omega.tendsto_zero_of_valuation_tendsto
      (tendsto_valuation_coeff_omegaPolyG_succ_sub F k)

/-- 每个系数序列都是 Cauchy 序列。 -/
theorem cauchySeq_coeff_omegaPolyG (k : ℕ) :
    CauchySeq (fun N => (omegaPolyG F N).coeff k) :=
  Omega.cauchySeq_of_tendsto_sub (tendsto_coeff_omegaPolyG_succ_sub F k)

/-- `Ω(t)` 的第 `k` 个系数：`lim_N coeff k Ω_N`。 -/
noncomputable def omegaCoeffG (k : ℕ) : LaurentSeries F :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_coeff_omegaPolyG F k))

/-- 系数序列趋于 `omegaCoeffG k`。 -/
theorem tendsto_omegaCoeffG (k : ℕ) :
    Tendsto (fun N => (omegaPolyG F N).coeff k) atTop (𝓝 (omegaCoeffG F k)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_coeff_omegaPolyG F k))

/-- **赋值极限引理**：若 `f N → a` 且所有 `v(f N) ≤ B`，则 `v a ≤ B`。 -/
theorem v_le_of_tendstoG {a : LaurentSeries F} {f : ℕ → LaurentSeries F}
    {B : WithZero (Multiplicative ℤ)}
    (h : Tendsto f atTop (𝓝 a)) (hB : ∀ N, Valued.v (f N) ≤ B) : Valued.v a ≤ B := by
  by_cases ha : Valued.v a = 0
  · rw [ha]
    exact zero_le
  · have hconst : {y : LaurentSeries F | Valued.v y = Valued.v a} ∈ 𝓝 a :=
      Valued.locally_const ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually hconst)
    rw [← hN N le_rfl]
    exact hB N

/-- **系数赋值界（极限版）**：`v(omegaCoeffG k) ≤ exp(−Σ_{i=1}^{k} q^i)`。 -/
theorem v_omegaCoeffG_le (k : ℕ) :
    Valued.v (omegaCoeffG F k) ≤ WithZero.exp (-((geomSum F k : ℕ) : ℤ)) :=
  v_le_of_tendstoG F (tendsto_omegaCoeffG F k)
    (fun N => v_coeff_omegaPolyG_bound F N k)

/-- **`Ω(t) ∈ k∞[[t]]`**：系数由 `omegaCoeffG` 给出。 -/
noncomputable def omegaSeriesG : PowerSeries (LaurentSeries F) :=
  PowerSeries.mk (omegaCoeffG F)

/-- 系数刻画。 -/
theorem coeff_omegaSeriesG (k : ℕ) :
    PowerSeries.coeff k (omegaSeriesG F) = omegaCoeffG F k :=
  PowerSeries.coeff_mk k _

/-- 常数项为 `1`。 -/
theorem omegaCoeffG_zero : omegaCoeffG F 0 = 1 := by
  have hconst : (fun N : ℕ => (omegaPolyG F N).coeff 0) = fun _ => (1 : LaurentSeries F) := by
    funext N
    exact coeff_zero_omegaPolyG F N
  have h := tendsto_omegaCoeffG F 0
  rw [hconst] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- `Ω(t) ≠ 0`。 -/
theorem omegaSeriesG_ne_zero : omegaSeriesG F ≠ 0 := by
  intro h
  have h0 := coeff_omegaSeriesG F 0
  rw [h, omegaCoeffG_zero] at h0
  simp at h0

end OmegaGen
end Positive
end FormalDerivativeSchanuel
