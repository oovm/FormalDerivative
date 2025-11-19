import FormalDerivativeSchanuel.Positive.OmegaValueEvalGen

/-!
# 一般有限域上 `Ω(t)` 的无穷零点（25 号 · 「验收按所有 q」）

在 `k∞ = F((u))`、`q = #F` 上，证明幂级数 `Ω(t) = Σ_j a_j t^j` 在
`t = θ^{q^i}`（`i ≥ 1`）处取零：

* 该点处 `Σ_j a_j c^j` 收敛（`v(a_j c^j) ≤ exp(−Σ_{m≤j}q^m + j·q^i) → 0`）；
* 截断差 `Σ_{j≤N}(a_j − coeff_jΩ_N)c^j → 0`（逐项 `≤ exp(−q^{N+1} + N·q^i) → 0`）；
* 而 `Σ_{j≤N} coeff_jΩ_N·c^j = Ω_N(c) = 0`（`N ≥ i`，有限层零点）。

这是无穷零点超越论证（`OmegaTranscend`）的输入；q=2 版见 `Positive.OmegaZeroK`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## 赋值与增长引理 -/

/-- `v((θ^{q^i})^j) = exp(j·q^i)`。 -/
theorem v_thetaG_pow_pow' (i j : ℕ) :
    Valued.v (((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
      = WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) := by
  rw [map_pow, v_thetaG_pow, ← WithZero.exp_nsmul]
  congr 1

/-- **增长引理**：`−geomSum j + j·A → −∞`。 -/
theorem eventually_neg_geomSum_add_mul_lt (A : ℕ) (K : ℤ) :
    ∀ᶠ j : ℕ in atTop, -((geomSum F j : ℕ) : ℤ) + (j : ℤ) * (A : ℤ) < K := by
  have hA := Omega.eventually_mul_le_two_pow (A + 1)
  have hK : ∀ᶠ j : ℕ in atTop, (-K : ℤ) < (j : ℤ) := by
    refine Filter.eventually_atTop.mpr ⟨(-K).toNat + 1, fun j hj => ?_⟩
    have hj' : (-K).toNat ≤ j := by omega
    have h1 : ((-K).toNat : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj'
    have h2 : (-K : ℤ) ≤ ((-K).toNat : ℤ) := by
      by_cases h : 0 ≤ -K
      · rw [Int.toNat_of_nonneg h]
      · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge h))]
        omega
    linarith
  have hone : ∀ᶠ j : ℕ in atTop, 1 ≤ j := Filter.eventually_atTop.mpr ⟨1, fun j hj => hj⟩
  filter_upwards [hA, hK, hone] with j hA hKj hj1
  have hgeom : 2 ^ j ≤ geomSum F j := by
    have hqj : Fintype.card F ^ j ≤ geomSum F j := by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [geomSum_succ]
      exact Nat.le_add_left _ _
    exact le_trans (pow_le_pow_left₀ (by norm_num) (two_le_card F) j) hqj
  have hgeomZ : (2 : ℤ) ^ j ≤ ((geomSum F j : ℕ) : ℤ) := by
    have h1 : ((2 ^ j : ℕ) : ℤ) ≤ ((geomSum F j : ℕ) : ℤ) := by exact_mod_cast hgeom
    rwa [Nat.cast_pow] at h1
  have hmul : (j : ℤ) * (A : ℤ) ≤ (j : ℤ) * ((A + 1 : ℕ) : ℤ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast Nat.le_succ A
  push_cast at hA
  have hA' : (j : ℤ) * (A : ℤ) + (j : ℤ) ≤ (2 : ℤ) ^ j := by nlinarith [hA]
  linarith

/-! ## 点 `c = θ^{q^i}` 处的可和性 -/

/-- **可和性**：`Σ_j a_j·(θ^{q^i})^j` 可和。 -/
theorem summable_omegaCoeffG_mul_pow (i : ℕ) :
    Summable (fun j : ℕ =>
      omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev : ∀ᶠ j : ℕ in atTop,
      -((geomSum F j : ℕ) : ℤ) + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ) < K :=
    eventually_neg_geomSum_add_mul_lt F (Fintype.card F ^ i) K
  filter_upwards [hev] with j hj
  rw [hK, Set.mem_Iio, Valuation.map_mul, v_thetaG_pow_pow']
  calc Valued.v (omegaCoeffG F j)
        * WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ))
      ≤ WithZero.exp (-((geomSum F j : ℕ) : ℤ))
          * WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) :=
        mul_le_mul_left (v_omegaCoeffG_le F j) _
    _ = WithZero.exp (-((geomSum F j : ℕ) : ℤ)
          + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
    _ < WithZero.exp K := WithZero.exp_lt_exp.mpr hj

/-! ## 任意点的求值展开 -/

/-- **求值展开**：`(Ω_N)(c) = Σ_{j≤N} coeff_j(Ω_N)·c^j`。 -/
theorem omegaPolyG_eval_eq_sum (N : ℕ) (c : LaurentSeries F) :
    (omegaPolyG F N).eval c
      = ∑ j ∈ Finset.range (N + 1), (omegaPolyG F N).coeff j * c ^ j :=
  Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (natDegree_omegaPolyG_le F N)) c

/-! ## 截断差趋于零 -/

/-- **截断差趋于零**（点 `c = θ^{q^i}`）。 -/
theorem tendsto_omegaEvalSumG_sub_omegaPartG_pow (i : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range (N + 1),
          omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
        - ∑ j ∈ Finset.range (N + 1),
          (omegaPolyG F N).coeff j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
      atTop (𝓝 0) := by
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev : ∀ᶠ N : ℕ in atTop,
      -((Fintype.card F ^ (N + 1) : ℕ) : ℤ)
        + (N : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ) < K := by
    have hA := Omega.eventually_mul_le_two_pow (Fintype.card F ^ i + 1)
    have hK : ∀ᶠ N : ℕ in atTop, (-K : ℤ) < (N : ℤ) := by
      refine Filter.eventually_atTop.mpr ⟨(-K).toNat + 1, fun N hN => ?_⟩
      have hN' : (-K).toNat ≤ N := by omega
      have h1 : ((-K).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN'
      have h2 : (-K : ℤ) ≤ ((-K).toNat : ℤ) := by
        by_cases h : 0 ≤ -K
        · rw [Int.toNat_of_nonneg h]
        · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge h))]
          omega
      linarith
    have h2N : ∀ᶠ N : ℕ in atTop,
        (2 : ℤ) ^ N ≤ ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by
      refine Filter.Eventually.of_forall fun N => ?_
      have h1 : (2 : ℕ) ^ N ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℕ) ^ (N + 1) ≤ Fintype.card F ^ (N + 1) :=
        pow_le_pow_left₀ (by norm_num) (two_le_card F) (N + 1)
      have h3 : ((2 ^ N : ℕ) : ℤ) ≤ ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by
        exact_mod_cast le_trans h1 h2
      rwa [Nat.cast_pow] at h3
    filter_upwards [hA, hK, h2N] with N hA hKj h2N
    have hmul : (N : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
        ≤ (N : ℤ) * ((Fintype.card F ^ i + 1 : ℕ) : ℤ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast Nat.le_succ (Fintype.card F ^ i)
    push_cast at hA
    rw [← Nat.cast_pow] at hA
    have hA' : (N : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ) + (N : ℤ) ≤ (2 : ℤ) ^ N := by
      nlinarith [hA]
    linarith
  filter_upwards [hev] with N hN
  rw [hK, Set.mem_Iio]
  have hd : (∑ j ∈ Finset.range (N + 1),
        omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
      - ∑ j ∈ Finset.range (N + 1),
        (omegaPolyG F N).coeff j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j
      = ∑ j ∈ Finset.range (N + 1),
          ((omegaCoeffG F j - (omegaPolyG F N).coeff j)
            * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd]
  refine lt_of_le_of_lt (v_sum_le_of_forall_intG F ?_) (WithZero.exp_lt_exp.mpr hN)
  intro j hj
  rw [Finset.mem_range] at hj
  have hjN : j ≤ N := by omega
  rw [Valuation.map_mul, v_thetaG_pow_pow']
  calc Valued.v (omegaCoeffG F j - (omegaPolyG F N).coeff j)
        * WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ))
      ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ))
          * WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) :=
        mul_le_mul_left (v_omegaCoeffG_sub_coeff_le F N j hjN) _
    _ = WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)
          + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
    _ ≤ WithZero.exp (-((Fintype.card F ^ (N + 1) : ℕ) : ℤ)
          + (N : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) := by
        rw [WithZero.exp_le_exp]
        have hji : (j : ℤ) ≤ (N : ℤ) := by exact_mod_cast hjN
        have hq : (0 : ℤ) ≤ ((Fintype.card F ^ i : ℕ) : ℤ) := by positivity
        nlinarith

/-! ## 主定理：无穷零点 -/

/-- **`Ω(t)` 在 `t = θ^{q^i}` 处取零**（`i ≥ 1`）。 -/
theorem tsum_omegaCoeffG_mul_pow_eq_zero (i : ℕ) (hi : 1 ≤ i) :
    (∑' j : ℕ, omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) = 0 := by
  have hS0 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) atTop
      (𝓝 (∑' j : ℕ, omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)) :=
    (summable_omegaCoeffG_mul_pow F i).hasSum.tendsto_sum_nat
  have hS : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) atTop
      (𝓝 (∑' j : ℕ, omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)) :=
    hS0.comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      (omegaPolyG F N).coeff j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨i, fun N hN => hN⟩] with N hN
    rw [← omegaPolyG_eval_eq_sum F N, omegaPolyG_eval_pow_eq_zero F N i hi hN]
  have hTS : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      omegaCoeffG F j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) atTop (𝓝 0) := by
    have h := hT.add (tendsto_omegaEvalSumG_sub_omegaPartG_pow F i)
    simpa [add_sub_cancel] using h
  exact tendsto_nhds_unique hS hTS

end OmegaGen
end Positive
end FormalDerivativeSchanuel
