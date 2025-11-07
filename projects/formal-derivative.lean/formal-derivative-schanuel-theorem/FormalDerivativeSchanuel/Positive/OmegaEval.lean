import FormalDerivativeSchanuel.Positive.OmegaSummable

/-!
# 一致系数界下的求值收敛（25 号 · 第 2 步·求值层，q = 2）

设 `f_N ∈ k∞[[t]]` 的系数满足**一致超指数界**

`v(coeff_j f_N) ≤ exp(C − 2^{⌊j/d⌋})`（`d ≥ 1` 固定）。

对零点 `c = θ^{2^i}`：

* 每一项 `coeff_j f_N · c^j` 的赋值被 `exp(C + j·2^i − 2^{⌊j/d⌋})` 控制，故逐 `N`
  可和（`summable_of_coeff_bound`）；
* 尾部 `j ≥ J` 的一致赋值界为 `exp(C − 2^{⌊j/(2d)⌋})`，随 `J → ∞` 趋于零
  （`exists_tail_coeff_bound`）。

这是“系数逐点收敛 ⇒ 求值收敛”的度量准备。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-- **一般系数界下的指数极限**：`exp(C + j·2^i − 2^{⌊j/d⌋}) → 0`（`d ≥ 1`）。 -/
theorem tendsto_exp_coeff_bound (C : ℤ) (d i : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun j : ℕ =>
      WithZero.exp (C + (j : ℤ) * ((2 ^ i : ℕ) : ℤ) - (2 : ℤ) ^ (j / d)))
      atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = WithZero.exp K :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev := eventually_pow_div_dominates d i hd (C - K + 1)
  filter_upwards [hev] with j hj
  rw [hK, Set.mem_Iio, WithZero.exp_lt_exp]
  linarith

/-- **系数界下的可和性**：`v(g_j) ≤ exp(C − 2^{⌊j/d⌋})` ⇒ `Σ_j g_j c^j` 可和。 -/
theorem summable_of_coeff_bound {g : ℕ → KInf} {C : ℤ} {d i : ℕ} (hd : 1 ≤ d)
    (h : ∀ j, Valued.v (g j) ≤ WithZero.exp (C - (2 : ℤ) ^ (j / d))) :
    Summable (fun j => g j * (thetaInf ^ (2 ^ i)) ^ j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g0 hg0
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_coeff_bound C d i hd) g0 hg0
  filter_upwards [hlim] with j hj
  refine lt_of_le_of_lt ?_ (Set.mem_Iio.mp hj)
  rw [Valuation.map_mul, v_thetaInf_pow_pow]
  calc Valued.v (g j) * WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ))
      ≤ WithZero.exp (C - (2 : ℤ) ^ (j / d))
        * WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ)) :=
        mul_le_mul (h j) le_rfl zero_le zero_le
    _ = WithZero.exp ((C - (2 : ℤ) ^ (j / d))
          + (j : ℤ) * ((2 ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
    _ = WithZero.exp (C + (j : ℤ) * ((2 ^ i : ℕ) : ℤ) - (2 : ℤ) ^ (j / d)) := by
        congr 1
        ring

/-- **尾部一致界**：存在 `J0`，使 `j ≥ J0` 时
`C − 2^{⌊j/d⌋} + j·2^i ≤ C − 2^{⌊j/(2d)⌋}`。 -/
theorem exists_tail_coeff_bound (C : ℤ) (d i : ℕ) (hd : 1 ≤ d) :
    ∃ J0, ∀ j ≥ J0,
      C - (2 : ℤ) ^ (j / d) + (j : ℤ) * ((2 ^ i : ℕ) : ℤ)
        ≤ C - (2 : ℤ) ^ (j / (2 * d)) := by
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp
    (eventually_pow_div_dominates (2 * d) (i + 1) (by omega) 0)
  refine ⟨max J0 (2 * (2 * d)), fun j hj => ?_⟩
  have hj0 : J0 ≤ j := le_trans (le_max_left _ _) hj
  have hj1 : 2 * (2 * d) ≤ j := le_trans (le_max_right _ _) hj
  set q : ℕ := j / (2 * d) with hq
  set m : ℤ := (2 : ℤ) ^ q with hm
  have hp : (j : ℤ) * ((2 ^ (i + 1) : ℕ) : ℤ) ≤ m := hJ0 j hj0
  have hcast : ((2 ^ (i + 1) : ℕ) : ℤ) = 2 * ((2 ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hp
  have hq1 : 1 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)]
    omega
  have hm2 : (2 : ℤ) ≤ m := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
      _ ≤ (2 : ℤ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2 : m * m ≤ (2 : ℤ) ^ (j / d) := by
    have hdm : 2 * q ≤ j / d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
      have h := Nat.div_mul_le_self j (2 * d)
      calc 2 * q * d = q * (2 * d) := by rw [hq]; ring
        _ ≤ j := h
    calc m * m = (2 : ℤ) ^ q * (2 : ℤ) ^ q := by rw [hm]
      _ = (2 : ℤ) ^ (q + q) := (pow_add _ _ _).symm
      _ = (2 : ℤ) ^ (2 * q) := by
          congr 1
          omega
      _ ≤ (2 : ℤ) ^ (j / d) := pow_le_pow_right₀ (by norm_num) hdm
  have hj2i : (0 : ℤ) ≤ (j : ℤ) * ((2 ^ i : ℕ) : ℤ) := by positivity
  nlinarith [hpow2, hm2, hj2i, hp]

/-! ## 严格赋值界与求值连续性 -/

/-- `k∞` 的赋值是满射（`v(single (−k) 1) = exp k`）。 -/
theorem v_surjective : Function.Surjective
    (Valued.v : KInf → WithZero (Multiplicative ℤ)) := by
  intro g
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, g = WithZero.exp k :=
      ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
    refine ⟨HahnSeries.single (-k) (1 : ZMod 2), ?_⟩
    rw [LaurentSeries.valuation_single_zpow, hk]
    congr 1
    ring

/-- 有限和的严格赋值界。 -/
theorem v_sum_lt_of_lt {ι : Type*} {s : Finset ι} {u : ι → KInf}
    {B : WithZero (Multiplicative ℤ)} (hB : B ≠ 0)
    (h : ∀ j ∈ s, Valued.v (u j) < B) :
    Valued.v (∑ j ∈ s, u j) < B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, map_zero]
      exact zero_lt_iff.mpr hB
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (Valuation.map_add Valued.v _ _)
        (max_lt (h a (Finset.mem_insert_self a s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- 极限的严格赋值界。 -/
theorem v_lt_of_tendsto {a : KInf} {f : ℕ → KInf}
    {B : WithZero (Multiplicative ℤ)} (h : Tendsto f atTop (𝓝 a))
    (hB : B ≠ 0) (hf : ∀ N, Valued.v (f N) < B) : Valued.v a < B := by
  by_cases ha : Valued.v a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hB
  · have hconst : {y : KInf | Valued.v y = Valued.v a} ∈ 𝓝 a :=
      Valued.locally_const ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually hconst)
    rw [← hN N le_rfl]
    exact hf N

/-- `tsum` 的严格赋值界。 -/
theorem v_tsum_lt_of_lt {u : ℕ → KInf} (hu : Summable u)
    {B : WithZero (Multiplicative ℤ)} (hB : B ≠ 0) (h : ∀ n, Valued.v (u n) < B) :
    Valued.v (∑' n, u n) < B :=
  v_lt_of_tendsto hu.hasSum.tendsto_sum_nat hB
    (fun N => v_sum_lt_of_lt hB (fun n _ => h n))

/-- **求值连续性**：一致系数界 + 系数逐点趋于零 ⇒ 零点处求值趋于零。

对 `f_N ∈ k∞[[t]]`，若 `v(coeff_j f_N) ≤ exp(C − 2^{⌊j/d⌋})` 且每个
`coeff_j f_N → 0`，则 `Σ_j coeff_j(f_N)·c^j → 0`（`c = θ^{2^i}`）。 -/
theorem tendsto_eval_zero_of_coeff_bound
    {f : ℕ → PowerSeries KInf} {C : ℤ} {d i : ℕ} (hd : 1 ≤ d)
    (hbound : ∀ N j, Valued.v (PowerSeries.coeff j (f N))
      ≤ WithZero.exp (C - (2 : ℤ) ^ (j / d)))
    (hconv : ∀ j, Tendsto (fun N => PowerSeries.coeff j (f N)) atTop (𝓝 0)) :
    Tendsto (fun N => ∑' j, PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j)
      atTop (𝓝 0) := by
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  -- 尾部界随 `J` 趋于零
  have htail_lim : Tendsto (fun J : ℕ => WithZero.exp (C - (2 : ℤ) ^ (J / (2 * d))))
      atTop (𝓝 0) := by
    rw [(WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro g0 hg0
    obtain ⟨K, hK⟩ : ∃ K : ℤ, g0 = WithZero.exp K :=
      ⟨WithZero.log g0, (WithZero.exp_log hg0).symm⟩
    have hev := eventually_pow_div_dominates (2 * d) 0 (by omega) (C - K + 1)
    filter_upwards [hev] with J hJ
    rw [hK, Set.mem_Iio, WithZero.exp_lt_exp]
    have hone : ((2 ^ 0 : ℕ) : ℤ) = 1 := by norm_num
    rw [hone, mul_one] at hJ
    linarith
  obtain ⟨J0, hJ0⟩ := exists_tail_coeff_bound C d i hd
  have hevJ : ∀ᶠ J : ℕ in atTop, WithZero.exp (C - (2 : ℤ) ^ (J / (2 * d))) < g :=
    (WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp htail_lim g hg
  obtain ⟨J, hJall⟩ := Filter.eventually_atTop.mp
    (hevJ.and (Filter.eventually_atTop.mpr ⟨J0, fun J hJ => hJ⟩))
  have hJ1 : WithZero.exp (C - (2 : ℤ) ^ (J / (2 * d))) < g := (hJall J le_rfl).1
  have hJ2 : J0 ≤ J := (hJall J le_rfl).2
  -- 头部（固定 `J` 项）最终小于 `g`
  have hhead : ∀ᶠ N in atTop,
      Valued.v (∑ j ∈ Finset.range J,
        PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j) < g := by
    have hsingle : ∀ j ∈ Finset.range J, ∀ᶠ N in atTop,
        Valued.v (PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j) < g := by
      intro j _
      have hbj : Tendsto (fun N =>
          PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j) atTop (𝓝 0) := by
        have h := (hconv j).mul_const ((thetaInf ^ (2 ^ i)) ^ j)
        simpa using h
      have hcont : Continuous (Valued.v : KInf → WithZero (Multiplicative ℤ)) :=
        Valued.continuous_valuation_of_surjective v_surjective
      have hv' : Tendsto (fun N =>
          Valued.v (PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j)) atTop (𝓝 0) := by
        have h := (hcont.tendsto (0 : KInf)).comp hbj
        simp only [map_zero] at h
        exact h
      have hmem := (WithZeroTopology.hasBasis_nhds_zero
        (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp hv' g hg
      filter_upwards [hmem] with N hN
      simpa using hN
    have hall : ∀ᶠ N in atTop, ∀ j ∈ Finset.range J,
        Valued.v (PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j) < g :=
      (Finset.eventually_all (Finset.range J)).mpr hsingle
    filter_upwards [hall] with N hN
    exact v_sum_lt_of_lt hg fun j hj => hN j hj
  filter_upwards [hhead] with N hNhead
  have hS : Summable (fun j =>
      PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j) :=
    summable_of_coeff_bound hd (fun j => hbound N j)
  have hdec : (∑' j, PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j)
      = (∑ j ∈ Finset.range J,
          PowerSeries.coeff j (f N) * (thetaInf ^ (2 ^ i)) ^ j)
        + (∑' m, PowerSeries.coeff (m + J) (f N) * (thetaInf ^ (2 ^ i)) ^ (m + J)) :=
    (Summable.sum_add_tsum_nat_add J hS).symm
  rw [hdec]
  refine lt_of_le_of_lt (Valuation.map_add Valued.v _ _) (max_lt hNhead ?_)
  -- 尾部一致小于 `g`
  have htailS : Summable (fun m =>
      PowerSeries.coeff (m + J) (f N) * (thetaInf ^ (2 ^ i)) ^ (m + J)) :=
    (summable_nat_add_iff J).mpr hS
  refine v_tsum_lt_of_lt htailS hg (fun m => ?_)
  have hterm : Valued.v (PowerSeries.coeff (m + J) (f N)
      * (thetaInf ^ (2 ^ i)) ^ (m + J))
      ≤ WithZero.exp (C + (((m + J : ℕ)) : ℤ) * ((2 ^ i : ℕ) : ℤ)
          - (2 : ℤ) ^ ((m + J) / d)) := by
    rw [Valuation.map_mul, v_thetaInf_pow_pow]
    calc Valued.v (PowerSeries.coeff (m + J) (f N))
          * WithZero.exp (((m + J : ℕ) : ℤ) * ((2 ^ i : ℕ) : ℤ))
        ≤ WithZero.exp (C - (2 : ℤ) ^ ((m + J) / d))
          * WithZero.exp (((m + J : ℕ) : ℤ) * ((2 ^ i : ℕ) : ℤ)) :=
          mul_le_mul (hbound N (m + J)) le_rfl zero_le zero_le
      _ = WithZero.exp ((C - (2 : ℤ) ^ ((m + J) / d))
            + ((m + J : ℕ) : ℤ) * ((2 ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
      _ = WithZero.exp (C + (((m + J : ℕ)) : ℤ) * ((2 ^ i : ℕ) : ℤ)
            - (2 : ℤ) ^ ((m + J) / d)) := by
          congr 1
          ring
  refine lt_of_le_of_lt hterm (lt_of_le_of_lt ?_ hJ1)
  rw [WithZero.exp_le_exp]
  have ht := hJ0 (m + J) (by omega)
  have hmono : (2 : ℤ) ^ (J / (2 * d)) ≤ (2 : ℤ) ^ ((m + J) / (2 * d)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right (by omega))
  linarith

end Omega
end Positive
end FormalDerivativeSchanuel
