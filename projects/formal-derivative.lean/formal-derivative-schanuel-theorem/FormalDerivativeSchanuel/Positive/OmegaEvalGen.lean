import FormalDerivativeSchanuel.Positive.OmegaPolyEvalGen

/-!
# 一般有限域上的求值连续性（25 号 · 「验收按所有 q」）

对 `f_N ∈ k∞[[t]]`，若 `v(coeff_j f_N) ≤ exp(C − q^{⌊j/d⌋})` 且每个
`coeff_j f_N → 0`，则 `Σ_j coeff_j(f_N)·c^j → 0`（`c = θ^{q^i}`，`i ≥ 1`）。

配套引理：`v` 满射 ⇒ `v` 连续；`exp(C + j·q^i − q^{⌊j/d⌋}) → 0`；
尾部一致界 `C − q^{⌊j/d⌋} + j·q^i ≤ C − q^{⌊j/(2d)⌋}`（`j` 充分大）。

这是 q=2 版 `Positive.OmegaEval` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## `v` 的满射性与连续性 -/

/-- `k∞ = F((u))` 的赋值是满射。 -/
theorem v_surjectiveG :
    Function.Surjective (Valued.v : LaurentSeries F → WithZero (Multiplicative ℤ)) := by
  intro g
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, g = (WithZero.exp k : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
    refine ⟨HahnSeries.single (-k) (1 : F), ?_⟩
    rw [LaurentSeries.valuation_single_zpow, hk]
    congr 1
    ring

/-- `v` 连续。 -/
theorem continuous_valuationG :
    Continuous (Valued.v : LaurentSeries F → WithZero (Multiplicative ℤ)) :=
  Valued.continuous_valuation_of_surjective (v_surjectiveG F)

/-! ## 严格赋值界 -/

/-- 有限和的严格赋值界。 -/
theorem v_sum_lt_of_ltG {ι : Type*} {s : Finset ι} {u : ι → LaurentSeries F}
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
theorem v_lt_of_tendstoG {a : LaurentSeries F} {f : ℕ → LaurentSeries F}
    {B : WithZero (Multiplicative ℤ)} (h : Tendsto f atTop (𝓝 a))
    (hB : B ≠ 0) (hf : ∀ N, Valued.v (f N) < B) : Valued.v a < B := by
  by_cases ha : Valued.v a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hB
  · have hconst : {y : LaurentSeries F | Valued.v y = Valued.v a} ∈ 𝓝 a :=
      Valued.locally_const ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually hconst)
    rw [← hN N le_rfl]
    exact hf N

/-- `tsum` 的严格赋值界。 -/
theorem v_tsum_lt_of_ltG {u : ℕ → LaurentSeries F} (hu : Summable u)
    {B : WithZero (Multiplicative ℤ)} (hB : B ≠ 0) (h : ∀ n, Valued.v (u n) < B) :
    Valued.v (∑' n, u n) < B :=
  v_lt_of_tendstoG F hu.hasSum.tendsto_sum_nat hB
    (fun N => v_sum_lt_of_ltG F hB (fun n _ => h n))

/-! ## 指数界 -/

/-- **指数界**：`exp(C + j·q^i − q^{⌊j/d⌋}) → 0`（`d ≥ 1`）。 -/
theorem tendsto_exp_coeff_bound_q (C : ℤ) (d i : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun j : ℕ =>
      WithZero.exp (C + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
        - ((Fintype.card F : ℕ) : ℤ) ^ (j / d))) atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  -- `q^i ≤ 2^{i·q}`，再用基 2 的支配引理
  have h2A : Fintype.card F ^ i ≤ 2 ^ (i * Fintype.card F) := by
    have h1 : (2 : ℕ) ^ Fintype.card F ≥ Fintype.card F := by
      have := Nat.lt_two_pow_self (n := Fintype.card F)
      omega
    calc Fintype.card F ^ i ≤ ((2 : ℕ) ^ Fintype.card F) ^ i :=
          pow_le_pow_left₀ (by positivity) h1 i
      _ = 2 ^ (i * Fintype.card F) := by rw [← pow_mul]; ring_nf
  have hev := Omega.eventually_pow_div_dominates d (i * Fintype.card F) hd (C - K + 1)
  filter_upwards [hev] with j hj
  rw [hK, Set.mem_Iio, WithZero.exp_lt_exp]
  -- hj : j·2^{i·q} + (C−K+1) ≤ 2^{⌊j/d⌋}
  have hcast : ((Fintype.card F ^ i : ℕ) : ℤ) ≤ ((2 ^ (i * Fintype.card F) : ℕ) : ℤ) := by
    exact_mod_cast h2A
  have hj' : (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
      ≤ (j : ℤ) * ((2 ^ (i * Fintype.card F) : ℕ) : ℤ) := by
    refine mul_le_mul_of_nonneg_left hcast (by positivity)
  have hpow2 : (2 : ℤ) ^ (j / d) ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j / d) := by
    have h2q : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
      exact_mod_cast two_le_card F
    exact pow_le_pow_left₀ (by norm_num) h2q (j / d)
  linarith

/-- **系数界下的可和性**：`v(g_j) ≤ exp(C − q^{⌊j/d⌋})` ⇒ `Σ_j g_j c^j` 可和。 -/
theorem summable_of_coeff_bound_q {g : ℕ → LaurentSeries F} {C : ℤ} {d i : ℕ}
    (hd : 1 ≤ d)
    (h : ∀ j, Valued.v (g j)
      ≤ WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ (j / d))) :
    Summable (fun j => g j * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g0 hg0
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_coeff_bound_q F C d i hd) g0 hg0
  filter_upwards [hlim] with j hj
  refine lt_of_le_of_lt ?_ (Set.mem_Iio.mp hj)
  rw [Valuation.map_mul, v_thetaG_pow_pow']
  calc Valued.v (g j) * WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ))
      ≤ WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ (j / d))
        * WithZero.exp ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) :=
        mul_le_mul (h j) le_rfl zero_le zero_le
    _ = WithZero.exp ((C - ((Fintype.card F : ℕ) : ℤ) ^ (j / d))
          + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
    _ = WithZero.exp (C + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
          - ((Fintype.card F : ℕ) : ℤ) ^ (j / d)) := by
        congr 1
        ring

/-- **尾部一致界**：存在 `J0`，使 `j ≥ J0` 时
`C − q^{⌊j/d⌋} + j·q^i ≤ C − q^{⌊j/(2d)⌋}`。 -/
theorem exists_tail_coeff_bound_q (C : ℤ) (d i : ℕ) (hd : 1 ≤ d) :
    ∃ J0, ∀ j ≥ J0,
      C - ((Fintype.card F : ℕ) : ℤ) ^ (j / d)
          + (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
        ≤ C - ((Fintype.card F : ℕ) : ℤ) ^ (j / (2 * d)) := by
  -- `j·q^{i+1} ≤ q^{⌊j/(2d)⌋}` 最终成立（用基 2 支配）
  have h2A : Fintype.card F ^ (i + 1) ≤ 2 ^ ((i + 1) * Fintype.card F) := by
    have h1 : (2 : ℕ) ^ Fintype.card F ≥ Fintype.card F := by
      have := Nat.lt_two_pow_self (n := Fintype.card F)
      omega
    calc Fintype.card F ^ (i + 1) ≤ ((2 : ℕ) ^ Fintype.card F) ^ (i + 1) :=
          pow_le_pow_left₀ (by positivity) h1 (i + 1)
      _ = 2 ^ ((i + 1) * Fintype.card F) := by rw [← pow_mul]; ring_nf
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp
    (Omega.eventually_pow_div_dominates (2 * d) ((i + 1) * Fintype.card F)
      (by omega) 0)
  refine ⟨max J0 (2 * (2 * d)), fun j hj => ?_⟩
  have hj0 : J0 ≤ j := le_trans (le_max_left _ _) hj
  have hj1 : 2 * (2 * d) ≤ j := le_trans (le_max_right _ _) hj
  set q : ℕ := j / (2 * d) with hq
  set m : ℤ := ((Fintype.card F : ℕ) : ℤ) ^ q with hm
  -- `j·q^{i+1} ≤ m`
  have hp : (j : ℤ) * ((Fintype.card F ^ (i + 1) : ℕ) : ℤ) ≤ m := by
    have h2j : (j : ℤ) * ((2 ^ ((i + 1) * Fintype.card F) : ℕ) : ℤ) ≤ (2 : ℤ) ^ (j / (2 * d)) := by
      simpa [Nat.div_one] using hJ0 j hj0
    have hcast : ((Fintype.card F ^ (i + 1) : ℕ) : ℤ)
        ≤ ((2 ^ ((i + 1) * Fintype.card F) : ℕ) : ℤ) := by
      exact_mod_cast h2A
    have hle : (j : ℤ) * ((Fintype.card F ^ (i + 1) : ℕ) : ℤ)
        ≤ (j : ℤ) * ((2 ^ ((i + 1) * Fintype.card F) : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    have h2m : (2 : ℤ) ^ (j / (2 * d)) ≤ m := by
      have h2q : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by exact_mod_cast two_le_card F
      exact pow_le_pow_left₀ (by norm_num) h2q (j / (2 * d))
    linarith
  -- `q·(j·q^i) = j·q^{i+1} ≤ m`
  have hp' : ((Fintype.card F : ℕ) : ℤ) * ((j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) ≤ m := by
    have hcast : ((Fintype.card F : ℕ) : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
        = ((Fintype.card F ^ (i + 1) : ℕ) : ℤ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [← mul_assoc, mul_comm ((Fintype.card F : ℕ) : ℤ) (j : ℤ), mul_assoc, hcast]
    exact hp
  -- `m² ≤ q^{⌊j/d⌋}`
  have hq1 : 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)]
    omega
  have hm2 : (2 : ℤ) ≤ m := by
    have h2q : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by exact_mod_cast two_le_card F
    have hq1z : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
      have h := two_le_card F
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h)
    have hq2 : ((Fintype.card F : ℕ) : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) ^ q := by
      calc ((Fintype.card F : ℕ) : ℤ) = ((Fintype.card F : ℕ) : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ ((Fintype.card F : ℕ) : ℤ) ^ q := pow_le_pow_right₀ hq1z (by omega)
    calc (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := h2q
      _ ≤ ((Fintype.card F : ℕ) : ℤ) ^ q := hq2
      _ = m := by rw [hm]
  have hpow2 : m * m ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j / d) := by
    have hdm : 2 * q ≤ j / d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
      have h := Nat.div_mul_le_self j (2 * d)
      calc 2 * q * d = q * (2 * d) := by rw [hq]; ring
        _ ≤ j := h
    have hQ1 : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
      have h := two_le_card F
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h)
    calc m * m = ((Fintype.card F : ℕ) : ℤ) ^ q * ((Fintype.card F : ℕ) : ℤ) ^ q := by rw [hm]
      _ = ((Fintype.card F : ℕ) : ℤ) ^ (q + q) := (pow_add _ _ _).symm
      _ = ((Fintype.card F : ℕ) : ℤ) ^ (2 * q) := by
          congr 1
          omega
      _ ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j / d) := pow_le_pow_right₀ hQ1 hdm
  -- `j·q^i + m ≤ q^{⌊j/d⌋}`
  have hq2z : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by exact_mod_cast two_le_card F
  have hjqi : (0 : ℤ) ≤ (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ) := by positivity
  have hkey : (j : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ) + m
      ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j / d) := by
    nlinarith [hp', hm2, hpow2, hq2z, hjqi]
  linarith

/-- **求值连续性**：一致系数界 + 系数逐点趋于零 ⇒ 零点处求值趋于零。 -/
theorem tendsto_eval_zero_of_coeff_bound_q
    {f : ℕ → PowerSeries (LaurentSeries F)} {C : ℤ} {d i : ℕ} (hd : 1 ≤ d)
    (hbound : ∀ N j, Valued.v (PowerSeries.coeff j (f N))
      ≤ WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ (j / d)))
    (hconv : ∀ j, Tendsto (fun N => PowerSeries.coeff j (f N)) atTop (𝓝 0)) :
    Tendsto (fun N => ∑' j, PowerSeries.coeff j (f N)
      * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) atTop (𝓝 0) := by
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  -- 尾部界随 `J` 趋于零
  have htail_lim : Tendsto (fun J : ℕ =>
      WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ (J / (2 * d))))
      atTop (𝓝 0) := by
    rw [(WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro g0 hg0
    obtain ⟨K, hK⟩ : ∃ K : ℤ, g0 = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log g0, (WithZero.exp_log hg0).symm⟩
    have hev := Omega.eventually_pow_div_dominates (2 * d) 0 (by omega) (C - K + 1)
    filter_upwards [hev] with J hJ
    rw [hK, Set.mem_Iio, WithZero.exp_lt_exp]
    have hone : ((2 ^ 0 : ℕ) : ℤ) = 1 := by norm_num
    rw [hone, mul_one] at hJ
    have hpow2 : (2 : ℤ) ^ (J / (2 * d)) ≤ ((Fintype.card F : ℕ) : ℤ) ^ (J / (2 * d)) := by
      have h2q : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by exact_mod_cast two_le_card F
      exact pow_le_pow_left₀ (by norm_num) h2q (J / (2 * d))
    linarith
  obtain ⟨J0, hJ0⟩ := exists_tail_coeff_bound_q F C d i hd
  have hevJ : ∀ᶠ J : ℕ in atTop,
      WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ (J / (2 * d))) < g :=
    (WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp htail_lim g hg
  obtain ⟨J, hJall⟩ := Filter.eventually_atTop.mp
    (hevJ.and (Filter.eventually_atTop.mpr ⟨J0, fun J hJ => hJ⟩))
  have hJ1 : WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ (J / (2 * d))) < g :=
    (hJall J le_rfl).1
  have hJ2 : J0 ≤ J := (hJall J le_rfl).2
  -- 头部（固定 `J` 项）最终小于 `g`
  have hhead : ∀ᶠ N in atTop,
      Valued.v (∑ j ∈ Finset.range J,
        PowerSeries.coeff j (f N) * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) < g := by
    have hsingle : ∀ j ∈ Finset.range J, ∀ᶠ N in atTop,
        Valued.v (PowerSeries.coeff j (f N)
          * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) < g := by
      intro j _
      have hbj : Tendsto (fun N =>
          PowerSeries.coeff j (f N) * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
          atTop (𝓝 0) := by
        have h := (hconv j).mul_const (((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
        simpa using h
      have hv' : Tendsto (fun N =>
          Valued.v (PowerSeries.coeff j (f N)
            * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)) atTop (𝓝 0) := by
        have h := (continuous_valuationG F).tendsto (0 : LaurentSeries F) |>.comp hbj
        simp only [map_zero] at h
        exact h
      have hmem := (WithZeroTopology.hasBasis_nhds_zero
        (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp hv' g hg
      filter_upwards [hmem] with N hN
      simpa using hN
    have hall : ∀ᶠ N in atTop, ∀ j ∈ Finset.range J,
        Valued.v (PowerSeries.coeff j (f N)
          * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) < g :=
      (Finset.eventually_all (Finset.range J)).mpr hsingle
    filter_upwards [hall] with N hN
    exact v_sum_lt_of_ltG F hg fun j hj => hN j hj
  filter_upwards [hhead] with N hNhead
  have hS : Summable (fun j =>
      PowerSeries.coeff j (f N) * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j) :=
    summable_of_coeff_bound_q F hd (fun j => hbound N j)
  have hdec : (∑' j, PowerSeries.coeff j (f N) * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
      = (∑ j ∈ Finset.range J,
          PowerSeries.coeff j (f N) * ((thetaG F) ^ (Fintype.card F ^ i)) ^ j)
        + (∑' m, PowerSeries.coeff (m + J) (f N)
            * ((thetaG F) ^ (Fintype.card F ^ i)) ^ (m + J)) :=
    (Summable.sum_add_tsum_nat_add J hS).symm
  rw [hdec]
  refine lt_of_le_of_lt (Valuation.map_add Valued.v _ _) (max_lt hNhead ?_)
  have htailS : Summable (fun m =>
      PowerSeries.coeff (m + J) (f N)
        * ((thetaG F) ^ (Fintype.card F ^ i)) ^ (m + J)) :=
    (summable_nat_add_iff J).mpr hS
  refine v_tsum_lt_of_ltG F htailS hg (fun m => ?_)
  have hterm : Valued.v (PowerSeries.coeff (m + J) (f N)
      * ((thetaG F) ^ (Fintype.card F ^ i)) ^ (m + J))
      ≤ WithZero.exp (C + (((m + J : ℕ)) : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
          - ((Fintype.card F : ℕ) : ℤ) ^ ((m + J) / d)) := by
    rw [Valuation.map_mul, v_thetaG_pow_pow']
    calc Valued.v (PowerSeries.coeff (m + J) (f N))
          * WithZero.exp (((m + J : ℕ) : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ))
        ≤ WithZero.exp (C - ((Fintype.card F : ℕ) : ℤ) ^ ((m + J) / d))
          * WithZero.exp (((m + J : ℕ) : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) :=
          mul_le_mul (hbound N (m + J)) le_rfl zero_le zero_le
      _ = WithZero.exp ((C - ((Fintype.card F : ℕ) : ℤ) ^ ((m + J) / d))
            + ((m + J : ℕ) : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
      _ = WithZero.exp (C + (((m + J : ℕ)) : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
            - ((Fintype.card F : ℕ) : ℤ) ^ ((m + J) / d)) := by
          congr 1
          ring
  refine lt_of_le_of_lt hterm (lt_of_le_of_lt ?_ hJ1)
  rw [WithZero.exp_le_exp]
  have ht := hJ0 (m + J) (by omega)
  have hmono : ((Fintype.card F : ℕ) : ℤ) ^ (J / (2 * d))
      ≤ ((Fintype.card F : ℕ) : ℤ) ^ ((m + J) / (2 * d)) :=
    pow_le_pow_right₀ (by
      have h := two_le_card F
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h))
      (Nat.div_le_div_right (by omega))
  linarith

end OmegaGen
end Positive
end FormalDerivativeSchanuel
