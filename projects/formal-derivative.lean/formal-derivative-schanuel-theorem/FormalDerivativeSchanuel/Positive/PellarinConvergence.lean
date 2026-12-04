import FormalDerivativeSchanuel.Positive.CarlitzThetaNonzero
import FormalDerivativeSchanuel.Positive.CarlitzInterpolation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pellarin 插值项的赋值与收敛

在 `k∞ = F((u))` 上，固定 `t` 并设 `v(t) = exp r`。当 `r < q^(j+1)` 时，
`v(θ^(q^(j+1))-t)=exp(q^(j+1))`。若 `v(β)=exp b`，第 `i` 项的阶为
`b*q^i - ∑_{j=1}^i q^j`。只要 `b < q/(q-1)`，它趋于 `-∞`，故插值项趋于零，
非阿基米德级数可和。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open scoped WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 一般 `t` 的插值分母 `D_i(t)=∏_{j=1}^i(θ^{q^j}-t)`。 -/
noncomputable def interpolationDenomAt (t : LaurentSeries F) : ℕ → LaurentSeries F
  | 0 => 1
  | i + 1 => interpolationDenomAt t i *
      ((thetaG F) ^ (Fintype.card F ^ (i + 1)) - t)

@[simp]
theorem interpolationDenomAt_zero (t : LaurentSeries F) : interpolationDenomAt F t 0 = 1 := rfl

theorem interpolationDenomAt_succ (t : LaurentSeries F) (i : ℕ) :
    interpolationDenomAt F t (i + 1) = interpolationDenomAt F t i *
      ((thetaG F) ^ (Fintype.card F ^ (i + 1)) - t) := rfl

/-- 赋值不同的减法公式。 -/
theorem valuation_sub_of_distinct {x y : LaurentSeries F}
    (h : Valued.v x ≠ Valued.v y) :
    Valued.v (x - y) = max (Valued.v x) (Valued.v y) := by
  rw [sub_eq_add_neg]
  have hneg : Valued.v x ≠ Valued.v (-y) := by
    rw [Valuation.map_neg]
    exact h
  have hmain := Valuation.map_add_of_distinct_val (v := Valued.v) hneg
  rwa [Valuation.map_neg] at hmain

/-- 每个分母因子的赋值：`v(t) < q^(j+1)` 时高阶 θ 项主导。 -/
theorem v_theta_pow_sub_t_of_lt {t : LaurentSeries F} {r : ℤ}
    (ht : Valued.v t = WithZero.exp r) {j : ℕ}
    (hr : r < (Fintype.card F ^ (j + 1) : ℕ)) :
    Valued.v ((thetaG F) ^ (Fintype.card F ^ (j + 1)) - t) =
      WithZero.exp ((Fintype.card F ^ (j + 1) : ℕ) : ℤ) := by
  have hθ : Valued.v ((thetaG F) ^ (Fintype.card F ^ (j + 1)))
      = WithZero.exp ((Fintype.card F ^ (j + 1) : ℕ) : ℤ) := by
    rw [v_thetaG_pow]
  have hne : Valued.v ((thetaG F) ^ (Fintype.card F ^ (j + 1))) ≠ Valued.v t := by
    rw [hθ, ht]
    exact (WithZero.exp_inj).not.mpr (by exact_mod_cast (ne_of_gt hr))
  rw [valuation_sub_of_distinct F hne, hθ, ht,
    max_eq_left (WithZero.exp_le_exp.mpr hr.le)]

/-- 插值分母 `D_i` 的赋值阶为 `q+...+q^i`。 -/
theorem v_carlitzInterpolationDenomG {t : LaurentSeries F} {r : ℤ}
    (ht : Valued.v t = WithZero.exp r)
    (hr : ∀ j : ℕ, r < (Fintype.card F ^ (j + 1) : ℕ)) (i : ℕ) :
    Valued.v (interpolationDenomAt F t i) =
      WithZero.exp (∑ j ∈ Finset.range i, ((Fintype.card F ^ (j + 1) : ℕ) : ℤ)) := by
  induction i with
  | zero => simp [interpolationDenomAt_zero]
  | succ i ih =>
      rw [interpolationDenomAt_succ, map_mul, ih,
        v_theta_pow_sub_t_of_lt F ht (hr i), ← WithZero.exp_add,
        Finset.sum_range_succ]

/-- 第 `i` 个一般插值项。 -/
noncomputable def interpolationTermAt (t β : LaurentSeries F) (i : ℕ) : LaurentSeries F :=
  (-1 : LaurentSeries F) ^ i * β ^ (Fintype.card F ^ i) *
    (interpolationDenomAt F t i)⁻¹

/-- 几何分母和：`(q-1)(q+...+q^i)=q(q^i-1)`。 -/
theorem card_sub_one_mul_denomSum (i : ℕ) :
    ((Fintype.card F - 1 : ℕ) : ℤ) *
        (∑ j ∈ Finset.range i, ((Fintype.card F ^ (j + 1) : ℕ) : ℤ))
      = ((Fintype.card F : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ) - Fintype.card F) := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hq : 2 ≤ Fintype.card F := two_le_card F
      have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by
        omega
      rw [Finset.sum_range_succ, mul_add, ih, hcast]
      push_cast [pow_succ]
      ring

/-- 插值项的赋值阶。 -/
theorem v_interpolationTermAt {t β : LaurentSeries F} {r b : ℤ}
    (ht : Valued.v t = WithZero.exp r) (hβ : β ≠ 0)
    (hvβ : Valued.v β = WithZero.exp b)
    (hr : ∀ j : ℕ, r < (Fintype.card F ^ (j + 1) : ℕ)) (i : ℕ) :
    Valued.v (interpolationTermAt F t β i)
      = WithZero.exp (b * ((Fintype.card F ^ i : ℕ) : ℤ)
        - ∑ j ∈ Finset.range i, ((Fintype.card F ^ (j + 1) : ℕ) : ℤ)) := by
  have hβpow : β ^ (Fintype.card F ^ i) ≠ 0 := pow_ne_zero _ hβ
  rw [interpolationTermAt, map_mul, map_mul, map_pow, map_pow, map_inv₀,
    Valuation.map_neg, Valuation.map_one, v_carlitzInterpolationDenomG F ht hr i]
  simp only [one_pow, one_mul]
  rw [hvβ, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
  congr 1
  push_cast
  ring

/-- 几何和的主要估计：在 `(q-1)b<q` 时，项的阶最终小于任意整数 `K`。 -/
theorem eventually_interpolationExponent_lt {b K : ℤ}
    (hb : ((Fintype.card F - 1 : ℕ) : ℤ) * b < Fintype.card F) :
    ∀ᶠ i : ℕ in Filter.atTop,
      b * ((Fintype.card F ^ i : ℕ) : ℤ)
        - ∑ j ∈ Finset.range i, ((Fintype.card F ^ (j + 1) : ℕ) : ℤ) < K := by
  have hq : 2 ≤ Fintype.card F := two_le_card F
  have hq1 : 0 < ((Fintype.card F - 1 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F - 1)
  have hc : ((Fintype.card F - 1 : ℕ) : ℤ) * b - Fintype.card F ≤ -1 := by linarith
  have hq1lt : (1 : ℤ) < (Fintype.card F : ℤ) := by exact_mod_cast (by omega)
  have hpow : Filter.Tendsto (fun i : ℕ => (Fintype.card F : ℤ) ^ i)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq1lt
  let T : ℤ := Fintype.card F - ((Fintype.card F - 1 : ℕ) : ℤ) * K + 1
  have hev : ∀ᶠ i : ℕ in Filter.atTop, T ≤ (Fintype.card F : ℤ) ^ i :=
    hpow.eventually (Filter.eventually_ge_atTop T)
  filter_upwards [hev] with i hi
  have hi' : T ≤ ((Fintype.card F ^ i : ℕ) : ℤ) := by
    rw [show ((Fintype.card F ^ i : ℕ) : ℤ) = (Fintype.card F : ℤ) ^ i by norm_cast]
    exact hi
  have hgeom := card_sub_one_mul_denomSum F i
  set Q : ℤ := ((Fintype.card F ^ i : ℕ) : ℤ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have htarget : ((Fintype.card F - 1 : ℕ) : ℤ) *
      (b * Q - ∑ j ∈ Finset.range i, ((Fintype.card F ^ (j + 1) : ℕ) : ℤ))
      = (((Fintype.card F - 1 : ℕ) : ℤ) * b - Fintype.card F) * Q
          + Fintype.card F := by
    rw [mul_sub, hgeom]
    ring
  have hcQ : (((Fintype.card F - 1 : ℕ) : ℤ) * b - Fintype.card F) * Q ≤ -Q := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (show ((Fintype.card F - 1 : ℕ) : ℤ) * b - Fintype.card F + 1 ≤ 0 by linarith)
      hQ0]
  nlinarith

/-- 插值项趋于零。 -/
theorem tendsto_interpolationTermAt_zero {t β : LaurentSeries F} {r b : ℤ}
    (ht : Valued.v t = WithZero.exp r) (hβ : β ≠ 0)
    (hvβ : Valued.v β = WithZero.exp b)
    (hr : ∀ j : ℕ, r < (Fintype.card F ^ (j + 1) : ℕ))
    (hb : ((Fintype.card F - 1 : ℕ) : ℤ) * b < Fintype.card F) :
    Filter.Tendsto (fun i => interpolationTermAt F t β i) Filter.atTop (nhds 0) := by
  apply tendsto_zero_of_valuation_tendsto_filter
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = WithZero.exp K :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev := eventually_interpolationExponent_lt F (b := b) (K := K) hb
  filter_upwards [hev] with i hi
  rw [hK, v_interpolationTermAt F ht hβ hvβ hr i]
  exact WithZero.exp_lt_exp.mpr (Set.mem_Iio.mp hi)

/-- **无穷插值级数可和**。 -/
theorem summable_interpolationTermAt {t β : LaurentSeries F} {r b : ℤ}
    (ht : Valued.v t = WithZero.exp r) (hβ : β ≠ 0)
    (hvβ : Valued.v β = WithZero.exp b)
    (hr : ∀ j : ℕ, r < (Fintype.card F ^ (j + 1) : ℕ))
    (hb : ((Fintype.card F - 1 : ℕ) : ℤ) * b < Fintype.card F) :
    Summable (interpolationTermAt F t β) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact tendsto_interpolationTermAt_zero F ht hβ hvβ hr hb

/-! ## 无穷插值及其在 `t = θ` 的对数归一化 -/

/-- 无穷 Pellarin 插值 `β + ∑_{i≥1} (-1)^i β^{q^i}/D_i(t)`。 -/
noncomputable def pellarinLAt (t β : LaurentSeries F) : LaurentSeries F :=
  ∑' i : ℕ, interpolationTermAt F t β i

@[simp]
theorem interpolationTermAt_zero (t β : LaurentSeries F) :
    interpolationTermAt F t β 0 = β := by
  simp [interpolationTermAt, interpolationDenomAt]

/-- 一般分母在 `t=θ` 与既有专用分母一致（仅乘积顺序不同）。 -/
theorem interpolationDenomAt_theta (i : ℕ) :
    interpolationDenomAt F (thetaG F) i = carlitzInterpolationDenomG F i := by
  induction i with
  | zero => simp [interpolationDenomAt_zero]
  | succ i ih =>
      rw [interpolationDenomAt_succ, carlitzInterpolationDenomG_succ, ih]
      ring

/-- 在 `t=θ`，每个插值项等于 `β^{q^i}/L_i`。 -/
theorem interpolationTermAt_theta (β : LaurentSeries F) (i : ℕ) :
    interpolationTermAt F (thetaG F) β i
      = β ^ (Fintype.card F ^ i) * (carlitzLGen F i)⁻¹ := by
  rw [interpolationTermAt, interpolationDenomAt_theta]
  exact pellarinInterpolationTerm_at_theta F β i

/-- **无穷插值在 `t=θ` 就是 Carlitz 对数值** `log_C(β)`。 -/
theorem pellarinLAt_theta (β : LaurentSeries F) :
    pellarinLAt F (thetaG F) β = logCarlitzEval F β := by
  unfold pellarinLAt logCarlitzEval
  exact tsum_congr (interpolationTermAt_theta F β)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
