import FormalDerivativeSchanuel.Positive.PellarinFunctionalEquation
import FormalDerivativeSchanuel.Positive.FormalLaurentTwist
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# `t = ∞` 处的 Pellarin 插值函数层

令 `u = t⁻¹`，把外层函数写成 `U((u))`。此时
`θ^{q^j} - t = -u⁻¹ * (1 - θ^{q^j}u)` 的 `u`-adic 阶为 `-1`，
其逆的阶为 `1`。因此第 `i` 个插值项的阶为 `i`，无穷级数在通常的
`u`-adic 拓扑中可和，与在 `t = 0` 处各分母均为单位的情形不同。

本文件只构造真实的形式 Laurent 级数、证明可和性及系数扭转保持赋值；
`θ` 与 `β` 可以属于任意系数域 `U`，不要求其上有拓扑或赋值。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinInfinity

open Filter FormalLaurent
open scoped LaurentSeries WithZeroTopology

variable {U : Type*} [Field U]

/-- 无穷远局部参数 `u = t⁻¹`。 -/
noncomputable def uInf : LaurentSeries U := t U

/-- 常数系数嵌入。 -/
noncomputable def c (x : U) : LaurentSeries U := coeff x

@[simp]
theorem c_zero : c (0 : U) = 0 := coeff_zero

@[simp]
theorem c_one : c (1 : U) = 1 := coeff_one

@[simp]
theorem c_neg_one : c (-1 : U) = -1 := by
  change coeff (-1) = -coeff 1
  exact map_neg HahnSeries.C 1

@[simp]
theorem c_add (x y : U) : c (x + y) = c x + c y := coeff_add x y

@[simp]
theorem c_mul (x y : U) : c (x * y) = c x * c y := coeff_mul x y

@[simp]
theorem c_pow (x : U) (n : ℕ) : c (x ^ n) = c x ^ n := coeff_pow x n

@[simp]
theorem c_inv (x : U) : c x⁻¹ = (c x)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    simp
  · apply mul_left_cancel₀ (show c x ≠ 0 from HahnSeries.C_ne_zero hx)
    rw [← c_mul, mul_inv_cancel₀ hx, c_one, mul_inv_cancel₀ (HahnSeries.C_ne_zero hx)]

theorem c_ne_zero {x : U} (hx : x ≠ 0) : c x ≠ 0 := HahnSeries.C_ne_zero hx

/-- 非零 Laurent 级数的赋值由其最低非零系数的次数给出。 -/
theorem v_eq_exp_neg_order {x : LaurentSeries U} (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (-x.order) := by
  let o := x.order
  have hle : Valued.v x ≤ WithZero.exp (-o) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order hn
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v x = WithZero.exp m :=
    ⟨WithZero.log (Valued.v x), (WithZero.exp_log
      ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  refine le_antisymm hle ?_
  by_contra hnot
  have hlt : Valued.v x < WithZero.exp (-o) := lt_of_not_ge hnot
  rw [hm, WithZero.exp_lt_exp] at hlt
  have hmle : m ≤ -(o + 1) := by omega
  have hle' : Valued.v x ≤ WithZero.exp (-(o + 1)) := by
    rw [hm]
    exact WithZero.exp_le_exp.mpr hmle
  have hzero := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero U).mp hle' o (by omega)
  exact (x.coeff_order_eq_zero.not.mpr hx) hzero

/-- `u` 的赋值为 `exp(-1)`。 -/
theorem v_uInf : Valued.v (uInf : LaurentSeries U) = WithZero.exp (-1 : ℤ) := by
  exact LaurentSeries.valuation_single_zpow U 1

/-- 非零常数的赋值为 `1`。 -/
theorem v_c {x : U} (hx : x ≠ 0) : Valued.v (c x) = 1 := by
  rw [v_eq_exp_neg_order (c_ne_zero hx)]
  have horder : (c x).order = 0 := by
    change (HahnSeries.C x).order = 0
    exact HahnSeries.order_C
  rw [horder, neg_zero, WithZero.exp_zero]

/-- `u^i` 的赋值为 `exp(-i)`。 -/
theorem v_uInf_pow (i : ℕ) :
    Valued.v ((uInf : LaurentSeries U) ^ i) = WithZero.exp (-(i : ℤ)) := by
  rw [map_pow, v_uInf, ← WithZero.exp_nsmul, nsmul_eq_mul]
  congr 1
  ring

/-- `θ^{q^j} - t` 在 `u=t⁻¹` 展开中的反向因子：
`1 - θ^{q^j}u` 是常数项为 `1` 的可逆幂级数。 -/
noncomputable def poleUnit (q : ℕ) (θ : U) (j : ℕ) : LaurentSeries U :=
  1 - c (θ ^ (q ^ (j + 1))) * uInf

theorem poleUnit_constantCoeff (q : ℕ) (θ : U) (j : ℕ) :
    (poleUnit q θ j).coeff 0 = 1 := by
  simp only [poleUnit, HahnSeries.coeff_sub, HahnSeries.coeff_one]
  have hzero : (c (θ ^ (q ^ (j + 1))) * (uInf : LaurentSeries U)).coeff 0 = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a = 0
    · subst a
      have hb : b = 0 := by omega
      subst b
      simp [uInf, t, HahnSeries.coeff_single_of_ne (by norm_num : (0 : ℤ) ≠ 1)]
    · have hca : (c (θ ^ (q ^ (j + 1)))).coeff a = 0 := by
        change (coeff (θ ^ (q ^ (j + 1)))).coeff a = 0
        rw [coeff_apply, if_neg ha]
      rw [hca, zero_mul]
  rw [hzero, sub_zero]
  simp

theorem poleUnit_ne_zero (q : ℕ) (θ : U) (j : ℕ) : poleUnit q θ j ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : LaurentSeries U => x.coeff 0) h
  rw [poleUnit_constantCoeff] at h0
  simp at h0

theorem v_poleUnit (q : ℕ) (θ : U) (j : ℕ) : Valued.v (poleUnit q θ j) = 1 := by
  have hsmall : Valued.v (c (θ ^ (q ^ (j + 1))) * (uInf : LaurentSeries U)) < 1 := by
    rw [map_mul, v_uInf, show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from
      WithZero.exp_zero.symm]
    by_cases hθ : θ ^ (q ^ (j + 1)) = 0
    · rw [hθ, c_zero, Valuation.map_zero, zero_mul]
      exact zero_lt_one
    · rw [v_c hθ, one_mul]
      exact WithZero.exp_lt_exp.mpr (by norm_num)
  exact Valuation.map_one_sub_of_lt Valued.v hsmall

/-- `θ^{q^{j+1}} - u⁻¹` 的赋值为 `exp 1`。 -/
theorem v_poleFactor (q : ℕ) (θ : U) (j : ℕ) :
    Valued.v (c (θ ^ (q ^ (j + 1))) - (uInf : LaurentSeries U)⁻¹) = WithZero.exp 1 := by
  have hu : (uInf : LaurentSeries U)⁻¹ ≠ 0 := inv_ne_zero (by
    intro h
    have hv := congrArg Valued.v h
    rw [v_uInf, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv)
  have hv : Valued.v (uInf : LaurentSeries U)⁻¹ = WithZero.exp 1 := by
    rw [map_inv₀, v_uInf, ← WithZero.exp_neg]
    congr 1
  have hsmall : Valued.v (c (θ ^ (q ^ (j + 1)))) <
      Valued.v (uInf : LaurentSeries U)⁻¹ := by
    by_cases hθ : θ ^ (q ^ (j + 1)) = 0
    · rw [hθ, c_zero, Valuation.map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm (by rw [hv]; exact WithZero.exp_ne_zero))
    · rw [v_c hθ, hv]
      exact (show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from
        WithZero.exp_zero.symm) ▸ WithZero.exp_lt_exp.mpr (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_right Valued.v hsmall, hv]

theorem poleFactor_ne_zero (q : ℕ) (θ : U) (j : ℕ) :
    c (θ ^ (q ^ (j + 1))) - (uInf : LaurentSeries U)⁻¹ ≠ 0 := by
  intro h
  have hv := congrArg Valued.v h
  rw [v_poleFactor, Valuation.map_zero] at hv
  exact WithZero.exp_ne_zero hv

/-- 第 `i` 个分母 `∏_{j<i}(θ^{q^{j+1}}-t)` 的无穷远展开。 -/
noncomputable def denomInf (q : ℕ) (θ : U) : ℕ → LaurentSeries U
  | 0 => 1
  | i + 1 => denomInf q θ i * (c (θ ^ (q ^ (i + 1))) - (uInf : LaurentSeries U)⁻¹)

theorem denomInf_zero (q : ℕ) (θ : U) : denomInf q θ 0 = 1 := rfl

theorem denomInf_succ (q : ℕ) (θ : U) (i : ℕ) :
    denomInf q θ (i + 1) = denomInf q θ i *
      (c (θ ^ (q ^ (i + 1))) - (uInf : LaurentSeries U)⁻¹) := rfl

theorem denomInf_ne_zero (q : ℕ) (θ : U) (i : ℕ) : denomInf q θ i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih =>
      rw [denomInf_succ]
      exact mul_ne_zero ih (poleFactor_ne_zero q θ i)

/-- 分母的赋值为 `exp i`；因此其逆的赋值为 `exp(-i)`。 -/
theorem v_denomInf (q : ℕ) (θ : U) (i : ℕ) :
    Valued.v (denomInf q θ i) = WithZero.exp (i : ℤ) := by
  induction i with
  | zero => simp [denomInf_zero, WithZero.exp_zero]
  | succ i ih =>
      rw [denomInf_succ, map_mul, ih, v_poleFactor, ← WithZero.exp_add]
      congr 1

theorem v_denomInf_inv (q : ℕ) (θ : U) (i : ℕ) :
    Valued.v (denomInf q θ i)⁻¹ = WithZero.exp (-(i : ℤ)) := by
  rw [map_inv₀, v_denomInf, ← WithZero.exp_neg]

/-- 第 `i` 个插值项 `(-1)^i β^{q^i}/D_i`。 -/
noncomputable def termInf (q : ℕ) (θ β : U) (i : ℕ) : LaurentSeries U :=
  c ((-1 : U) ^ i * β ^ (q ^ i)) * (denomInf q θ i)⁻¹

/-- 第 `i` 项的赋值至多为 `exp(-i)`；`β=0` 时项为零。 -/
theorem v_termInf_le (q : ℕ) (θ β : U) (i : ℕ) :
    Valued.v (termInf q θ β i) ≤ WithZero.exp (-(i : ℤ)) := by
  rw [termInf, map_mul, v_denomInf_inv]
  by_cases hβ : β = 0
  · subst β
    by_cases hqi : q ^ i = 0
    · simp only [hqi, pow_zero, mul_one]
      have hsign : (-1 : U) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [v_c hsign]
      exact le_of_eq (one_mul _)
    · have hzero : (0 : U) ^ q ^ i = 0 := zero_pow hqi
      rw [hzero, mul_zero, c_zero, Valuation.map_zero, zero_mul]
      exact zero_le
  · have hpow : β ^ q ^ i ≠ 0 := pow_ne_zero _ hβ
    have hsign : (-1 : U) ^ i * β ^ q ^ i ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hpow
    rw [v_c hsign]
    exact le_of_eq (one_mul _)

/-- 插值项趋于零。 -/
theorem tendsto_termInf_zero (q : ℕ) (θ β : U) :
    Tendsto (termInf q θ β) atTop (nhds 0) := by
  rw [(Valued.hasBasis_nhds_zero (LaurentSeries U) _).tendsto_right_iff]
  intro γ _
  let γ₀ := γ.1
  let γΔ := MonoidWithZeroHom.ValueGroup₀.embedding γ₀
  have hγne : γΔ ≠ 0 := MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ
  obtain ⟨K, hK⟩ : ∃ K : ℤ, WithZero.exp K = γΔ := ⟨WithZero.log γΔ, WithZero.exp_log hγne⟩
  have hev : ∀ᶠ i : ℕ in atTop, -(i : ℤ) < K := by
    refine eventually_atTop.mpr ⟨(-K).toNat + 1, fun i hi => ?_⟩
    have hi' : ((-K).toNat : ℤ) + 1 ≤ (i : ℤ) := by exact_mod_cast hi
    have hKle : -K ≤ ((-K).toNat : ℤ) := by
      by_cases h : 0 ≤ -K
      · rw [Int.toNat_of_nonneg h]
      · exact le_trans (by omega) (Int.natCast_nonneg _)
    omega
  filter_upwards [hev] with i hi
  change Valued.v.restrict (termInf q θ β i) < γ
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt (v_termInf_le q θ β i) (by
    change WithZero.exp (-(i : ℤ)) < γΔ
    rw [← hK]
    exact WithZero.exp_lt_exp.mpr hi)

/-- **无穷远插值级数可和**。 -/
theorem summable_termInf (q : ℕ) (θ β : U) : Summable (termInf q θ β) := by
  letI : NonarchimedeanRing (LaurentSeries U) :=
    (Valued.v : Valuation (LaurentSeries U) _).subgroups_basis.nonarchimedean
  have h := tendsto_termInf_zero q θ β
  have hs := NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero (termInf q θ β)
  rw [Nat.cofinite_eq_atTop] at hs
  exact hs.mpr h

/-- 系数扭转保持常数嵌入。 -/
@[simp]
theorem twistMap_c (σ : U ≃+* U) (x : U) : twistMap σ (c x) = c (σ x) :=
  twistMap_coeff σ x

/-- 系数扭转保持 `u`。 -/
@[simp]
theorem twistMap_uInf (σ : U ≃+* U) : twistMap σ (uInf : LaurentSeries U) = uInf :=
  twistMap_t σ

/-- 系数扭转保持 Laurent 级数的最低次数。 -/
theorem order_twistMap (σ : U ≃+* U) (x : LaurentSeries U) :
    (twistMap σ x).order = x.order := by
  by_cases hx : x = 0
  · subst x
    simp
  · have hσx : twistMap σ x ≠ 0 := by
      intro h
      exact hx ((twistEquiv σ).injective (by simpa using h))
    have hle₁ : x.order ≤ (twistMap σ x).order :=
      (HahnSeries.le_order_iff_forall hσx).mpr fun n hn => by
        rw [twistMap_apply, HahnSeries.coeff_eq_zero_of_lt_order hn, map_zero]
    have hle₂ : (twistMap σ x).order ≤ x.order :=
      (HahnSeries.le_order_iff_forall hx).mpr fun n hn => by
        have hzero : σ (x.coeff n) = 0 := by
          rw [← twistMap_apply]
          exact HahnSeries.coeff_eq_zero_of_lt_order hn
        apply σ.injective
        exact hzero.trans (map_zero σ).symm
    exact le_antisymm hle₂ hle₁

/-- 系数扭转保持非零常数的 `u`-adic 赋值。 -/
theorem v_twistMap (σ : U ≃+* U) (x : LaurentSeries U) :
    Valued.v (twistMap σ x) = Valued.v x := by
  by_cases hx : x = 0
  · subst x
    simp
  · have hσx : twistMap σ x ≠ 0 := by
      intro h
      exact hx ((twistEquiv σ).injective (by simpa using h))
    rw [v_eq_exp_neg_order hσx, v_eq_exp_neg_order hx, order_twistMap]

/-- 保持赋值的系数扭转在 `u`-adic 拓扑中连续。 -/
theorem continuous_twistMap (σ : U ≃+* U) : Continuous (twistMap σ) := by
  have hzero : Tendsto (twistMap σ) (nhds 0) (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero (LaurentSeries U) _).tendsto_right_iff]
    intro γ _
    have hmem : {x : LaurentSeries U | Valued.v.restrict x < γ.1} ∈ nhds (0 : LaurentSeries U) :=
      (Valued.hasBasis_nhds_zero (LaurentSeries U) _).mem_of_mem (by trivial : True)
    filter_upwards [hmem] with x hx
    change Valued.v.restrict (twistMap σ x) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
    rw [show Valued.v (twistMap σ x) = Valued.v x from v_twistMap σ x]
    exact hx
  exact continuous_of_continuousAt_zero (twistMap σ) (by simpa [ContinuousAt] using hzero)

/-- 完整的无穷远 Pellarin 插值函数 `ℒ_β(u)`。 -/
noncomputable def pellarinLInf (q : ℕ) (θ β : U) : LaurentSeries U :=
  ∑' i, termInf q θ β i

/-- 无穷远分母与通用有限差分理论中的分母一致，其中外层变量 `t=u⁻¹`。 -/
theorem denomInf_eq_denom (q : ℕ) (θ : U) (i : ℕ) :
    denomInf q θ i = PellarinDiff.denom q (c θ) (uInf : LaurentSeries U)⁻¹ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [denomInf_succ, PellarinDiff.denom_succ, ih]
      congr 2
      exact c_pow θ _

/-- 无穷远项与通用 `PellarinDiff.term` 一致。 -/
theorem termInf_eq_term (q : ℕ) (θ β : U) (i : ℕ) :
    termInf q θ β i = PellarinDiff.term q (c θ) (uInf : LaurentSeries U)⁻¹ (c β) i := by
  rw [termInf, PellarinDiff.term, denomInf_eq_denom]
  congr 2
  change c ((-1 : U) ^ i * β ^ q ^ i) =
    (-1 : LaurentSeries U) ^ i * c β ^ q ^ i
  rw [← c_neg_one, ← c_pow, ← c_pow, ← c_mul]

/-- 无穷远插值级数就是通用项的 `tsum`。 -/
theorem pellarinLInf_eq_tsum (q : ℕ) (θ β : U) :
    pellarinLInf q θ β = ∑' i, PellarinDiff.term q (c θ) (uInf : LaurentSeries U)⁻¹ (c β) i := by
  unfold pellarinLInf
  exact tsum_congr (termInf_eq_term q θ β)

/-- 对任意 `θ`，`u⁻¹` 都不等于 `θ^{q^{j+1}}`：前者有极点而后者是常数。 -/
theorem pole_ne_uInv (q : ℕ) (θ : U) (j : ℕ) :
    c (θ ^ (q ^ (j + 1))) ≠ (uInf : LaurentSeries U)⁻¹ := by
  intro h
  by_cases hθ : θ ^ (q ^ (j + 1)) = 0
  · have hu0 : (uInf : LaurentSeries U)⁻¹ = 0 := by
      rw [← h, hθ, c_zero]
    have hu : (uInf : LaurentSeries U) ≠ 0 := by
      intro hzero
      have hv := congrArg Valued.v hzero
      rw [v_uInf, Valuation.map_zero] at hv
      exact WithZero.exp_ne_zero hv
    exact inv_ne_zero hu hu0
  · have hv := congrArg Valued.v h
    rw [v_c hθ, map_inv₀, v_uInf, ← WithZero.exp_neg] at hv
    have h01 : (0 : ℤ) = 1 := WithZero.exp_inj.mp (WithZero.exp_zero.trans hv)
    norm_num at h01

/-- `u⁻¹ - θ ≠ 0`。 -/
theorem uInv_sub_c_ne_zero (θ : U) : (uInf : LaurentSeries U)⁻¹ - c θ ≠ 0 := by
  intro h
  have h' : c θ = (uInf : LaurentSeries U)⁻¹ := by
    exact sub_eq_zero.mp h |>.symm
  exact pole_ne_uInv 1 θ 0 (by simpa using h')

/-- **真实无穷 Pellarin 函数的 Kubota 方程**：
`(t-θ)σ(ℒ_β)=(t-θ)σ(β)+ℒ_β`，其中 `t=u⁻¹`，`σ` 只扭转系数。 -/
theorem mul_sub_twist_pellarinLInf
    (q : ℕ) (σ : U ≃+* U) (θ β : U)
    (hθroot : σ (θ ^ q) = θ) (hβroot : σ (β ^ q) = β) :
    let t : LaurentSeries U := (uInf : LaurentSeries U)⁻¹
    (t - c θ) * twistMap σ (pellarinLInf q θ β) =
      (t - c θ) * c (σ β) + pellarinLInf q θ β := by
  let t : LaurentSeries U := (uInf : LaurentSeries U)⁻¹
  have hpole : ∀ j : ℕ, c θ ^ (q ^ (j + 1)) ≠ t := by
    intro j
    rw [← c_pow]
    exact pole_ne_uInv q θ j
  have htθ : t - c θ ≠ 0 := uInv_sub_c_ne_zero θ
  have hsum : Summable (PellarinDiff.term q (c θ) t (c β)) := by
    have h := summable_termInf q θ β
    have heq : termInf q θ β = fun i =>
        PellarinDiff.term q (c θ) t (c β) i := funext (termInf_eq_term q θ β)
    rw [heq] at h
    exact h
  have hαt : twistMap σ t = t := by
    rw [map_inv₀, twistMap_uInf]
  have hθc : twistMap σ (c θ ^ q) = c θ := by
    rw [← c_pow, twistMap_c, hθroot]
  have hβc : twistMap σ (c β ^ q) = c β := by
    rw [← c_pow, twistMap_c, hβroot]
  have hmain := PellarinDiff.mul_sub_alpha_tsum_of_roots q (twistEquiv σ)
    (c θ) t (c β) hθc hβc hαt hpole htθ (continuous_twistMap σ) hsum
  rw [← pellarinLInf_eq_tsum] at hmain
  simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, twistEquiv_apply,
    twistMap_c] using hmain

end PellarinInfinity
end Positive
end FormalDerivativeSchanuel
