import FormalDerivativeSchanuel.AxN2Norm
import FormalDerivativeSchanuel.RatFuncDerivation

/-!
# `k(T)` 上零点阶的整数幂与单位分解

留数消去所需的第一个代数事实：`RatFunc` 上 `ord₀` 是整数赋值。
本文件把 [AxN2Norm.ordZero](./AxN2Norm.lean) 从自然数次幂推广到整数次幂，
并给出任意非零有理函数的单位分解

```
R = X ^ ord₀ R · u,     ord₀ u = 0.
```

`u` 是零点处的单位；下一步用它证明 `u′ / u` 在零点正则，
从而 `R′` 在零点不会出现一阶极点（留数为零的唯一障碍）。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxResidueOrder

open Polynomial
open AxN2Norm
open RatFuncDeriv

variable {k : Type*} [Field k]

/-- `ord₀` 在逆处取负。 -/
theorem ordZero_inv {f : RatFunc k} (hf : f ≠ 0) :
    ordZero k f⁻¹ = -ordZero k f := by
  have h := ordZero_mul k (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, ordZero_one] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

/-- `ord₀ (X ^ n) = n`，整数指数版本。 -/
theorem ordZero_X_zpow (n : ℤ) :
    ordZero k ((RatFunc.X (K := k)) ^ n) = n := by
  induction n using Int.induction_on with
  | zero => simpa using ordZero_one k
  | succ n ih =>
      rw [zpow_add_one₀ RatFunc.X_ne_zero (n : ℤ), ordZero_mul k
        (zpow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih, ordZero_X]
  | pred n ih =>
      rw [zpow_sub_one₀ RatFunc.X_ne_zero (-(n : ℤ)), ordZero_mul k
        (zpow_ne_zero _ RatFunc.X_ne_zero) (inv_ne_zero RatFunc.X_ne_zero),
        ih, ordZero_inv RatFunc.X_ne_zero, ordZero_X]
      ring

/-- **单位分解**：任意非零有理函数写成 `X ^ ord₀ R` 乘一个零点处的单位。 -/
theorem exists_unit_factor {R : RatFunc k} (hR : R ≠ 0) :
    ∃ u : RatFunc k,
      R = (RatFunc.X (K := k)) ^ ordZero k R * u ∧ ordZero k u = 0 := by
  refine ⟨R * ((RatFunc.X (K := k)) ^ ordZero k R)⁻¹, by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ RatFunc.X_ne_zero), mul_one], ?_⟩
  rw [ordZero_mul k hR (inv_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero)),
    ordZero_inv (zpow_ne_zero _ RatFunc.X_ne_zero), ordZero_X_zpow]
  ring

/-- 单位的逆也是单位。 -/
theorem ordZero_inv_eq_zero {u : RatFunc k} (hu : u ≠ 0) (h : ordZero k u = 0) :
    ordZero k u⁻¹ = 0 := by
  rw [ordZero_inv hu, h, neg_zero]

/-! ## 正则性：`X` 进赋值 `≤ 1` -/

/-- 赋值不超过 `1` 时有非负零点阶。 -/
theorem ordZero_nonneg_of_valuation_le_one {f : RatFunc k}
    (h : (Polynomial.idealX k).valuation (RatFunc k) f ≤ 1) : 0 ≤ ordZero k f := by
  unfold ordZero
  rw [neg_nonneg]
  by_cases hv : (Polynomial.idealX k).valuation (RatFunc k) f = 0
  · rw [hv, WithZero.log_zero]
  · have h1 : WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) f) ≤
        WithZero.log (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.log_le_log hv one_ne_zero]
      exact h
    simpa using h1

/-- 非负零点阶给出赋值不超过 `1`。 -/
theorem valuation_le_one_of_ordZero_nonneg {f : RatFunc k} (h : 0 ≤ ordZero k f) :
    (Polynomial.idealX k).valuation (RatFunc k) f ≤ 1 := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
    exact zero_le_one' _
  · have hv : (Polynomial.idealX k).valuation (RatFunc k) f ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hf
    have hlog : WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) f) ≤ 0 := by
      simpa [ordZero] using h
    have h2 := WithZero.exp_le_exp.mpr hlog
    rwa [WithZero.exp_log hv, WithZero.exp_zero] at h2

/-- **分母在 `0` 非零 ⇒ 正则**：若 `B(0) ≠ 0`，则 `A/B` 的零点阶非负。 -/
theorem ordZero_mk_nonneg {A B : k[X]} (hB : B.eval 0 ≠ 0) :
    0 ≤ ordZero k (RatFunc.mk A B) := by
  have hB0 : B ≠ 0 := fun h => hB (by rw [h]; simp)
  refine ordZero_nonneg_of_valuation_le_one ?_
  rw [Polynomial.valuation_of_mk k A B]
  have hBval : (Polynomial.idealX k).intValuation B = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff (v := Polynomial.idealX k)]
    rw [Polynomial.idealX_span, Ideal.mem_span_singleton]
    intro hdvd
    rw [Polynomial.X_dvd_iff] at hdvd
    rw [Polynomial.coeff_zero_eq_eval_zero] at hdvd
    exact hB hdvd
  rw [hBval, div_one]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one (Polynomial.idealX k) A

/-- **单位分母非零时导数正则**：`B(0) ≠ 0` ⇒ `ord₀((A/B)′) ≥ 0`。 -/
theorem ordZero_deriv_mk_nonneg {A B : k[X]} (hB : B.eval 0 ≠ 0) :
    0 ≤ ordZero k (ratFuncDerivation (RatFunc.mk A B)) := by
  have hB0 : B ≠ 0 := fun h => hB (by rw [h]; simp)
  have hB2 : (B ^ 2).eval 0 ≠ 0 := by
    simp [Polynomial.eval_pow, hB]
  change 0 ≤ ordZero k (ratFuncDerivFun (RatFunc.mk A B))
  rw [ratFuncDerivFun_mk A B hB0]
  exact ordZero_mk_nonneg hB2

/-- **正则表示**：零点阶非负的有理函数可写成 `A/B`，且 `B(0) ≠ 0`。 -/
theorem exists_mk_denom_eval_ne_zero {u : RatFunc k} (_hu : u ≠ 0)
    (h0 : 0 ≤ ordZero k u) :
    ∃ A B : k[X], B.eval 0 ≠ 0 ∧ u = RatFunc.mk A B := by
  refine ⟨u.num, u.denom, ?_, ?_⟩
  · intro hB0
    have hX : Polynomial.X ∣ u.denom := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hB0
    have hBmem : u.denom ∈ (Polynomial.idealX k).asIdeal := by
      rw [Polynomial.idealX_span, Ideal.mem_span_singleton]
      exact hX
    have hBlt : (Polynomial.idealX k).intValuation u.denom < 1 :=
      (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem
        (Polynomial.idealX k) u.denom).mpr hBmem
    have hu_eq : u = RatFunc.mk u.num u.denom := by
      rw [RatFunc.mk_eq_mk' u.num (RatFunc.denom_ne_zero u), IsFractionRing.mk'_eq_div]
      exact (RatFunc.num_div_denom u).symm
    have hv : (Polynomial.idealX k).valuation (RatFunc k) u ≤ 1 :=
      valuation_le_one_of_ordZero_nonneg h0
    rw [hu_eq, Polynomial.valuation_of_mk k] at hv
    have hden_pos : 0 < (Polynomial.idealX k).intValuation u.denom := by
      rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg
        (Polynomial.idealX k) (RatFunc.denom_ne_zero u)]
      exact WithZero.zero_lt_coe _
    have hnum : (Polynomial.idealX k).intValuation u.num ≤
        (Polynomial.idealX k).intValuation u.denom :=
      (div_le_one₀ hden_pos).mp hv
    have hnum_lt : (Polynomial.idealX k).intValuation u.num < 1 := lt_of_le_of_lt hnum hBlt
    have hnum_mem : u.num ∈ (Polynomial.idealX k).asIdeal :=
      (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem
        (Polynomial.idealX k) u.num).mp hnum_lt
    have hXnum : Polynomial.X ∣ u.num := by
      rw [Polynomial.idealX_span, Ideal.mem_span_singleton] at hnum_mem
      exact hnum_mem
    obtain ⟨r, s, hrs⟩ := RatFunc.isCoprime_num_denom u
    have hX1 : Polynomial.X ∣ (1 : k[X]) := by
      rw [← hrs]
      exact dvd_add (hXnum.mul_left r) (hX.mul_left s)
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_one hX1)
  · rw [RatFunc.mk_eq_mk' u.num (RatFunc.denom_ne_zero u), IsFractionRing.mk'_eq_div]
    exact (RatFunc.num_div_denom u).symm

/-- 加法不会把零点阶降到两项最小值以下。 -/
theorem ordZero_add_ge_min {f g : RatFunc k} (hfg : f + g ≠ 0) :
    min (ordZero k f) (ordZero k g) ≤ ordZero k (f + g) := by
  by_cases hf : f = 0
  · rw [hf, zero_add]
    exact min_le_right _ _
  by_cases hg : g = 0
  · rw [hg, add_zero]
    exact min_le_left _ _
  have hvf : (Polynomial.idealX k).valuation (RatFunc k) f ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hf
  have hvg : (Polynomial.idealX k).valuation (RatFunc k) g ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hg
  have hvs : (Polynomial.idealX k).valuation (RatFunc k) (f + g) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hfg
  have hmax : max ((Polynomial.idealX k).valuation (RatFunc k) f)
      ((Polynomial.idealX k).valuation (RatFunc k) g) ≠ 0 := by
    have hpos : (0 : WithZero (Multiplicative ℤ)) <
        max ((Polynomial.idealX k).valuation (RatFunc k) f)
          ((Polynomial.idealX k).valuation (RatFunc k) g) :=
      lt_of_lt_of_le (lt_of_le_of_ne (zero_le) (Ne.symm hvf)) (le_max_left _ _)
    exact ne_of_gt hpos
  have hle : (Polynomial.idealX k).valuation (RatFunc k) (f + g) ≤
      max ((Polynomial.idealX k).valuation (RatFunc k) f)
        ((Polynomial.idealX k).valuation (RatFunc k) g) :=
    Valuation.map_add_le_max' _ f g
  have hlog : WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) (f + g)) ≤
      max (WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) f))
        (WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) g)) := by
    have h1 : WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) (f + g)) ≤
        WithZero.log (max ((Polynomial.idealX k).valuation (RatFunc k) f)
          ((Polynomial.idealX k).valuation (RatFunc k) g)) := by
      rw [WithZero.log_le_log hvs hmax]
      exact hle
    rcases le_total ((Polynomial.idealX k).valuation (RatFunc k) f)
        ((Polynomial.idealX k).valuation (RatFunc k) g) with h | h
    · have h' : WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) f) ≤
          WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) g) :=
        (WithZero.log_le_log hvf hvg).mpr h
      rw [max_eq_right h] at h1
      rw [max_eq_right h']
      exact h1
    · have h' : WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) g) ≤
          WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) f) :=
        (WithZero.log_le_log hvg hvf).mpr h
      rw [max_eq_left h] at h1
      rw [max_eq_left h']
      exact h1
  unfold ordZero
  rcases le_total (((Polynomial.idealX k).valuation (RatFunc k) f).log)
      (((Polynomial.idealX k).valuation (RatFunc k) g).log) with h | h
  · have hlog' : ((Polynomial.idealX k).valuation (RatFunc k) (f + g)).log ≤
        ((Polynomial.idealX k).valuation (RatFunc k) g).log := by
      rw [← max_eq_right h]
      exact hlog
    rw [min_eq_right (neg_le_neg h)]
    exact neg_le_neg hlog'
  · have hlog' : ((Polynomial.idealX k).valuation (RatFunc k) (f + g)).log ≤
        ((Polynomial.idealX k).valuation (RatFunc k) f).log := by
      rw [← max_eq_left h]
      exact hlog
    rw [min_eq_left (neg_le_neg h)]
    exact neg_le_neg hlog'

/-- 非零常数倍不改变零点阶。 -/
theorem ordZero_smul_const {c : k} (hc : c ≠ 0) (u : RatFunc k) :
    ordZero k (c • u) = ordZero k u := by
  by_cases hu : u = 0
  · simp [hu]
  · have hC : RatFunc.C c ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
    rw [Algebra.smul_def, RatFunc.algebraMap_eq_C,
      ordZero_mul k hC hu, ordZero_C k hc, zero_add]

/-- **单位导数正则**：`ord₀ u = 0` ⇒ `ord₀(u′) ≥ 0`。 -/
theorem ordZero_deriv_nonneg_of_unit {u : RatFunc k} (hu : u ≠ 0)
    (h0 : ordZero k u = 0) :
    0 ≤ ordZero k (ratFuncDerivation u) := by
  obtain ⟨A, B, hB, hAB⟩ := exists_mk_denom_eval_ne_zero hu (le_of_eq h0.symm)
  rw [hAB]
  exact ordZero_deriv_mk_nonneg hB

/-- 逆的求导：`D(x⁻¹) = -x⁻² · D x`。 -/
theorem ratFuncDerivation_inv {x : RatFunc k} (hx : x ≠ 0) :
    ratFuncDerivation x⁻¹ = -(x⁻¹ * x⁻¹ * ratFuncDerivation x) := by
  have h1 : x * ratFuncDerivation x⁻¹ = -(x⁻¹ * ratFuncDerivation x) := by
    have h := Derivation.leibniz (ratFuncDerivation (K := k)) x x⁻¹
    have h0 : ratFuncDerivation (1 : RatFunc k) = 0 := by
      simpa using Derivation.map_algebraMap (ratFuncDerivation (K := k)) (1 : k)
    rw [mul_inv_cancel₀ hx] at h
    rw [h0, smul_eq_mul, smul_eq_mul] at h
    exact eq_neg_iff_add_eq_zero.mpr h.symm
  rw [show ratFuncDerivation x⁻¹ = x⁻¹ * (x * ratFuncDerivation x⁻¹) by
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]]
  rw [h1]
  ring

/-- `D(Xⁿ) = n · Xⁿ⁻¹`，自然数幂。 -/
theorem ratFuncDerivation_X_pow (n : ℕ) :
    ratFuncDerivation (RatFunc.X (K := k) ^ n) =
      (n : ℕ) • RatFunc.X (K := k) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => simpa using ratFuncDerivation_X (K := k)
      | succ m =>
          rw [pow_succ, Derivation.leibniz, ih, ratFuncDerivation_X (K := k)]
          simp only [smul_eq_mul]
          have e1 : m + 1 - 1 = m := by omega
          have e2 : m + 1 + 1 - 1 = m + 1 := by omega
          rw [e1, e2, nsmul_eq_mul, nsmul_eq_mul]
          rw [pow_succ (RatFunc.X (K := k)) m]
          push_cast
          ring

/-- Euler 导子作用于 `Xˢ`：`X · D(Xˢ) = s · Xˢ`（`s : ℤ`）。 -/
theorem ratFuncDerivation_X_zpow_mul (s : ℤ) :
    RatFunc.X (K := k) * ratFuncDerivation (RatFunc.X (K := k) ^ s) =
      s • RatFunc.X (K := k) ^ s := by
  have hX : (RatFunc.X (K := k)) ≠ 0 := RatFunc.X_ne_zero
  induction s using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [zpow_add_one₀ hX (n : ℤ), Derivation.leibniz, ratFuncDerivation_X (K := k)]
      simp only [smul_eq_mul, mul_one]
      rw [zsmul_eq_mul]
      have ih' : RatFunc.X (K := k) *
          ratFuncDerivation ((RatFunc.X (K := k)) ^ (n : ℤ)) =
          ((n : ℤ) : RatFunc k) * (RatFunc.X (K := k)) ^ (n : ℤ) := by
        rw [ih, zsmul_eq_mul]
      calc RatFunc.X (K := k) * (RatFunc.X (K := k) ^ (n : ℤ) +
            RatFunc.X (K := k) * ratFuncDerivation ((RatFunc.X (K := k)) ^ (n : ℤ)))
          = RatFunc.X (K := k) * RatFunc.X (K := k) ^ (n : ℤ) +
            RatFunc.X (K := k) * (RatFunc.X (K := k) *
              ratFuncDerivation ((RatFunc.X (K := k)) ^ (n : ℤ))) := by ring
        _ = RatFunc.X (K := k) * RatFunc.X (K := k) ^ (n : ℤ) +
            RatFunc.X (K := k) * (((n : ℤ) : RatFunc k) *
              RatFunc.X (K := k) ^ (n : ℤ)) := by rw [ih']
        _ = (((n : ℤ) + 1 : ℤ) : RatFunc k) *
            (RatFunc.X (K := k) ^ (n : ℤ) * RatFunc.X (K := k)) := by
          push_cast
          ring
  | pred n ih =>
      rw [zpow_sub_one₀ hX (-(n : ℤ)), Derivation.leibniz,
        ratFuncDerivation_inv hX, ratFuncDerivation_X (K := k)]
      simp only [smul_eq_mul, mul_one]
      rw [zsmul_eq_mul]
      have ih' : RatFunc.X (K := k) *
          ratFuncDerivation ((RatFunc.X (K := k)) ^ (-(n : ℤ))) =
          ((-(n : ℤ)) : RatFunc k) * (RatFunc.X (K := k)) ^ (-(n : ℤ)) := by
        rw [ih, zsmul_eq_mul]
        push_cast
        ring
      have hD : ratFuncDerivation ((RatFunc.X (K := k)) ^ (-(n : ℤ))) =
          ((-(n : ℤ)) : RatFunc k) * (RatFunc.X (K := k)) ^ (-(n : ℤ) - 1) := by
        have h2 : (RatFunc.X (K := k)) ^ (-(n : ℤ)) * (RatFunc.X (K := k))⁻¹ =
            (RatFunc.X (K := k)) ^ (-(n : ℤ) - 1) :=
          (zpow_sub_one₀ hX (-(n : ℤ))).symm
        calc ratFuncDerivation ((RatFunc.X (K := k)) ^ (-(n : ℤ)))
            = (RatFunc.X (K := k) *
                ratFuncDerivation ((RatFunc.X (K := k)) ^ (-(n : ℤ)))) *
                (RatFunc.X (K := k))⁻¹ := by
              field_simp
          _ = (((-(n : ℤ)) : RatFunc k) * (RatFunc.X (K := k)) ^ (-(n : ℤ))) *
                (RatFunc.X (K := k))⁻¹ := by rw [ih']
          _ = ((-(n : ℤ)) : RatFunc k) *
                ((RatFunc.X (K := k)) ^ (-(n : ℤ)) *
                  (RatFunc.X (K := k))⁻¹) := by ring
          _ = ((-(n : ℤ)) : RatFunc k) *
                (RatFunc.X (K := k)) ^ (-(n : ℤ) - 1) := by rw [h2]
      rw [hD, zpow_sub_one₀ hX (-(n : ℤ))]
      push_cast
      field_simp
      ring

/-- 单位的对数导数正则。 -/
theorem ordZero_deriv_div_unit {u : RatFunc k} (hu : u ≠ 0) (h0 : ordZero k u = 0) :
    0 ≤ ordZero k (ratFuncDerivation u / u) := by
  by_cases hDu : ratFuncDerivation u = 0
  · simp [hDu, ordZero]
  · rw [div_eq_mul_inv, ordZero_mul k hDu (inv_ne_zero hu), ordZero_inv hu, h0,
      neg_zero, add_zero]
    exact ordZero_deriv_nonneg_of_unit hu h0

/-- **单位分解的 Euler 读数**：`X · H′/H = ord₀ H + r`，其中 `ord₀ r ≥ 1`。 -/
theorem euler_decomp (H : RatFunc k) (hH : H ≠ 0) :
    ∃ r : RatFunc k, (r = 0 ∨ 1 ≤ ordZero k r) ∧
      RatFunc.X (K := k) * (ratFuncDerivation H / H) =
        ((ordZero k H : ℤ) : RatFunc k) + r := by
  obtain ⟨u, hHm, hu0⟩ := exists_unit_factor hH
  have hu : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hHm
    exact hH hHm
  have hX : (RatFunc.X (K := k)) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨RatFunc.X (K := k) * (ratFuncDerivation u / u), ?_, ?_⟩
  · by_cases hz : ratFuncDerivation u / u = 0
    · left; rw [hz, mul_zero]
    · right
      rw [ordZero_mul k hX hz, ordZero_X]
      have hreg := ordZero_deriv_div_unit hu hu0
      omega
  · rw [hHm]
    have hDm : ratFuncDerivation ((RatFunc.X (K := k)) ^ ordZero k H) =
        ((ordZero k H : ℤ) : RatFunc k) * (RatFunc.X (K := k)) ^ (ordZero k H - 1) := by
      have h := ratFuncDerivation_X_zpow_mul (k := k) (ordZero k H)
      rw [zsmul_eq_mul] at h
      calc ratFuncDerivation ((RatFunc.X (K := k)) ^ ordZero k H)
          = (RatFunc.X (K := k) * ratFuncDerivation ((RatFunc.X (K := k)) ^ ordZero k H)) *
              (RatFunc.X (K := k))⁻¹ := by field_simp
        _ = (((ordZero k H : ℤ) : RatFunc k) * (RatFunc.X (K := k)) ^ ordZero k H) *
              (RatFunc.X (K := k))⁻¹ := by rw [h]
        _ = ((ordZero k H : ℤ) : RatFunc k) *
              ((RatFunc.X (K := k)) ^ ordZero k H * (RatFunc.X (K := k))⁻¹) := by ring
        _ = ((ordZero k H : ℤ) : RatFunc k) *
              (RatFunc.X (K := k)) ^ (ordZero k H - 1) := by
            rw [(zpow_sub_one₀ hX (ordZero k H)).symm]
    rw [Derivation.leibniz, hDm]
    simp only [smul_eq_mul]
    have hord : ordZero k ((RatFunc.X (K := k)) ^ ordZero k H * u) = ordZero k H := by
      rw [ordZero_mul k (zpow_ne_zero _ hX) hu, ordZero_X_zpow, hu0, add_zero]
    rw [hord]
    field_simp
    have hpow : (RatFunc.X (K := k)) * (RatFunc.X (K := k)) ^ (ordZero k H - 1) =
        (RatFunc.X (K := k)) ^ ordZero k H := by
      rw [zpow_sub_one₀ hX (ordZero k H)]
      field_simp
    rw [mul_add]
    have hstep : (RatFunc.X (K := k)) *
        (u * ((ordZero k H : ℤ) : RatFunc k) * (RatFunc.X (K := k)) ^ (ordZero k H - 1)) =
        (RatFunc.X (K := k)) ^ ordZero k H * (u * ((ordZero k H : ℤ) : RatFunc k)) := by
      calc (RatFunc.X (K := k)) *
            (u * ((ordZero k H : ℤ) : RatFunc k) * (RatFunc.X (K := k)) ^ (ordZero k H - 1))
          = ((RatFunc.X (K := k)) * (RatFunc.X (K := k)) ^ (ordZero k H - 1)) *
            (u * ((ordZero k H : ℤ) : RatFunc k)) := by ring
        _ = (RatFunc.X (K := k)) ^ ordZero k H *
            (u * ((ordZero k H : ℤ) : RatFunc k)) := by rw [hpow]
    rw [hstep]
    ring

/-- `0` 的零点阶为 `0`。 -/
theorem ordZero_zero : ordZero k (0 : RatFunc k) = 0 := by
  simp [ordZero]

/-- 两项之和：若两项均为零或阶不小于 `1`，则和也为零或阶不小于 `1`。 -/
theorem ordZero_add_ge_one {x y : RatFunc k}
    (hx : x = 0 ∨ 1 ≤ ordZero k x) (hy : y = 0 ∨ 1 ≤ ordZero k y) :
    x + y = 0 ∨ 1 ≤ ordZero k (x + y) := by
  rcases hx with h | h <;> rcases hy with h2 | h2
  · left; rw [h, h2, add_zero]
  · right; rw [h, zero_add]; exact h2
  · right; rw [h2, add_zero]; exact h
  · by_cases hz : x + y = 0
    · exact Or.inl hz
    · exact Or.inr (by
        have hmin := ordZero_add_ge_min (f := x) (g := y) hz
        omega)

/-- 有限和：若各加项为零或阶不小于 `1`，则和也为零或阶不小于 `1`。 -/
theorem ordZero_finset_sum_ge_one {α : Type*} (s : Finset α) (f : α → RatFunc k)
    (hf : ∀ i ∈ s, f i = 0 ∨ 1 ≤ ordZero k (f i)) :
    s.sum f = 0 ∨ 1 ≤ ordZero k (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ordZero_add_ge_one (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end AxResidueOrder

end FormalDerivativeSchanuel
