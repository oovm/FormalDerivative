import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# `n = 2` 第三块：范数与检测乘积的整数行（B3-3）

替代正规射影模型的第一题：对每个非零整数对 `(a, b)`，构造一条整数行
`v_w`，使得 `a v_w(y₁) + b v_w(y₂) ≠ 0`。

在有限可分扩张 `E / k(T)`（`T` 对 `k` 超越）上定义

```
v_w(z) = ord_{T=0}(N_{E/k(T)} z),
```

其中 `ord_{T=0}` 是 `k(T) ≅ RatFunc k` 上 `X` 进赋值取对数后的整数阶。
范数对乘法可加、`ord_{T=0}` 对乘法可加，因此 `v_w` 对乘法可加。
取 `T = y₁^a y₂^b` 时，`N(T) = T^m`（`m = [E : k(T)]`），于是

```
a v_w(y₁) + b v_w(y₂) = v_w(T) = m ≠ 0.
```

本文件在 `RatFunc k` 模型上完成这一构造与计数。把具体的 `E/C` 化成
`RatFunc k`（超越基 + `algEquivOfTranscendental`）是应用侧的接线；
留数/迹那一半（B3-4）见后续模块。
-/

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxN2Norm

open Polynomial
open scoped WithZero

variable (k : Type*) [Field k]

/-! ## `T = 0` 处的整数阶 -/

/-- `X` 进赋值取对数后取负，得到 `T = 0` 处的整数阶（`ord₀ X = 1`）。 -/
noncomputable def ordZero (f : RatFunc k) : ℤ :=
  - WithZero.log ((Polynomial.idealX k).valuation (RatFunc k) f)

/-- 整数阶对乘法可加。 -/
theorem ordZero_mul {f g : RatFunc k} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordZero k (f * g) = ordZero k f + ordZero k g := by
  unfold ordZero
  rw [map_mul]
  have hf' : ((Polynomial.idealX k).valuation (RatFunc k)) f ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hf
  have hg' : ((Polynomial.idealX k).valuation (RatFunc k)) g ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hg
  rw [WithZero.log_mul hf' hg', neg_add]

/-- `ord₀ 1 = 0`。 -/
theorem ordZero_one : ordZero k (1 : RatFunc k) = 0 := by
  unfold ordZero
  rw [map_one, WithZero.log_one, neg_zero]

/-- `ord₀ X = 1`。 -/
theorem ordZero_X : ordZero k (RatFunc.X (K := k)) = 1 := by
  unfold ordZero
  rw [valuation_X_eq_neg_one, WithZero.log_exp, neg_neg]

/-- 非零常数项的整数阶为零。 -/
theorem ordZero_C {c : k} (hc : c ≠ 0) : ordZero k (RatFunc.C c) = 0 := by
  unfold ordZero
  have hnot : (Polynomial.C c) ∉ (Polynomial.idealX k).asIdeal := by
    rw [Polynomial.idealX_span]
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_C_zero] at hmem
    exact hc hmem
  have hval : ((Polynomial.idealX k).valuation (RatFunc k)) (RatFunc.C c) = 1 := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem
      (v := Polynomial.idealX k) (K := RatFunc k)).mpr hnot
  rw [hval, WithZero.log_one, neg_zero]

/-- `ord₀ (X ^ n) = n`。 -/
theorem ordZero_X_pow (n : ℕ) :
    ordZero k ((RatFunc.X (K := k)) ^ n) = (n : ℤ) := by
  induction n with
  | zero => simpa using ordZero_one k
  | succ n ih =>
      rw [pow_succ, ordZero_mul k (pow_ne_zero n RatFunc.X_ne_zero) RatFunc.X_ne_zero,
        ih, ordZero_X k]
      push_cast
      ring

/-! ## 范数给出的整数行 -/

variable {k}

variable {E : Type*} [Field E] [Algebra (RatFunc k) E]
  [FiniteDimensional (RatFunc k) E]

/-- 范数复合 `T = 0` 处整数阶：`v_w(z) = ord₀ (N z)`。 -/
noncomputable def normOrder (z : E) : ℤ :=
  ordZero k (Algebra.norm (RatFunc k) z)

/-- `v_w` 对乘法可加。 -/
theorem normOrder_mul {z w : E} (hz : z ≠ 0) (hw : w ≠ 0) :
    normOrder (k := k) (z * w) = normOrder (k := k) z + normOrder (k := k) w := by
  unfold normOrder
  rw [map_mul]
  exact ordZero_mul k (Algebra.norm_ne_zero_iff.mpr hz) (Algebra.norm_ne_zero_iff.mpr hw)

/-- `v_w 1 = 0`。 -/
theorem normOrder_one : normOrder (k := k) (1 : E) = 0 := by
  unfold normOrder
  rw [map_one]
  simpa using ordZero_C k (one_ne_zero : (1 : k) ≠ 0)

/-- `v_w (z ^ n) = n · v_w z`。 -/
theorem normOrder_pow {z : E} (hz : z ≠ 0) (n : ℕ) :
    normOrder (k := k) (z ^ n) = (n : ℤ) * normOrder (k := k) z := by
  induction n with
  | zero => simp [normOrder_one]
  | succ n ih =>
      rw [pow_succ, normOrder_mul (pow_ne_zero n hz) hz, ih]
      push_cast
      ring

/-- `v_w (z⁻¹) = -v_w z`。 -/
theorem normOrder_inv {z : E} (hz : z ≠ 0) :
    normOrder (k := k) z⁻¹ = -normOrder (k := k) z := by
  have h := normOrder_mul (k := k) (z := z⁻¹) (w := z) (inv_ne_zero hz) hz
  rw [inv_mul_cancel₀ hz, normOrder_one] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

/-- `v_w (z ^ n) = n · v_w z`，整数指数版本。 -/
theorem normOrder_zpow {z : E} (hz : z ≠ 0) (n : ℤ) :
    normOrder (k := k) (z ^ n) = n * normOrder (k := k) z := by
  induction n using Int.induction_on with
  | zero => simp [normOrder_one]
  | succ n ih =>
      rw [zpow_add_one₀ hz (↑n), normOrder_mul (zpow_ne_zero n hz) hz, ih]
      ring
  | pred n ih =>
      rw [zpow_sub_one₀ hz (-↑n), normOrder_mul (zpow_ne_zero (-↑n) hz) (inv_ne_zero hz),
        ih, normOrder_inv hz]
      ring

/-- `v_w (algebraMap X) = [E : k(T)]`：这就是 `N(T) = T^m` 的整数阶。 -/
theorem normOrder_algebraMap_X :
    normOrder (k := k) (algebraMap (RatFunc k) E (RatFunc.X (K := k))) =
      (Module.finrank (RatFunc k) E : ℤ) := by
  unfold normOrder
  rw [Algebra.norm_algebraMap, ordZero_X_pow]

/-- **检测引理（B3-3）**：若 `T = y₁^a y₂^b` 是 `E/k(T)` 的生成元 `T` 的表示，
则整数行 `v_w = ord₀ ∘ N` 满足 `a v_w(y₁) + b v_w(y₂) = [E : k(T)] ≠ 0`。 -/
theorem row_detects_product
    {y₁ y₂ : E} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (a b : ℤ)
    (hT : algebraMap (RatFunc k) E (RatFunc.X (K := k)) = y₁ ^ a * y₂ ^ b) :
    a * normOrder (k := k) y₁ + b * normOrder (k := k) y₂ =
        (Module.finrank (RatFunc k) E : ℤ) ∧
      (Module.finrank (RatFunc k) E : ℤ) ≠ 0 := by
  constructor
  · calc a * normOrder (k := k) y₁ + b * normOrder (k := k) y₂
        = normOrder (k := k) (y₁ ^ a) + normOrder (k := k) (y₂ ^ b) := by
          rw [normOrder_zpow hy₁, normOrder_zpow hy₂]
      _ = normOrder (k := k) (y₁ ^ a * y₂ ^ b) := by
          rw [normOrder_mul (zpow_ne_zero a hy₁) (zpow_ne_zero b hy₂)]
      _ = normOrder (k := k) (algebraMap (RatFunc k) E (RatFunc.X (K := k))) := by
          rw [hT]
      _ = (Module.finrank (RatFunc k) E : ℤ) := normOrder_algebraMap_X
  · exact_mod_cast (Module.finrank_pos (R := RatFunc k) (M := E)).ne'

end AxN2Norm

end FormalDerivativeSchanuel
