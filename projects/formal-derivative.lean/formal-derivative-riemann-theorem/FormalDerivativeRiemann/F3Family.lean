import FormalDerivativeRiemann.CubicModulus
import FormalDerivativeRiemann.QuadraticFamily
import FormalDerivativeRiemann.F3Readings

/-!
# `𝔽₃` 上三次模的完整二次特征族

本文件把 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
中“从单例走到整族二次特征”在 `𝔽₃` 上落实为完整枚举。三次 étale 代数在 `𝔽₃` 上
只有三种类型：

* 分裂型 `𝔽₃³`：模 `T³ - T`，已在 `F3Quadratic`/`F3LFunction`/`F3Readings` 完成。
* 一次乘二次型 `𝔽₃ × 𝔽₉`：模 `T³ + T`，本文件 `ModulusB`。
* 不可约三次型 `𝔽₂₇`：模 `T³ + 2T + 1`，本文件 `ModulusC`。

对后两种，余类特征取范数二次特征：

* `chiBZ p = η(p₀) · η((p₀ - p₂)² + p₁²)`（`𝔽₃ × 𝔽₉` 的范数）。
* `chiCZ p = η(det(mulLeft p))`，其中 `mulLeft` 是商环 `𝔽₃[T]/(T³+2T+1)` 的乘法；
  闭式 `normIrr` 是行列式的显式展开。

两者都通过有限枚举证明：余类特征和为零、特征乘法、一次与二次读数、二次项系数为 `3`。
因此 `L(u) = 1 + c₁u + 3u²`，`c₁ ∈ {0,-3}`，满足 `c₁² ≤ 12 = 4·3`；用 `QuadraticFamily`
得到两根的模长与临界线。`𝔽₃` 上不需要 Weil 界，因为一切读数都是有限计算。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-! ## 整数值二次特征 -/

/-- `𝔽₃` 的二次特征，取值在 `ℤ`。 -/
def etaZ (x : ZMod 3) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

/-- `etaZ` 与复值 `eta3` 一致。 -/
theorem eta3_eq_etaZ (x : ZMod 3) : (etaZ x : ℂ) = eta3 x := by
  fin_cases x <;> simp [etaZ, eta3]

/-- `etaZ` 乘法性。 -/
theorem etaZ_mul (x y : ZMod 3) : etaZ (x * y) = etaZ x * etaZ y := by
  fin_cases x <;> fin_cases y <;> decide

/-! ## 次数一、二上的特征和 -/

/-- 一次多项式不被模整除：`X - C t` 的余式就是自身。 -/
theorem modByMonic_linear {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (t : ZMod 3) : ((X - C t : (ZMod 3)[X]) %ₘ M) = X - C t := by
  rw [modByMonic_eq_self_iff hM]
  calc degree (X - C t) ≤ (X - C t).natDegree := degree_le_natDegree
    _ = 1 := by exact_mod_cast natDegree_X_sub_C t
    _ < 3 := by norm_num
    _ = degree M := by
        rw [degree_eq_natDegree hM.ne_zero, hdeg]
        rfl

/-- `X - C t` 的系数向量。 -/
theorem coeffVec_linear (t : ZMod 3) :
    (fun i : Fin 3 => (X - C t : (ZMod 3)[X]).coeff (i : ℕ)) = ![-t, 1, 0] := by
  funext i
  fin_cases i <;> simp [coeff_X]

/-- 二次多项式不被模整除。 -/
theorem modByMonic_monicQuad {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (a₀ a₁ : ZMod 3) :
    (monicQuad a₀ a₁) %ₘ M = monicQuad a₀ a₁ := by
  rw [modByMonic_eq_self_iff hM]
  calc degree (monicQuad a₀ a₁) ≤ (monicQuad a₀ a₁).natDegree := degree_le_natDegree
    _ = 2 := by exact_mod_cast natDegree_monicQuad a₀ a₁
    _ < 3 := by norm_num
    _ = degree M := by
        rw [degree_eq_natDegree hM.ne_zero, hdeg]
        rfl

/-- `monicQuad a₀ a₁` 的系数向量。 -/
theorem coeffVec_monicQuad (a₀ a₁ : ZMod 3) :
    (fun i : Fin 3 => (monicQuad a₀ a₁).coeff (i : ℕ)) = ![a₀, a₁, 1] := by
  funext i
  fin_cases i <;> simp [monicQuad]

/-- 一次素元上的特征和等于系数向量读数。 -/
theorem sum_chi_degree_one {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (χA : (Fin 3 → ZMod 3) → ℂ) :
    ∑ t : ZMod 3, chiOfM M χA (X - C t) = ∑ t : ZMod 3, χA ![-t, 1, 0] := by
  apply Finset.sum_congr rfl
  intro t _
  have h : (fun i : Fin 3 => ((X - C t) %ₘ M).coeff (i : ℕ)) = ![-t, 1, 0] := by
    rw [modByMonic_linear hM hdeg, coeffVec_linear]
  show χA (fun i : Fin 3 => ((X - C t) %ₘ M).coeff (i : ℕ)) = χA ![-t, 1, 0]
  rw [h]

/-- 二次素元上的特征和等于系数向量读数。 -/
theorem sum_chi_degree_two {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (χA : (Fin 3 → ZMod 3) → ℂ) :
    ∑ p : ZMod 3 × ZMod 3, chiOfM M χA (monicQuad p.1 p.2) =
      ∑ p : ZMod 3 × ZMod 3, χA ![p.1, p.2, 1] := by
  apply Finset.sum_congr rfl
  intro p _
  have h : (fun i : Fin 3 => ((monicQuad p.1 p.2) %ₘ M).coeff (i : ℕ)) = ![p.1, p.2, 1] := by
    rw [modByMonic_monicQuad hM hdeg, coeffVec_monicQuad]
  show χA (fun i : Fin 3 => ((monicQuad p.1 p.2) %ₘ M).coeff (i : ℕ)) = χA ![p.1, p.2, 1]
  rw [h]

/-- 常数多项式 `1` 的余式与系数向量。 -/
theorem modByMonic_one_cubic {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3) :
    ((1 : (ZMod 3)[X]) %ₘ M) = 1 := by
  rw [modByMonic_eq_self_iff hM, degree_one, degree_eq_natDegree hM.ne_zero, hdeg]
  norm_num

/-- `1` 的系数向量。 -/
theorem coeffVec_one :
    (fun i : Fin 3 => (1 : (ZMod 3)[X]).coeff (i : ℕ)) = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [coeff_one]

/-! ## 类型二：`𝔽₃[T]/(T³ + T) ≅ 𝔽₃ × 𝔽₉` -/

/-- 模 `T³ + T`。 -/
noncomputable def modulusB : (ZMod 3)[X] :=
  X ^ 3 + X

/-- `T³ + T` 的次数为 `3`。 -/
theorem natDegree_modulusB : modulusB.natDegree = 3 := by
  unfold modulusB
  have h : (X : (ZMod 3)[X]).natDegree < (X ^ 3 : (ZMod 3)[X]).natDegree := by
    simp
  rw [natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]

/-- `T³ + T` 首一。 -/
theorem monic_modulusB : Monic modulusB := by
  show modulusB.coeff modulusB.natDegree = 1
  rw [natDegree_modulusB]
  unfold modulusB
  rw [coeff_add, coeff_X_pow, coeff_X]
  simp

/-- 商环 `𝔽₃[T]/(T³+T)` 的乘法（余式取次数 `< 3`）。 -/
def mulB (a b : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  ![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0 + 2 * (a 1 * b 2 + a 2 * b 1),
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + 2 * (a 2 * b 2)]

/-- `𝔽₃ × 𝔽₉` 情形的余类特征：取值 `x + yT ↦ η(x)η(x² + y²)`。 -/
def chiBZ (p : Fin 3 → ZMod 3) : ℤ :=
  etaZ (p 0) * etaZ ((p 0 - p 2) ^ 2 + (p 1) ^ 2)

/-- 余类特征和为零。 -/
theorem sum_chiBZ : ∑ p : Fin 3 → ZMod 3, chiBZ p = 0 := by
  decide

/-- 余类特征乘法性。 -/
theorem chiBZ_mul :
    ∀ a b : Fin 3 → ZMod 3, chiBZ (mulB a b) = chiBZ a * chiBZ b := by
  decide

/-- `1` 处特征为 `1`。 -/
theorem chiBZ_one : chiBZ ![1, 0, 0] = 1 := by
  decide

/-- 复值余类特征。 -/
noncomputable def chiB : (Fin 3 → ZMod 3) → ℂ :=
  fun p => (chiBZ p : ℂ)

/-- 复值余类特征和为零。 -/
theorem sum_chiB : ∑ p : Fin 3 → ZMod 3, chiB p = 0 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) sum_chiBZ
  simpa [chiB] using h

/-- 模 `T³ + T` 的多项式特征。 -/
noncomputable def chiMB : (ZMod 3)[X] → ℂ :=
  chiOfM modulusB chiB

/-- 常数多项式 `1` 的特征为 `1`。 -/
theorem chiMB_one : chiMB 1 = 1 := by
  show chiB (fun i : Fin 3 => ((1 : (ZMod 3)[X]) %ₘ modulusB).coeff (i : ℕ)) = 1
  rw [modByMonic_one_cubic monic_modulusB natDegree_modulusB, coeffVec_one]
  unfold chiB
  rw [chiBZ_one]
  norm_num

/-- `T³ + T` 情形：每阶 `n ≥ 3` 的特征和为零。 -/
theorem sum_chiMB_monic (n : ℕ) (hn : 3 ≤ n) :
    ∑ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3),
      chiMB (monicDegM modulusB n x.1 x.2) = 0 :=
  sum_chi_monicDegM monic_modulusB natDegree_modulusB chiB sum_chiB n hn

/-- 一次读数：`Σ_{deg P = 1} χ(P) = 0`。 -/
theorem read1B : ∑ t : ZMod 3, chiBZ ![-t, 1, 0] = 0 := by
  decide

/-- 二次读数：`Σ_{deg P = 2, P 不可约} χ(P) + Σ_{deg P = 1} χ(P)² = 3`。 -/
theorem read2B : ∑ p : ZMod 3 × ZMod 3, chiBZ ![p.1, p.2, 1] = 3 := by
  decide

/-- `T³ + T` 情形的一次、二次读数。 -/
theorem readingsB :
    (∑ t : ZMod 3, chiMB (X - C t)) = 0 ∧
    (∑ p : ZMod 3 × ZMod 3, chiMB (monicQuad p.1 p.2)) = 3 := by
  constructor
  · unfold chiMB
    rw [sum_chi_degree_one monic_modulusB natDegree_modulusB chiB]
    have h := congrArg (fun z : ℤ => (z : ℂ)) read1B
    simpa [chiB] using h
  · unfold chiMB
    rw [sum_chi_degree_two monic_modulusB natDegree_modulusB chiB]
    have h := congrArg (fun z : ℤ => (z : ℂ)) read2B
    simpa [chiB] using h

/-! ## 类型三：`𝔽₃[T]/(T³ + 2T + 1) ≅ 𝔽₂₇` -/

/-- 模 `T³ + 2T + 1`。 -/
noncomputable def modulusC : (ZMod 3)[X] :=
  X ^ 3 + (C 2 * X + C 1)

/-- `T³ + 2T + 1` 的次数为 `3`。 -/
theorem natDegree_modulusC : modulusC.natDegree = 3 := by
  unfold modulusC
  have hlow : (C 2 * X + C 1 : (ZMod 3)[X]).natDegree < (X ^ 3 : (ZMod 3)[X]).natDegree := by
    have h1 : (C 2 * X + C 1 : (ZMod 3)[X]).natDegree ≤ 1 := by
      calc (C 2 * X + C 1 : (ZMod 3)[X]).natDegree
          ≤ max (C 2 * X : (ZMod 3)[X]).natDegree (C 1 : (ZMod 3)[X]).natDegree :=
            natDegree_add_le _ _
        _ ≤ max 1 0 := by
            gcongr
            · simpa using (Polynomial.natDegree_C_mul_X_pow_le (2 : ZMod 3) 1)
            · exact (natDegree_C 1).le
        _ = 1 := by norm_num
    rw [natDegree_X_pow]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- `T³ + 2T + 1` 首一。 -/
theorem monic_modulusC : Monic modulusC := by
  show modulusC.coeff modulusC.natDegree = 1
  rw [natDegree_modulusC]
  unfold modulusC
  rw [coeff_add, coeff_X_pow, coeff_add, coeff_C_mul_X, coeff_C]
  simp

/-- 商环 `𝔽₃[T]/(T³+2T+1)` 的乘法（`T³ = T + 2`，`T⁴ = T² + 2T`）。 -/
def mulA (a b : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  ![a 0 * b 0 + 2 * (a 1 * b 2 + a 2 * b 1),
    a 0 * b 1 + a 1 * b 0 + (a 1 * b 2 + a 2 * b 1) + 2 * (a 2 * b 2),
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2]

/-- `𝔽₂₇` 的范数（乘法行列式的显式展开）。 -/
def normIrr (a : Fin 3 → ZMod 3) : ZMod 3 :=
  a 0 ^ 3 + 2 * a 1 ^ 3 + a 2 ^ 3 + 2 * a 0 ^ 2 * a 2 + a 0 * a 2 ^ 2 -
    a 0 * a 1 ^ 2 - 2 * a 1 * a 2 ^ 2

/-- `𝔽₂₇` 情形的余类特征：范数的二次特征。 -/
def chiCZ (p : Fin 3 → ZMod 3) : ℤ :=
  etaZ (normIrr p)

/-- 余类特征和为零。 -/
theorem sum_chiCZ : ∑ p : Fin 3 → ZMod 3, chiCZ p = 0 := by
  decide

/-- 余类特征乘法性。 -/
theorem chiCZ_mul :
    ∀ a b : Fin 3 → ZMod 3, chiCZ (mulA a b) = chiCZ a * chiCZ b := by
  decide

/-- `1` 处特征为 `1`。 -/
theorem chiCZ_one : chiCZ ![1, 0, 0] = 1 := by
  decide

/-- 复值余类特征。 -/
noncomputable def chiC : (Fin 3 → ZMod 3) → ℂ :=
  fun p => (chiCZ p : ℂ)

/-- 复值余类特征和为零。 -/
theorem sum_chiC : ∑ p : Fin 3 → ZMod 3, chiC p = 0 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) sum_chiCZ
  simpa [chiC] using h

/-- 模 `T³ + 2T + 1` 的多项式特征。 -/
noncomputable def chiMC : (ZMod 3)[X] → ℂ :=
  chiOfM modulusC chiC

/-- 常数多项式 `1` 的特征为 `1`。 -/
theorem chiMC_one : chiMC 1 = 1 := by
  show chiC (fun i : Fin 3 => ((1 : (ZMod 3)[X]) %ₘ modulusC).coeff (i : ℕ)) = 1
  rw [modByMonic_one_cubic monic_modulusC natDegree_modulusC, coeffVec_one]
  unfold chiC
  rw [chiCZ_one]
  norm_num

/-- `T³ + 2T + 1` 情形：每阶 `n ≥ 3` 的特征和为零。 -/
theorem sum_chiMC_monic (n : ℕ) (hn : 3 ≤ n) :
    ∑ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3),
      chiMC (monicDegM modulusC n x.1 x.2) = 0 :=
  sum_chi_monicDegM monic_modulusC natDegree_modulusC chiC sum_chiC n hn

/-- 一次读数：三个一次素元的特征和为 `-3`。 -/
theorem read1C : ∑ t : ZMod 3, chiCZ ![-t, 1, 0] = -3 := by
  decide

/-- 二次读数：九个首一二次式的特征和为 `3`。 -/
theorem read2C : ∑ p : ZMod 3 × ZMod 3, chiCZ ![p.1, p.2, 1] = 3 := by
  decide

/-- `T³ + 2T + 1` 情形的一次、二次读数。 -/
theorem readingsC :
    (∑ t : ZMod 3, chiMC (X - C t)) = -3 ∧
    (∑ p : ZMod 3 × ZMod 3, chiMC (monicQuad p.1 p.2)) = 3 := by
  constructor
  · unfold chiMC
    rw [sum_chi_degree_one monic_modulusC natDegree_modulusC chiC]
    have h := congrArg (fun z : ℤ => (z : ℂ)) read1C
    simpa [chiC] using h
  · unfold chiMC
    rw [sum_chi_degree_two monic_modulusC natDegree_modulusC chiC]
    have h := congrArg (fun z : ℤ => (z : ℂ)) read2C
    simpa [chiC] using h

/-! ## 族结论：临界线 -/

/-- 族 L 多项式 `1 + c₁u + 3u²`。 -/
noncomputable def LpolyZ (c₁ : ℤ) (u : ℂ) : ℂ :=
  1 + (c₁ : ℂ) * u + 3 * u ^ 2

/-- `LpolyZ` 与族结构层的 `1 - a u + q u²` 一致。 -/
theorem LpolyZ_eq_family (c₁ : ℤ) (u : ℂ) :
    LpolyZ c₁ u = familyL 3 (-(c₁ : ℝ)) u := by
  unfold LpolyZ familyL
  push_cast
  ring

/-- 类型二（`𝔽₃ × 𝔽₉`）：`L = 1 + 3u²`，零点满足 `Re s = 1/2`。 -/
theorem critical_line_B (u s : ℂ) (hu : LpolyZ 0 u = 0)
    (hs : u = (3 : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have h : familyL 3 (-(0 : ℝ)) u = 0 := by
    simpa [LpolyZ_eq_family (0 : ℤ) u] using hu
  exact familyL_critical_line (q := 3) (a := -(0 : ℝ)) (by norm_num) (by norm_num) h hs

/-- 类型三（`𝔽₂₇`）：`L = 1 - 3u + 3u²`，零点满足 `Re s = 1/2`。 -/
theorem critical_line_C (u s : ℂ) (hu : LpolyZ (-3) u = 0)
    (hs : u = (3 : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have h : familyL 3 (-(-3 : ℝ)) u = 0 := by
    simpa [LpolyZ_eq_family (-3 : ℤ) u] using hu
  exact familyL_critical_line (q := 3) (a := -(-3 : ℝ)) (by norm_num) (by norm_num) h hs

end FormalDerivativeRiemann
