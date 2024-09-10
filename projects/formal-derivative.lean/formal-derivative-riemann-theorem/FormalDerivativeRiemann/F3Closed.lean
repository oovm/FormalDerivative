import Mathlib.Topology.Algebra.InfiniteSum.Basic

import FormalDerivativeRiemann.F3Family
import FormalDerivativeRiemann.F3CriticalLine

/-!
# `𝔽₃` 单例的闭合：从实际定义的 `L_χ` 到临界线

本文件闭合 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
的 `𝔽₃` 例子，回答验收意见中的两点：

* 二阶读数的正确公式是 `2·Σ_{deg 2}χ + Σ_{deg 1}χ²`，一次素元的平方项不乘 2。
  本文件用 `primeReading2` 重述，并与系数恒等式 `r₂ = 2c₂ − c₁²` 对接。
* `L_χ` 不再由候选多项式给出，而是由首一多项式特征和定义：

  `Lchi z = Σ_n (Σ_{deg f = n, f 首一} χ(f)) z^n`。

  由 `charCoeff_ge_three`（已有的整体抵消）得到 `charCoeff n = 0`（`n ≥ 3`），
  所以 `Lchi z = 1 + 3z²`。最终定理 `Lchi_zero_critical` 只假设
  `Lchi (3^{-s}) = 0`，推出 `Re s = 1/2`。

同时形式化乘法底座到导子的对应：`quadChar_mul` 是特征乘法性，
`delta_symbol` 说明在 `[f] ↦ χ(f)u^{deg f}` 下 `D[f] = deg f [f]` 正好是 `u d/du`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-! ## 乘法性与导子对应 -/

/-- `η` 的乘法性。 -/
theorem eta3_mul (x y : ZMod 3) : eta3 (x * y) = eta3 x * eta3 y := by
  rw [← eta3_eq_etaZ (x * y), ← eta3_eq_etaZ x, ← eta3_eq_etaZ y]
  push_cast
  rw [etaZ_mul, Int.cast_mul]

/-- 二次特征的乘法性。 -/
theorem quadChar_mul (f g : (ZMod 3)[X]) :
    quadChar (f * g) = quadChar f * quadChar g := by
  unfold quadChar
  rw [eval_mul, eval_mul, eval_mul]
  simp only [eta3_mul]
  ring

/-- 在符号 `[f] ↦ c·u^{deg f}` 下，`D[f] = deg f [f]` 对应 `δ = u d/du`。 -/
theorem delta_symbol (c : ℂ) (n : ℕ) :
    X * derivative (C c * X ^ n) = C ((n : ℂ) * c) * X ^ n := by
  rw [derivative_C_mul_X_pow]
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    have hc : c * (↑(k + 1) : ℂ) = (↑(k + 1) : ℂ) * c := by ring
    rw [hc, pow_succ]
    ring

/-! ## 由首一多项式特征和定义的 `L_χ` -/

/-- 首一 `n` 次多项式的特征和。 -/
noncomputable def charCoeff (n : ℕ) : ℂ :=
  ∑ a : Fin n → ZMod 3, quadChar (monicOf n a)

/-- `L_χ(z) = Σ_n charCoeff n · z^n`。 -/
noncomputable def Lchi (z : ℂ) : ℂ :=
  ∑' n : ℕ, charCoeff n * z ^ n

/-- `charCoeff 0 = 1`：零次首一多项式只有 `1`。 -/
theorem charCoeff_zero : charCoeff 0 = 1 := by
  unfold charCoeff
  rw [Fintype.sum_unique]
  simp [monicOf, quadChar, eta3]

/-- 全体首一二次式的特征和（直接枚举）。 -/
theorem sum_all_monicQuad :
    ∑ p : ZMod 3 × ZMod 3, quadChar (monicQuad p.1 p.2) = 3 := by
  have hZ : (∑ p : ZMod 3 × ZMod 3,
      etaZ p.1 * etaZ (1 + p.2 + p.1) * etaZ (1 + 2 * p.2 + p.1)) = 3 := by
    decide
  have h := congrArg (fun z : ℤ => (z : ℂ)) hZ
  have hcast : ∀ p : ZMod 3 × ZMod 3,
      ((etaZ p.1 * etaZ (1 + p.2 + p.1) * etaZ (1 + 2 * p.2 + p.1) : ℤ) : ℂ) =
        quadChar (monicQuad p.1 p.2) := by
    intro p
    rw [quadChar_monicQuad]
    rw [← eta3_eq_etaZ, ← eta3_eq_etaZ, ← eta3_eq_etaZ]
    push_cast
    ring
  calc ∑ p : ZMod 3 × ZMod 3, quadChar (monicQuad p.1 p.2)
      = ∑ p : ZMod 3 × ZMod 3,
          ((etaZ p.1 * etaZ (1 + p.2 + p.1) * etaZ (1 + 2 * p.2 + p.1) : ℤ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro p _
        exact (hcast p).symm
    _ = ((∑ p : ZMod 3 × ZMod 3,
          etaZ p.1 * etaZ (1 + p.2 + p.1) * etaZ (1 + 2 * p.2 + p.1) : ℤ) : ℂ) := by
        norm_cast
    _ = 3 := h

/-- `charCoeff 1 = 0`：三个一次首一素元的特征全为零。 -/
theorem charCoeff_one : charCoeff 1 = 0 := by
  unfold charCoeff
  let e : (Fin 1 → ZMod 3) ≃ ZMod 3 :=
    { toFun := fun a => a 0
      invFun := fun t => fun _ => t
      left_inv := by
        intro a
        funext i
        fin_cases i
        rfl
      right_inv := by
        intro t
        rfl }
  have hsum : (∑ t : ZMod 3, quadChar (X + C t)) = 0 := by
    have h1 : (∑ t : ZMod 3, quadChar (X + C t)) =
        ∑ t : ZMod 3, quadChar (X - C (-t)) := by
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      simp
    rw [h1]
    let en : ZMod 3 ≃ ZMod 3 :=
      { toFun := fun t => -t
        invFun := fun t => -t
        left_inv := by intro t; exact neg_neg t
        right_inv := by intro t; exact neg_neg t }
    have h2 : (∑ t : ZMod 3, quadChar (X - C (-t))) =
        ∑ j : ZMod 3, quadChar (X - C j) :=
      Fintype.sum_equiv en (fun t => quadChar (X - C (-t)))
        (fun j => quadChar (X - C j)) (fun t => rfl)
    rw [h2, firstReading]
  refine (Fintype.sum_equiv e (fun a => quadChar (monicOf 1 a))
    (fun t => quadChar (X + C t)) ?_).trans hsum
  intro a
  change quadChar (monicOf 1 a) = quadChar (X + C (a 0))
  congr 1
  simp [monicOf]

/-- `charCoeff 2 = 3`：九个首一二次式的特征和为 `3`。 -/
theorem charCoeff_two : charCoeff 2 = 3 := by
  unfold charCoeff
  let e : (Fin 2 → ZMod 3) ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p => fun i => if i = 0 then p.1 else p.2
      left_inv := by
        intro a
        funext i
        fin_cases i <;> simp
      right_inv := by
        intro p
        ext <;> simp }
  refine (Fintype.sum_equiv e (fun a => quadChar (monicOf 2 a))
    (fun p => quadChar (monicQuad p.1 p.2)) ?_).trans sum_all_monicQuad
  intro a
  change quadChar (monicOf 2 a) = quadChar (monicQuad (a 0) (a 1))
  congr 1
  unfold monicQuad monicOf
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  ring

/-- 用 `monicOf` 与 `monicDeg` 两种参数化求和相同。 -/
theorem sum_monicOf_eq_sum_monicDeg (n : ℕ) (hn : 3 ≤ n)
    (F : (ZMod 3)[X] → ℂ) :
    ∑ a : Fin n → ZMod 3, F (monicOf n a) =
      ∑ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3),
        F (monicDeg n x.1 x.2) := by
  classical
  have hA : (Finset.univ.image (monicOf (n := n)) : Finset (ZMod 3)[X]) =
      Finset.univ.image (fun x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3) =>
        monicDeg n x.1 x.2) := by
    apply Finset.ext
    intro f
    constructor
    · intro hf
      rcases Finset.mem_image.mp hf with ⟨a, _, rfl⟩
      rcases monicDeg_surjective n hn (monicOf n a) (monic_monicOf n a)
        (natDegree_monicOf n a) with ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩
    · intro hf
      rcases Finset.mem_image.mp hf with ⟨x, _, rfl⟩
      have hx := eq_monicOf (monicDeg n x.1 x.2) n
        (monic_monicDeg n hn x.1 x.2) (natDegree_monicDeg n hn x.1 x.2)
      exact Finset.mem_image.mpr
        ⟨fun i => (monicDeg n x.1 x.2).coeff i, Finset.mem_univ _, hx.symm⟩
  have h1 : (∑ f ∈ Finset.univ.image (monicOf (n := n)), F f) =
      ∑ a : Fin n → ZMod 3, F (monicOf n a) :=
    Finset.sum_image (s := Finset.univ) (g := monicOf (n := n)) (f := F)
      (fun a _ b _ h => monicOf_injective n h)
  have h2 : (∑ f ∈ Finset.univ.image
        (fun x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3) =>
          monicDeg n x.1 x.2), F f) =
      ∑ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3),
        F (monicDeg n x.1 x.2) :=
    Finset.sum_image (s := Finset.univ)
      (g := fun x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3) =>
        monicDeg n x.1 x.2) (f := F)
      (fun x _ y _ h => monicDeg_injective n hn h)
  rw [← h1, hA, h2]

/-- 已有的整体抵消：`n ≥ 3` 时特征和为零。 -/
theorem charCoeff_ge_three (n : ℕ) (hn : 3 ≤ n) : charCoeff n = 0 := by
  unfold charCoeff
  rw [sum_monicOf_eq_sum_monicDeg n hn quadChar]
  exact sum_quadChar_monic n hn

/-! ## 读数与系数 -/

/-- 第一素数幂读数：一次素元的特征和。 -/
noncomputable def primeReading1 : ℂ :=
  ∑ t : ZMod 3, quadChar (X - C t)

/-- 一次素元平方的特征和（第二读数中不带因子 2 的项）。 -/
noncomputable def primeReading1sq : ℂ :=
  ∑ t : ZMod 3, quadChar (X - C t) ^ 2

/-- 第二素数幂读数：`2·Σ_{deg 2}χ + Σ_{deg 1}χ²`。 -/
noncomputable def primeReading2 : ℂ :=
  2 * quadReading + primeReading1sq

/-- 第一读数为零。 -/
theorem primeReading1_eq : primeReading1 = 0 := firstReading

/-- 一次素元平方和为零。 -/
theorem primeReading1sq_eq : primeReading1sq = 0 := by
  unfold primeReading1sq
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [quadChar_linear j, zero_pow]
  norm_num

/-- 第二读数为 `6`。 -/
theorem primeReading2_eq : primeReading2 = 6 := by
  unfold primeReading2
  rw [quadReading_eq_three, primeReading1sq_eq]
  norm_num

/-- 读数与系数的正确关系：`r₁ = c₁` 且 `r₂ = 2c₂ − c₁²`。 -/
theorem readings_match_coeff :
    primeReading1 = charCoeff 1 ∧
      primeReading2 = 2 * charCoeff 2 - primeReading1 ^ 2 := by
  constructor
  · rw [primeReading1_eq, charCoeff_one]
  · rw [primeReading2_eq, charCoeff_two, primeReading1_eq]
    norm_num

/-- 若 `L = 1 + aX + bX²`，则系数 `r₁ = a`、`r₂ = 2b − a²` 使 `L·(r₁X + r₂X²)`
与 `X·L'` 在一、二次项一致。这取代了旧定理中的系数相容假设。 -/
theorem logDeriv_coeff_of_readings (a b : ℂ) :
    (Lpoly a b * Rpoly a (2 * b - a ^ 2)).coeff 1 =
        (X * derivative (Lpoly a b)).coeff 1 ∧
      (Lpoly a b * Rpoly a (2 * b - a ^ 2)).coeff 2 =
        (X * derivative (Lpoly a b)).coeff 2 := by
  constructor
  · rw [coeff_one_mul, coeff_X_deriv_one]
  · rw [coeff_two_mul, coeff_X_deriv_two]
    ring

/-! ## 闭合定理 -/

/-- `L_χ` 只剩前三项。 -/
theorem Lchi_eq_poly (z : ℂ) : Lchi z = 1 + 3 * z ^ 2 := by
  unfold Lchi
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by
      simpa only [Finset.mem_range, not_lt] using hn
    rw [charCoeff_ge_three n h3, zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, charCoeff_zero,
    charCoeff_one, charCoeff_two, zero_mul, one_mul, pow_zero, pow_one, pow_two]
  ring

/-- **验收定理**：由首一多项式特征和实际定义的 `L_χ`，其零点在 `u = 3^{-s}` 下
满足 `Re s = 1/2`。不假设系数相容，也不假设根的模长。 -/
theorem Lchi_zero_critical {s : ℂ} (h : Lchi ((3 : ℂ) ^ (-s)) = 0) :
    s.re = 1 / 2 := by
  have hp : 1 + 3 * ((3 : ℂ) ^ (-s)) ^ 2 = 0 := by
    have h' := h
    rwa [Lchi_eq_poly] at h'
  exact critical_line s ((roots_one_add_three ((3 : ℂ) ^ (-s))).mp hp)

end FormalDerivativeRiemann
