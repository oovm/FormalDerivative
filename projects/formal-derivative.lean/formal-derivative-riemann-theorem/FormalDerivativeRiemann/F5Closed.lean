import Mathlib.Algebra.Field.ZMod

import FormalDerivativeRiemann.CubicModulusGeneral
import FormalDerivativeRiemann.F5Quadratic

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-!
# `𝔽₅` 实际 `L_χ` 的闭合

本文件补上验收意见要求的 `𝔽₅` 余类等频抵消，把 [F5Quadratic](F5Quadratic.lean) 中
直接定义的 `L5 = 1 + 2u + 5u²` 换成由首一多项式特征和实际定义的 `L_{χ,5}`。

* `chi5Res`：余类 `r = p₀ + p₁T + p₂T²` 在 `0,1,2` 三点的二次特征乘积；
  `sum_chi5Res`：全部 `5³ = 125` 个余类上特征和为零（有限核验）。
* `modulus5` 首一三次，`sum_chi5M_monic`：每阶 `n ≥ 3` 的特征和为零。
* `charCoeff5 n = Σ_{deg f = n, f 首一} χ(f)`；`charCoeff5_zero/one/two = 1,2,5`；
  `charCoeff5_ge_three` 用整体抵消。
* `Lchi5 z = Σ_n charCoeff5 n · z^n`，`Lchi5_eq_poly : Lchi5 z = 1 + 2z + 5z²`。
* `Lchi5_zero_critical`：`Lchi5 (5^{-s}) = 0 → Re s = 1/2`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## 余类特征与抵消 -/

/-- 余类 `p₀ + p₁T + p₂T²` 的三点二次特征乘积。 -/
def chi5Res (p : Fin 3 → ZMod 5) : ℤ :=
  eta5Z (p 0) * eta5Z (p 0 + p 1 + p 2) * eta5Z (p 0 + 2 * p 1 + 4 * p 2)

/-- 全部 `5³` 个余类上特征和为零。 -/
theorem sum_chi5Res : ∑ p : Fin 3 → ZMod 5, chi5Res p = 0 := by
  decide

/-- 复值余类特征。 -/
noncomputable def chi5A : (Fin 3 → ZMod 5) → ℂ :=
  fun p => (chi5Res p : ℂ)

/-- 复值余类特征和为零。 -/
theorem sum_chi5A : ∑ p : Fin 3 → ZMod 5, chi5A p = 0 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) sum_chi5Res
  simpa [chi5A] using h

/-- `M = T(T-1)(T-2)` 首一。 -/
theorem monic_modulus5 : Monic modulus5 := by
  unfold modulus5
  exact Monic.mul (Monic.mul monic_X (monic_X_sub_C 1)) (monic_X_sub_C 2)

/-- `M = T(T-1)(T-2)` 的次数为 `3`。 -/
theorem natDegree_modulus5 : modulus5.natDegree = 3 := by
  unfold modulus5
  rw [Monic.natDegree_mul (Monic.mul monic_X (monic_X_sub_C 1)) (monic_X_sub_C 2),
    Monic.natDegree_mul monic_X (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C]
  norm_num

/-- 模 `M` 的多项式特征。 -/
noncomputable def chi5M : (ZMod 5)[X] → ℂ :=
  chiOfMG modulus5 chi5A

/-- `𝔽₅` 情形：每阶 `n ≥ 3` 的特征和为零。 -/
theorem sum_chi5M_monic (n : ℕ) (hn : 3 ≤ n) :
    ∑ x : (Fin (n - 3) → ZMod 5) × (Fin 3 → ZMod 5),
      chi5M (monicDegMG modulus5 n x.1 x.2) = 0 :=
  sum_chi_monicDegMG monic_modulus5 natDegree_modulus5 chi5A sum_chi5A n hn

/-! ## 一次、二次多项式的特征 -/

/-- `chi5Res` 在 `![-t,1,0]` 上等于 `lin5 t`。 -/
theorem chi5Res_linear (t : ZMod 5) : chi5Res ![-t, 1, 0] = lin5 t := by
  fin_cases t <;> decide

/-- `chi5Res` 在 `![c,b,1]` 上等于 `quad5 c b`。 -/
theorem chi5Res_quad (c b : ZMod 5) : chi5Res ![c, b, 1] = quad5 c b := by
  fin_cases c <;> fin_cases b <;> decide

/-- 首一二次式的次数为 `2`。 -/
theorem natDegree_monicQuad5 (c b : ZMod 5) : (monicQuad5 c b).natDegree = 2 := by
  unfold monicQuad5
  have h1 : (C b * X : (ZMod 5)[X]).natDegree ≤ 1 := by
    simpa using (Polynomial.natDegree_C_mul_X_pow_le b 1)
  have h2 : (X ^ 2 + C b * X : (ZMod 5)[X]).natDegree = 2 := by
    have hlt : (C b * X).natDegree < (X ^ 2 : (ZMod 5)[X]).natDegree := by
      rw [natDegree_X_pow]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have h3 : (C c : (ZMod 5)[X]).natDegree < (X ^ 2 + C b * X).natDegree := by
    rw [h2]
    exact (natDegree_C c).trans_lt (by norm_num)
  rw [natDegree_add_eq_left_of_natDegree_lt h3, h2]

/-- `chi5M` 在一次多项式上等于 `lin5`。 -/
theorem chi5M_linear (t : ZMod 5) : chi5M (X - C t) = (lin5 t : ℂ) := by
  unfold chi5M chiOfMG chi5A
  have hmod : ((X - C t : (ZMod 5)[X]) %ₘ modulus5) = X - C t := by
    rw [modByMonic_eq_self_iff monic_modulus5]
    calc degree (X - C t) ≤ (X - C t).natDegree := degree_le_natDegree
      _ = 1 := by exact_mod_cast natDegree_X_sub_C t
      _ < 3 := by norm_num
      _ = degree modulus5 := by
          rw [degree_eq_natDegree monic_modulus5.ne_zero, natDegree_modulus5]
          rfl
  rw [hmod]
  have hvec : (fun i : Fin 3 => (X - C t : (ZMod 5)[X]).coeff (i : ℕ)) = ![-t, 1, 0] := by
    funext i
    fin_cases i <;> simp [coeff_X]
  rw [hvec, chi5Res_linear]

/-- `chi5M` 在首一二次式上等于 `quad5`。 -/
theorem chi5M_quad (c b : ZMod 5) : chi5M (monicQuad5 c b) = (quad5 c b : ℂ) := by
  unfold chi5M chiOfMG chi5A
  have hmod : (monicQuad5 c b) %ₘ modulus5 = monicQuad5 c b := by
    rw [modByMonic_eq_self_iff monic_modulus5]
    calc degree (monicQuad5 c b) ≤ (monicQuad5 c b).natDegree := degree_le_natDegree
      _ = 2 := by exact_mod_cast natDegree_monicQuad5 c b
      _ < 3 := by norm_num
      _ = degree modulus5 := by
          rw [degree_eq_natDegree monic_modulus5.ne_zero, natDegree_modulus5]
          rfl
  rw [hmod]
  have hvec : (fun i : Fin 3 => (monicQuad5 c b).coeff (i : ℕ)) = ![c, b, 1] := by
    funext i
    fin_cases i <;> simp [monicQuad5]
  rw [hvec, chi5Res_quad]

/-! ## 由首一多项式特征和定义的 `L_{χ,5}` -/

/-- 首一 `n` 次多项式的特征和（`n = 0` 时只有 `1`，其值为 `1`）。 -/
noncomputable def charCoeff5 (n : ℕ) : ℂ :=
  if n = 0 then 1 else ∑ a : Fin n → ZMod 5, chi5M (monicOfG n a)

/-- `charCoeff5 0 = 1`。 -/
theorem charCoeff5_zero : charCoeff5 0 = 1 := by
  simp [charCoeff5]

/-- `charCoeff5 1 = 2`。 -/
theorem charCoeff5_one : charCoeff5 1 = 2 := by
  rw [charCoeff5, if_neg (by norm_num : (1 : ℕ) ≠ 0)]
  let e : (Fin 1 → ZMod 5) ≃ ZMod 5 :=
    { toFun := fun a => -(a 0)
      invFun := fun t => fun _ => -t
      left_inv := by
        intro a
        funext i
        fin_cases i
        simp
      right_inv := by
        intro t
        simp }
  have h : (∑ a : Fin 1 → ZMod 5, chi5M (monicOfG 1 a)) =
      ∑ t : ZMod 5, chi5M (X - C t) := by
    refine Fintype.sum_equiv e (fun a => chi5M (monicOfG 1 a))
      (fun t => chi5M (X - C t)) ?_
    intro a
    change chi5M (monicOfG 1 a) = chi5M (X - C (-(a 0)))
    congr 1
    simp [monicOfG]
  rw [h]
  have h2 : (∑ t : ZMod 5, chi5M (X - C t)) = (linSum5 : ℂ) := by
    rw [Finset.sum_congr rfl (fun t _ => chi5M_linear t)]
    unfold linSum5
    push_cast
    rfl
  rw [h2]
  have hlin := congrArg (fun z : ℤ => (z : ℂ)) linSum5_eq
  simpa using hlin

/-- `charCoeff5 2 = 5`。 -/
theorem charCoeff5_two : charCoeff5 2 = 5 := by
  rw [charCoeff5, if_neg (by norm_num : (2 : ℕ) ≠ 0)]
  let e : (Fin 2 → ZMod 5) ≃ ZMod 5 × ZMod 5 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p => fun i => if i = 0 then p.1 else p.2
      left_inv := by
        intro a
        funext i
        fin_cases i <;> simp
      right_inv := by
        intro p
        ext <;> simp }
  have h : (∑ a : Fin 2 → ZMod 5, chi5M (monicOfG 2 a)) =
      ∑ p : ZMod 5 × ZMod 5, chi5M (monicQuad5 p.1 p.2) := by
    refine Fintype.sum_equiv e (fun a => chi5M (monicOfG 2 a))
      (fun p => chi5M (monicQuad5 p.1 p.2)) ?_
    intro a
    change chi5M (monicOfG 2 a) = chi5M (monicQuad5 (a 0) (a 1))
    congr 1
    unfold monicQuad5 monicOfG
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    ring
  rw [h]
  have h2 : (∑ p : ZMod 5 × ZMod 5, chi5M (monicQuad5 p.1 p.2)) = (quadSum5 : ℂ) := by
    rw [Finset.sum_congr rfl (fun p _ => chi5M_quad p.1 p.2)]
    unfold quadSum5
    push_cast
    rfl
  rw [h2]
  have hq := congrArg (fun z : ℤ => (z : ℂ)) quadSum5_eq
  simpa using hq

/-- `n ≥ 3` 时特征和为零。 -/
theorem charCoeff5_ge_three (n : ℕ) (hn : 3 ≤ n) : charCoeff5 n = 0 := by
  rw [charCoeff5, if_neg (by omega : n ≠ 0)]
  rw [sum_monicOfG_eq_sum_monicDegG monic_modulus5 natDegree_modulus5 n hn chi5M]
  exact sum_chi5M_monic n hn

/-- `L_{χ,5}(z) = Σ_n charCoeff5 n · z^n`。 -/
noncomputable def Lchi5 (z : ℂ) : ℂ :=
  ∑' n : ℕ, charCoeff5 n * z ^ n

/-- `L_{χ,5}` 只剩前三项：`1 + 2z + 5z²`。 -/
theorem Lchi5_eq_poly (z : ℂ) : Lchi5 z = 1 + 2 * z + 5 * z ^ 2 := by
  unfold Lchi5
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by
      simpa only [Finset.mem_range, not_lt] using hn
    rw [charCoeff5_ge_three n h3, zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, charCoeff5_zero,
    charCoeff5_one, charCoeff5_two, one_mul, pow_zero, pow_one, pow_two]
  ring

/-- **`𝔽₅` 闭合定理**：由首一多项式特征和实际定义的 `L_{χ,5}`，其零点在
`u = 5^{-s}` 下满足 `Re s = 1/2`。 -/
theorem Lchi5_zero_critical {s : ℂ} (h : Lchi5 ((5 : ℂ) ^ (-s)) = 0) :
    s.re = 1 / 2 := by
  have hp : 1 + 2 * ((5 : ℂ) ^ (-s)) + 5 * ((5 : ℂ) ^ (-s)) ^ 2 = 0 := by
    have h' := h
    rwa [Lchi5_eq_poly] at h'
  have hu : L5 ((5 : ℂ) ^ (-s)) = 0 := by
    unfold L5
    exact hp
  exact critical_line_F5 hu rfl

end FormalDerivativeRiemann
