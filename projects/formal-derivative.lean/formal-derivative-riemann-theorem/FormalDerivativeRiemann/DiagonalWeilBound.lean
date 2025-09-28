import FormalDerivativeRiemann.DiagonalJacobi
import FormalDerivativeRiemann.GaussJacobiModulus
import Mathlib.NumberTheory.AddCharacter.Trace

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = x⁴ − 1` 的仿射点数 Weil 界（逻辑块 F2-c4）

`F` 有限域，`χ` 为 3 阶特征、`ψ` 为 4 阶特征。则

`‖Σ_x #{y : y³ = x⁴ − 1} − q‖ ≤ 6√q`

（`g = 3`，即 `2g√q`）。证明：

* 纤维恒等式（F2-c2）逐点展开 `#{y³ = a} = 1 + χ a + χ a²`；
* 四次纤维 + Jacobi 展开（F2-c3）给
  `Σ_x χ(x⁴ − 1) = Σ_{1≤i≤3} J(ψ^i, χ)`，`Σ_x χ²(x⁴ − 1) = Σ_{1≤i≤3} J(ψ^i, χ²)`
  （`χ(−1) = 1` 由 3 为奇数阶给出）；
* 每项 `‖J‖ = √q`（F2-b 的 `norm_jacobiSum`，非平凡性由阶 4/3 互素保证）；
* 三角不等式得 `6√q`。

本块只覆盖仿射点数；无穷远点 `(0:1:0)` 的射影装配在 F2-d。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 有限域上存在非平凡加性特征（迹特征）。 -/
theorem exists_addChar_ne_one : ∃ θ : AddChar F ℂ, θ ≠ 1 := by
  classical
  have hchar : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, -⟩ := FiniteField.card F (ringChar F)
  haveI hfact : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  haveI hne : NeZero (ringChar F) := ⟨hp.ne_zero⟩
  haveI halg : Algebra (ZMod (ringChar F)) F :=
    ZMod.algebra' (R := F) (m := ringChar F) (n := ringChar F) dvd_rfl
  exact ⟨AddChar.traceChar F (Complex.isPrimitiveRoot_exp (ringChar F) hp.ne_zero),
    AddChar.traceChar_ne_one _⟩

/-- 3 阶特征在 `−1` 取 `1`。 -/
theorem apply_neg_one_eq_one_of_orderOf_three {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    χ (-1) = 1 :=
  MulChar.val_neg_one_eq_one_of_odd_order (by rw [hχ]; exact ⟨1, rfl⟩) (pow_orderOf_eq_one χ)

/-- 3 阶特征的平方仍为 3 阶。 -/
theorem orderOf_sq_of_orderOf_three {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    orderOf (χ ^ 2) = 3 := by
  have h3 : (χ ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, ← hχ, pow_orderOf_eq_one,
      one_pow]
  have hd : orderOf (χ ^ 2) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr h3
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (orderOf (χ ^ 2)) hd with h1 | h1
  · exfalso
    have hχ2 : χ ^ 2 = 1 := orderOf_eq_one_iff.mp h1
    have hd2 : orderOf χ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hχ2
    rw [hχ] at hd2
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd2
    omega
  · exact h1

/-- `Σ_x χ(x⁴ − 1) = Σ_{1≤i≤3} J(ψ^i, χ)`。 -/
theorem sum_cubic_x4_sub_one {χ ψ : MulChar F ℂ} (hχ : orderOf χ = 3) (hψ : orderOf ψ = 4) :
    (∑ x : F, χ (x ^ 4 - 1)) = ∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ := by
  rw [← sum_cubic_fourth_jacobi hχ hψ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [show x ^ 4 - 1 = (-1) * (1 - x ^ 4) by ring, map_mul,
    apply_neg_one_eq_one_of_orderOf_three hχ, one_mul]

/-- `ψ^i` 非平凡（`i ∈ [1,3]`，`ψ` 4 阶）。 -/
theorem pow_char_ne_one {ψ : MulChar F ℂ} (hψ : orderOf ψ = 4) {i : ℕ} (hi1 : 1 ≤ i)
    (hi3 : i ≤ 3) : ψ ^ i ≠ 1 := by
  intro h
  have hd : orderOf ψ ∣ i := orderOf_dvd_iff_pow_eq_one.mpr h
  rw [hψ] at hd
  obtain ⟨k, hk⟩ := hd
  omega

/-- `ψ^i * ξ` 非平凡（`ξ` 3 阶、`ψ` 4 阶、`i ∈ [1,3]`）。 -/
theorem mul_pow_char_ne_one {ψ ξ : MulChar F ℂ} (hψ : orderOf ψ = 4) (hξ : orderOf ξ = 3)
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : ψ ^ i * ξ ≠ 1 := by
  intro h
  have hξ3 : ξ ^ 3 = 1 := by rw [← hξ]; exact pow_orderOf_eq_one ξ
  have h3 : (ψ ^ i) ^ 3 = 1 := by
    have h' : (ψ ^ i * ξ) ^ 3 = 1 := by rw [h]; exact one_pow 3
    rw [mul_pow, hξ3, mul_one] at h'
    exact h'
  have hψi1 : ψ ^ (i * 3) = 1 := by
    rw [pow_mul]
    exact h3
  have hd : orderOf ψ ∣ i * 3 := orderOf_dvd_iff_pow_eq_one.mpr hψi1
  rw [hψ] at hd
  obtain ⟨k, hk⟩ := hd
  omega

/-- 非平凡 Jacobi 和的模长：`‖J(ψ^i, χ)‖ = √q`。 -/
theorem norm_jacobiSum_pow {χ ψ : MulChar F ℂ} (hχ : orderOf χ = 3) (hψ : orderOf ψ = 4)
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ‖jacobiSum (ψ ^ i) χ‖ = Real.sqrt (Fintype.card F) := by
  obtain ⟨θ, hθ⟩ := exists_addChar_ne_one (F := F)
  exact norm_jacobiSum (ψ ^ i) χ (pow_char_ne_one hψ hi1 hi3)
    (ne_one_of_orderOf_eq_three hχ) (mul_pow_char_ne_one hψ hχ hi1 hi3) θ hθ

/-- **仿射点数 Weil 界**：`‖N_aff − q‖ ≤ 6√q`（亏格 3）。 -/
theorem diagonal_affine_bound {χ ψ : MulChar F ℂ} (hχ : orderOf χ = 3) (hψ : orderOf ψ = 4) :
    ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) - (Fintype.card F : ℂ)‖
      ≤ 6 * Real.sqrt (Fintype.card F) := by
  classical
  have hfib : ∀ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)
      = 1 + χ (x ^ 4 - 1) + (χ (x ^ 4 - 1)) ^ 2 := fun x =>
    fiber_cube_char hχ (x ^ 4 - 1)
  have hS1 : (∑ x : F, χ (x ^ 4 - 1)) = ∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ :=
    sum_cubic_x4_sub_one hχ hψ
  have hpt : ∀ x : F, (χ (x ^ 4 - 1)) ^ 2 = (χ ^ 2) (x ^ 4 - 1) := fun x =>
    (MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) (x ^ 4 - 1)).symm
  have hS2 : (∑ x : F, (χ (x ^ 4 - 1)) ^ 2)
      = ∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) (χ ^ 2) := by
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    exact sum_cubic_x4_sub_one (orderOf_sq_of_orderOf_three hχ) hψ
  have hb1 : ‖∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ‖
      ≤ 3 * Real.sqrt (Fintype.card F) := by
    calc ‖∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ‖
        ≤ ∑ i ∈ Finset.Icc 1 3, ‖jacobiSum (ψ ^ i) χ‖ := norm_sum_le _ _
      _ = ∑ _i ∈ Finset.Icc 1 3, Real.sqrt (Fintype.card F) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          exact norm_jacobiSum_pow hχ hψ (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      _ = 3 * Real.sqrt (Fintype.card F) := by
          rw [Finset.sum_const, show (Finset.Icc 1 3).card = 3 from by decide, nsmul_eq_mul]
          norm_num
  have hb2 : ‖∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) (χ ^ 2)‖
      ≤ 3 * Real.sqrt (Fintype.card F) := by
    calc ‖∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) (χ ^ 2)‖
        ≤ ∑ i ∈ Finset.Icc 1 3, ‖jacobiSum (ψ ^ i) (χ ^ 2)‖ := norm_sum_le _ _
      _ = ∑ _i ∈ Finset.Icc 1 3, Real.sqrt (Fintype.card F) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          exact norm_jacobiSum_pow (orderOf_sq_of_orderOf_three hχ) hψ
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      _ = 3 * Real.sqrt (Fintype.card F) := by
          rw [Finset.sum_const, show (Finset.Icc 1 3).card = 3 from by decide, nsmul_eq_mul]
          norm_num
  have hsum : (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) - (Fintype.card F : ℂ)
      = (∑ x : F, χ (x ^ 4 - 1)) + (∑ x : F, (χ (x ^ 4 - 1)) ^ 2) := by
    rw [Finset.sum_congr rfl (fun x _ => hfib x)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [hsum, hS1, hS2]
  calc ‖(∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ)
        + (∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) (χ ^ 2))‖
      ≤ ‖∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ‖
        + ‖∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) (χ ^ 2)‖ := norm_add_le _ _
    _ ≤ 3 * Real.sqrt (Fintype.card F) + 3 * Real.sqrt (Fintype.card F) := add_le_add hb1 hb2
    _ = 6 * Real.sqrt (Fintype.card F) := by ring

end Diagonal
end FormalDerivativeRiemann
