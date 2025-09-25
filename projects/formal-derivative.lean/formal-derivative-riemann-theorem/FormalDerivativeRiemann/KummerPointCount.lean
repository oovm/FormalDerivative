import FormalDerivativeRiemann.KummerCharSum

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 覆盖点数分解（逻辑块 G4）

固定 `m ∣ q−1`、`0 < m` 与 `D ∈ F[X]`。Kummer 覆盖 `C_D : y^m = D(x)` 的仿射点数

`N_aff(D) = #{(x,y) : y^m = D(x)}`

按扭子群分解为

`N_aff(D) = Z(D) + Σ_{φ ∈ X_m} S(φ, D)`，

其中 `Z(D) = #{x : D(x) = 0}`（分歧纤维），
`S(φ, D) = Σ_{x : D(x) ≠ 0} φ(D(x))`（非分歧迹和）。

平凡特征项 `S(1, D) = q − Z(D)`，故误差控制归约为逐特征和的界——
这是蓝图"单生成扩张 zeta 分解"在 Kummer 族上的形式化，
与二次 `chiResC` 的 `Naff_aeval_sub_card_eq_BQ` 桥同构。
平方根界本身（高次 Stepanov）仍是后续块的输入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Kummer 覆盖 `y^m = D(x)` 的仿射点数。 -/
noncomputable def NaffK (m : ℕ) (D : F[X]) : ℕ :=
  (Finset.univ.filter (fun p : F × F => p.2 ^ m = D.eval p.1)).card

/-- 非分歧迹和 `S(φ, D) = Σ_{x : D(x) ≠ 0} φ(D(x))`。 -/
noncomputable def charSum (φ : MulChar Fˣ ℂ) (D : F[X]) : ℂ :=
  ∑ x : F, if h : D.eval x = 0 then 0
    else (φ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) h)

/-- **Kummer 点数分解**：`N_aff(D) = Z(D) + Σ_{φ ∈ X_m} S(φ, D)`。 -/
theorem kummer_affine_decomp (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) (D : F[X]) :
    (NaffK m D : ℂ) =
      ((Finset.univ.filter (fun x => D.eval x = 0)).card : ℂ) +
      ∑ φ : Xm F m, charSum φ.1 D := by
  classical
  -- 逐纤维计数（ℕ 等式再取余）
  have hcard2 : (Finset.univ.filter (fun p : F × F => p.2 ^ m = D.eval p.1)).card =
      ∑ x : F, (Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card := by
    classical
    refine (Finset.card_eq_sum_ones (s := Finset.univ.filter _)).trans ?_
    rw [Finset.sum_filter]
    have hpr : (∑ a : F × F, (if a.2 ^ m = D.eval a.1 then 1 else 0 : ℕ)) =
        ∑ x : F, ∑ y : F, (if y ^ m = D.eval x then 1 else 0 : ℕ) := by
      have hu : (Finset.univ : Finset (F × F)) =
          (Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F) := Finset.univ_product_univ
      rw [hu]
      rw [Finset.sum_product]
    rw [hpr]
    congr 1 with x
    rw [← Finset.sum_filter]
    exact (Finset.card_eq_sum_ones (s :=
      Finset.univ.filter (fun y : F => y ^ m = D.eval x))).symm
  have hfiber : (NaffK m D : ℂ) =
      ∑ x : F, ((Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card : ℂ) := by
    unfold NaffK
    exact_mod_cast hcard2
  -- 每个纤维：零纤维为 1，非零纤维用 G3b
  have hpw : ∀ x : F, ((Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card : ℂ) =
      (if D.eval x = 0 then (1 : ℂ) else 0) + ∑ φ : Xm F m,
        (if h : D.eval x = 0 then 0 else (φ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) h)) := by
    intro x
    by_cases hx : D.eval x = 0
    · rw [if_pos hx]
      have hset : (Finset.univ.filter (fun y : F => y ^ m = D.eval x)) = {0} := by
        ext y
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        rw [hx, Finset.mem_singleton]
        exact ⟨fun h => (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hm0)).mp h,
          fun h => by rw [h]; exact zero_pow (Nat.pos_iff_ne_zero.mp hm0)⟩
      rw [hset, Finset.card_singleton, Nat.cast_one]
      have hzero : ∑ φ : Xm F m, (if h : D.eval x = 0 then (0 : ℂ) else
          (φ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) h)) = 0 := by
        refine Finset.sum_eq_zero fun φ _ => ?_
        rw [dif_pos hx]
      rw [hzero, add_zero]
    · rw [if_neg hx]
      have hsum : ∑ φ : Xm F m, (if h : D.eval x = 0 then (0 : ℂ) else
          (φ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) h)) =
          ∑ φ : Xm F m, (φ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) hx) := by
        refine Finset.sum_congr rfl fun φ _ => dif_neg hx
      rw [hsum]
      have hc : (Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card =
          Nat.card {y : F | y ^ m = D.eval x} := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_ofFinset (Finset.univ.filter (fun y : F => y ^ m = D.eval x))
          (fun y => by simp [Set.mem_setOf_eq])).symm
      rw [← kummer_fiber_char_sum (hm := hm) hm0 hx, hc, zero_add]
  -- 代入并分配
  rw [hfiber, Finset.sum_congr rfl (fun x _ => hpw x), Finset.sum_add_distrib]
  -- 第一项：Σ_x ite = Z(D)
  have h1 : (∑ x : F, if D.eval x = 0 then (1 : ℂ) else 0) =
      ((Finset.univ.filter (fun x => D.eval x = 0)).card : ℂ) := by
    exact_mod_cast (Finset.card_filter (fun x => D.eval x = 0)
      (Finset.univ : Finset F)).symm
  -- 第二项：交换求和 = Σ_φ charSum
  have h2 : (∑ x : F, ∑ φ : Xm F m,
      (if h : D.eval x = 0 then (0 : ℂ) else
        (φ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) h))) =
      ∑ φ : Xm F m, charSum φ.1 D := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold charSum
    rfl
  rw [h1, h2]

end Kummer
end FormalDerivativeRiemann
