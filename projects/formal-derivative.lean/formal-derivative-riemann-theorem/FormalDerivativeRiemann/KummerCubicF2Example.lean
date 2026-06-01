import FormalDerivativeRiemann.KummerCubicNonSplit
import FormalDerivativeRiemann.KummerPointCount

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 验收例：`F₂`/`F₄` 上 `y³ = x²+x` 的点数（逻辑块 S46）

用户指定的最小缺口检验：

* 第一层 `F₂`：立方映射双射，每个 `x` 一根 `y`，仿射点数 `2`；
* 第二层 `F₄`：`x=0,1` 时 `D(x)=0`，各一根 `y=0`；其余两个 `x` 满足
  `x²+x=1`，而 `F₄ˣ` 的三阶元都是 `1`，故各有三个 `y`。
  仿射点数 `1+1+3+3=8`。

加上该射影模型唯一的无穷远点，即得 `N₁=3`、`N₂=9`。
这具体说明 S40 的空乘积在第二层漏了 `4` 个点。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

/-- `q=4` 的域上，非零元都满足 `y³=1`。 -/
theorem cube_eq_one_of_card_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) {y : K} (hy : y ≠ 0) : y ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one y hy
  rwa [hcard] at h

/-- `q=4` 时，`y³=0` 的纤维是 `{0}`。 -/
theorem cube_fiber_zero_card_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) :
    (Finset.univ.filter (fun y : K => y ^ 3 = 0)).card = 1 := by
  classical
  have hset : Finset.univ.filter (fun y : K => y ^ 3 = 0) = {0} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      exact eq_zero_of_pow_eq_zero hy
    · intro hy
      rw [hy]
      norm_num
  rw [hset, Finset.card_singleton]

/-- `q=4` 时，`y³=1` 的纤维有三个元素（全部非零元）。 -/
theorem cube_fiber_one_card_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) :
    (Finset.univ.filter (fun y : K => y ^ 3 = 1)).card = 3 := by
  classical
  have hset : Finset.univ.filter (fun y : K => y ^ 3 = 1) = Finset.univ.erase 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, true_and]
    constructor
    · intro hy
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0] at hy
        norm_num at hy
      exact ⟨hy0, trivial⟩
    · intro hy
      exact cube_eq_one_of_card_four hcard hy.1
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]

/-- `F₄` 上 `x²+x` 的值只有 `0` 或 `1`，且零点恰为 `0,1`。 -/
theorem eval_X_sq_add_X_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hcard : Fintype.card K = 4) (x : K) :
    (x ^ 2 + x = 0 ↔ x = 0 ∨ x = 1) ∧ (x ^ 2 + x = 0 ∨ x ^ 2 + x = 1) := by
  have hx4 : x ^ 4 = x := by
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  have hsq : (x ^ 2 + x) ^ 2 = x ^ 2 + x := by
    have hfresh : (x ^ 2 + x) ^ 2 = (x ^ 2) ^ 2 + x ^ 2 := by
      rw [add_pow_two]
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [h2]
      ring
    rw [hfresh]
    calc (x ^ 2) ^ 2 + x ^ 2 = x ^ 4 + x ^ 2 := by ring
      _ = x + x ^ 2 := by rw [hx4]
      _ = x ^ 2 + x := by ring
  have hsub : x ^ 2 + x - (x ^ 2 + x) ^ 2 = 0 := by rw [hsq, sub_self]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := by
    intro a
    have haa : a + a = 0 := by
      calc a + a = 2 * a := by ring
        _ = 0 * a := by rw [h2]
        _ = 0 := zero_mul a
    exact neg_eq_of_add_eq_zero_left haa
  have h01 : (x ^ 2 + x) * (1 - (x ^ 2 + x)) = 0 := by
    rw [sub_eq_add_neg, hneg (x ^ 2 + x)]
    have hprod : (x ^ 2 + x) * (1 + (x ^ 2 + x))
        = (x ^ 2 + x) + (x ^ 2 + x) ^ 2 := by ring
    rw [hprod, hsq]
    calc (x ^ 2 + x) + (x ^ 2 + x) = 2 * (x ^ 2 + x) := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hval : x ^ 2 + x = 0 ∨ x ^ 2 + x = 1 := by
    rcases mul_eq_zero.mp h01 with h | h
    · exact Or.inl h
    · have heq : x ^ 2 + x = 1 := by
        linear_combination -h
      exact Or.inr heq
  have hzero_iff : x ^ 2 + x = 0 ↔ x = 0 ∨ x = 1 := by
    constructor
    · intro hx0
      have hfac : x * (x + 1) = 0 := by
        have heq : x ^ 2 + x = x * (x + 1) := by ring
        rwa [heq] at hx0
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl h
      · have hx1 : x = 1 := by
          have hx' : x = -1 := eq_neg_of_add_eq_zero_left h
          rw [hx', hneg 1]
        exact Or.inr hx1
    · rintro (rfl | rfl)
      · simp
      · calc (1 : K) ^ 2 + 1 = 1 + 1 := by norm_num
          _ = 2 := by norm_num
          _ = 0 := h2
  exact ⟨hzero_iff, hval⟩

/-- **`F₄` 上的仿射点数为 8**（`D = X²+X`）。 -/
theorem NaffK_example_Four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hcard : Fintype.card K = 4) :
    NaffK 3 (X ^ 2 + X : K[X]) = 8 := by
  classical
  have hsplit : NaffK 3 (X ^ 2 + X : K[X])
      = ∑ x : K, (Finset.univ.filter (fun y : K => y ^ 3 = (X ^ 2 + X : K[X]).eval x)).card := by
    unfold NaffK
    refine (Finset.card_eq_sum_ones (s :=
      Finset.univ.filter (fun p : K × K => p.2 ^ 3 = (X ^ 2 + X : K[X]).eval p.1))).trans ?_
    rw [Finset.sum_filter]
    have hpr : (∑ a : K × K,
        (if a.2 ^ 3 = (X ^ 2 + X : K[X]).eval a.1 then 1 else 0 : ℕ))
        = ∑ x : K, ∑ y : K, (if y ^ 3 = (X ^ 2 + X : K[X]).eval x then 1 else 0 : ℕ) := by
      have hu : (Finset.univ : Finset (K × K)) =
          (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K) := Finset.univ_product_univ
      rw [hu, Finset.sum_product]
    rw [hpr]
    congr 1 with x
    rw [← Finset.sum_filter]
    exact (Finset.card_eq_sum_ones (s :=
      Finset.univ.filter (fun y : K => y ^ 3 = (X ^ 2 + X : K[X]).eval x))).symm
  rw [hsplit]
  have heval : ∀ x : K, (X ^ 2 + X : K[X]).eval x = x ^ 2 + x := by
    intro x
    simp
  have hfiber : ∀ x : K,
      (Finset.univ.filter (fun y : K => y ^ 3 = (X ^ 2 + X : K[X]).eval x)).card
        = if x = 0 ∨ x = 1 then 1 else 3 := by
    intro x
    rw [heval]
    obtain ⟨hzero, hval⟩ := eval_X_sq_add_X_four hcard x
    by_cases hx : x = 0 ∨ x = 1
    · have ht : x ^ 2 + x = 0 := by
        rcases hx with rfl | rfl
        · simp
        · have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc (1 : K) ^ 2 + 1 = 1 + 1 := by norm_num
            _ = 2 := by norm_num
            _ = 0 := h2
      rw [if_pos hx, ht]
      exact cube_fiber_zero_card_four hcard
    · have ht : x ^ 2 + x = 1 := by
        rcases hval with h0 | h1
        · exact absurd (hzero.mp h0) hx
        · exact h1
      rw [if_neg hx, ht]
      exact cube_fiber_one_card_four hcard
  rw [Finset.sum_congr rfl (fun x _ => hfiber x)]
  have hzeroSet : Finset.univ.filter (fun x : K => x = 0 ∨ x = 1) = {0, 1} := by
    ext x
    simp
  have h01 : (0 : K) ≠ 1 := by
    intro h
    exact (zero_ne_one (α := K)) h
  have hcard01 : (Finset.univ.filter (fun x : K => x = 0 ∨ x = 1)).card = 2 := by
    rw [hzeroSet, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [h01]
  have hsum : ∑ x : K, (if x = 0 ∨ x = 1 then (1 : ℕ) else 3) = 8 := by
    classical
    let s := Finset.univ.filter (fun x : K => x = 0 ∨ x = 1)
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset K))
      (fun x : K => x = 0 ∨ x = 1) (fun x => (if x = 0 ∨ x = 1 then (1 : ℕ) else 3))
    have h1 : ∑ x ∈ s, (if x = 0 ∨ x = 1 then (1 : ℕ) else 3) = s.card := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : K => ¬(x = 0 ∨ x = 1)),
        (if x = 0 ∨ x = 1 then (1 : ℕ) else 3)
        = 3 * (Finset.univ.filter (fun x : K => ¬(x = 0 ∨ x = 1))).card := by
      rw [Finset.sum_congr rfl (fun x hx => by
        rw [if_neg (Finset.mem_filter.mp hx).2]), Finset.sum_const, smul_eq_mul]
      ring
    have hcompl : (Finset.univ.filter (fun x : K => ¬(x = 0 ∨ x = 1))).card = 2 := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset K)) (fun x : K => x = 0 ∨ x = 1)
      rw [hcard01, Finset.card_univ, hcard] at hc
      omega
    rw [h1, h2] at hsplit
    have hsum' : ∑ x : K, (if x = 0 ∨ x = 1 then (1 : ℕ) else 3) = s.card + 3 * 2 := by
      rw [← hsplit, hcompl]
    rw [hsum', hcard01]
  exact hsum

/-- **`F₂` 上的仿射点数为 2**。 -/
theorem NaffK_example_Two : NaffK 3 (X ^ 2 + X : (ZMod 2)[X]) = 2 := by
  have hq : Fintype.card (ZMod 2) % 3 = 2 := by decide
  have hnot := not_dvd_card_units_of_card_mod_three_two hq
  rw [NaffK_three_eq_card hnot]
  decide

/-- 加上唯一无穷远点：`N₁ = 3`。 -/
theorem curve_pointCount_example_Two :
    NaffK 3 (X ^ 2 + X : (ZMod 2)[X]) + 1 = 3 := by
  rw [NaffK_example_Two]

/-- 加上唯一无穷远点：`N₂ = 9`（`#K=4`、`CharP K 2`）。 -/
theorem curve_pointCount_example_Four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hcard : Fintype.card K = 4) :
    NaffK 3 (X ^ 2 + X : K[X]) + 1 = 9 := by
  rw [NaffK_example_Four hcard]

end Kummer
end FormalDerivativeRiemann
