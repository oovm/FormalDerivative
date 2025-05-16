import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 六指数定理：频率与节点的构造

第二十三个逻辑块：六指数定理的参数设置。

* 频率索引 `Fin D × Fin D`，频率 `m₁x₁ + m₂x₂`；
* 节点盒 `{0,…,S-1}³`，节点值 `n₁y₁ + n₂y₂ + n₃y₃`；
* 有理线性独立给出频率与节点值的单射；
* 盒中有 `S³` 个向量，故可选出 `D²` 个，排序后得到严格递增节点序列；
* 给出频率与节点值的显式常数上界。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 频率索引：`{0,…,D-1}²`。 -/
abbrev FreqIdx (D : ℕ) := Fin D × Fin D

/-- 节点盒：`{0,…,S-1}³`。 -/
abbrev NodeVec (S : ℕ) := Fin 3 → Fin S

/-- 频率值 `m₁x₁ + m₂x₂`。 -/
noncomputable def freqVal {D : ℕ} (x : Fin 2 → ℝ) (m : FreqIdx D) : ℝ :=
  (m.1 : ℝ) * x 0 + (m.2 : ℝ) * x 1

/-- 节点值 `n₁y₁ + n₂y₂ + n₃y₃`。 -/
noncomputable def nodeVal {S : ℕ} (y : Fin 3 → ℝ) (n : NodeVec S) : ℝ :=
  ∑ j : Fin 3, (n j : ℝ) * y j

/-- 二元有理线性独立。 -/
def RatIndep2 (x : Fin 2 → ℝ) : Prop :=
  ∀ a b : ℚ, (a : ℝ) * x 0 + (b : ℝ) * x 1 = 0 → a = 0 ∧ b = 0

/-- 三元有理线性独立。 -/
def RatIndep3 (y : Fin 3 → ℝ) : Prop :=
  ∀ a b c : ℚ, (a : ℝ) * y 0 + (b : ℝ) * y 1 + (c : ℝ) * y 2 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0

/-- 有理线性独立蕴含整数线性独立（二元形式）。 -/
theorem int_relation_zero_two {x : Fin 2 → ℝ} (hx : RatIndep2 x)
    {a b : ℤ} (h : (a : ℝ) * x 0 + (b : ℝ) * x 1 = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ha, hb⟩ := hx (a : ℚ) (b : ℚ) (by simpa using h)
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- 有理线性独立蕴含整数线性独立（三元形式）。 -/
theorem int_relation_zero_three {y : Fin 3 → ℝ} (hy : RatIndep3 y)
    {a b c : ℤ} (h : (a : ℝ) * y 0 + (b : ℝ) * y 1 + (c : ℝ) * y 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨ha, hb, hc⟩ := hy (a : ℚ) (b : ℚ) (c : ℚ) (by simpa using h)
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc⟩

/-- 频率映射是单射。 -/
theorem freqVal_injective {D : ℕ} {x : Fin 2 → ℝ} (hx : RatIndep2 x) :
    Function.Injective (freqVal (D := D) x) := by
  intro m m' hm
  have h : ((m.1 : ℝ) - (m'.1 : ℝ)) * x 0 +
      ((m.2 : ℝ) - (m'.2 : ℝ)) * x 1 = 0 := by
    simp only [freqVal] at hm
    linarith
  have hzero : (((m.1 : ℤ) - (m'.1 : ℤ) : ℤ) : ℝ) * x 0 +
      (((m.2 : ℤ) - (m'.2 : ℤ) : ℤ) : ℝ) * x 1 = 0 := by
    simpa using h
  obtain ⟨h1, h2⟩ := int_relation_zero_two hx hzero
  have h1' : (m.1 : ℤ) = (m'.1 : ℤ) := sub_eq_zero.mp h1
  have h2' : (m.2 : ℤ) = (m'.2 : ℤ) := sub_eq_zero.mp h2
  exact Prod.ext (Fin.ext (by exact_mod_cast h1')) (Fin.ext (by exact_mod_cast h2'))

/-- 节点值映射是单射。 -/
theorem nodeVal_injective {S : ℕ} {y : Fin 3 → ℝ} (hy : RatIndep3 y) :
    Function.Injective (nodeVal (S := S) y) := by
  intro u v huv
  have hsum : ∑ j : Fin 3, ((u j : ℝ) * y j - (v j : ℝ) * y j) = 0 := by
    simp only [nodeVal] at huv
    rw [Finset.sum_sub_distrib, huv, sub_self]
  have hzero : ∑ j : Fin 3, (((u j : ℤ) - (v j : ℤ) : ℤ) : ℝ) * y j = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hzero3 : (((u 0 : ℤ) - (v 0 : ℤ) : ℤ) : ℝ) * y 0 +
      (((u 1 : ℤ) - (v 1 : ℤ) : ℤ) : ℝ) * y 1 +
      (((u 2 : ℤ) - (v 2 : ℤ) : ℤ) : ℝ) * y 2 = 0 := by
    simpa [Fin.sum_univ_three] using hzero
  obtain ⟨h0, h1, h2⟩ := int_relation_zero_three hy hzero3
  funext j
  fin_cases j
  · exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h0)
  · exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h1)
  · exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h2)
/-- 节点值的显式上界。 -/
theorem abs_nodeVal_le {S : ℕ} (hS : 1 ≤ S) (y : Fin 3 → ℝ) (n : NodeVec S) :
    |nodeVal y n| ≤ ((S : ℝ) - 1) * (|y 0| + |y 1| + |y 2|) := by
  rw [nodeVal]
  calc
    |∑ j : Fin 3, (n j : ℝ) * y j| ≤ ∑ j : Fin 3, |(n j : ℝ) * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, (n j : ℝ) * |y j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n j : ℝ) by positivity)]
    _ ≤ ∑ j : Fin 3, ((S : ℝ) - 1) * |y j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hlt := (n j).isLt
      have hle : (n j : ℕ) ≤ S - 1 := Nat.le_sub_one_of_lt hlt
      exact_mod_cast hle
    _ = ((S : ℝ) - 1) * (|y 0| + |y 1| + |y 2|) := by
      rw [Fin.sum_univ_three]
      ring

/-- 频率值的显式上界。 -/
theorem abs_freqVal_le {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ) (m : FreqIdx D) :
    |freqVal x m| ≤ ((D : ℝ) - 1) * (|x 0| + |x 1|) := by
  rw [freqVal]
  calc
    |(m.1 : ℝ) * x 0 + (m.2 : ℝ) * x 1|
        ≤ |(m.1 : ℝ) * x 0| + |(m.2 : ℝ) * x 1| := abs_add_le _ _
    _ = (m.1 : ℝ) * |x 0| + (m.2 : ℝ) * |x 1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (m.1 : ℝ) by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ (m.2 : ℝ) by positivity)]
    _ ≤ ((D : ℝ) - 1) * |x 0| + ((D : ℝ) - 1) * |x 1| := by
      have h1 : (m.1 : ℝ) ≤ (D : ℝ) - 1 := by
        have hle : (m.1 : ℕ) ≤ D - 1 := Nat.le_sub_one_of_lt m.1.isLt
        exact_mod_cast hle
      have h2 : (m.2 : ℝ) ≤ (D : ℝ) - 1 := by
        have hle : (m.2 : ℕ) ≤ D - 1 := Nat.le_sub_one_of_lt m.2.isLt
        exact_mod_cast hle
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = ((D : ℝ) - 1) * (|x 0| + |x 1|) := by ring

/-- 从盒中选出 `D²` 个节点并按实值排序。 -/
theorem exists_strictMono_nodes {D S : ℕ} (hDS : D * D ≤ S ^ 3)
    {y : Fin 3 → ℝ} (hy : RatIndep3 y) :
    ∃ (a : Fin (D * D) → ℝ) (nvec : Fin (D * D) → NodeVec S),
      StrictMono a ∧ (∀ k, a k = nodeVal y (nvec k)) := by
  classical
  have hbox : (Finset.univ : Finset (NodeVec S)).card = S ^ 3 := by
    simp [NodeVec]
  have hle : D * D ≤ (Finset.univ : Finset (NodeVec S)).card := by
    simpa [hbox] using hDS
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
  let V : Finset ℝ := t.image (nodeVal y)
  have hinj : Set.InjOn (nodeVal y) (↑t : Set (NodeVec S)) := by
    intro x _ z _ hxz
    exact nodeVal_injective hy hxz
  have hVcard : V.card = D * D := by
    rw [Finset.card_image_of_injOn hinj]
    exact ht_card
  let e : Fin (D * D) ≃o V := V.orderIsoOfFin hVcard
  refine ⟨fun k => (e k : ℝ),
    fun k => Classical.choose (Finset.mem_image.mp (e k).2), ?_, ?_⟩
  · exact fun i j hij => e.strictMono hij
  · intro k
    exact (Classical.choose_spec (Finset.mem_image.mp (e k).2)).2.symm
end SixExponentials
end FormalDerivativeSchanuel
