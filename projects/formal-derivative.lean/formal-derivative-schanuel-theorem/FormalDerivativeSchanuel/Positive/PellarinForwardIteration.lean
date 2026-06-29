import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pellarin 式 (8) 的正向迭代

在 Kubota 下降得到线性关系后，Pellarin 反复沿 q-Frobenius 方向改写该关系。
若第 `h` 步满足

`c_{h+1}=(t-θ_{h+1})c_h-(t-θ_{h+1})r_h`,

则除以累计分母 `E_h=∏_{j=1}^h(t-θ_j)` 后得到

`c_0 = Σ_{h<k} r_h/E_h + c_k/E_k`.

对反向递推 `c_{h+1}=f_{h+1}(c_h-r_h)`，使用上述除法展开；对 Kubota 原方程
直接给出的正向递推 `c_h=f_{h+1}(c_{h+1}+r_h)`，使用下面的累计分子展开。
两者方向不同，不能混用。这里不依赖拓扑、特征或 Frobenius 的具体实现。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinForward

open Finset

variable {U : Type*} [Field U]
variable {ι : Type*} [Fintype ι]

/-- 正向迭代的累计分母 `E_h=∏_{j=1}^h(t-θ_j)`。 -/
noncomputable def denom (t : U) (θ : ℕ → U) : ℕ → U
  | 0 => 1
  | h + 1 => denom t θ h * (t - θ (h + 1))

@[simp]
theorem denom_zero (t : U) (θ : ℕ → U) : denom t θ 0 = 1 := rfl

theorem denom_succ (t : U) (θ : ℕ → U) (h : ℕ) :
    denom t θ (h + 1) = denom t θ h * (t - θ (h + 1)) := rfl

theorem denom_ne_zero (t : U) (θ : ℕ → U)
    (hθ : ∀ h, t - θ (h + 1) ≠ 0) (h : ℕ) : denom t θ h ≠ 0 := by
  induction h with
  | zero => exact one_ne_zero
  | succ h ih => exact mul_ne_zero ih (hθ h)

/-- 单项形式的正向迭代公式。 -/
theorem iterate_eq_sum_div (t : U) (θ : ℕ → U) (c r : ℕ → U)
    (hθ : ∀ h, t - θ (h + 1) ≠ 0)
    (hstep : ∀ h, c h = c (h + 1) / (t - θ (h + 1)) + r h)
    (k : ℕ) :
    c 0 = (∑ h ∈ range k, r h / denom t θ h) + c k / denom t θ k := by
  induction k with
  | zero => simp [denom_zero]
  | succ k ih =>
      have hE : denom t θ k ≠ 0 := denom_ne_zero t θ hθ k
      have hE' : denom t θ (k + 1) ≠ 0 := denom_ne_zero t θ hθ (k + 1)
      have hfactor : t - θ (k + 1) ≠ 0 := hθ k
      have hck : c k = c (k + 1) / (t - θ (k + 1)) + r k := hstep k
      calc
        c 0 = ∑ h ∈ range k, r h / denom t θ h + c k / denom t θ k := ih
        _ = (∑ h ∈ range k, r h / denom t θ h + r k / denom t θ k)
            + c (k + 1) / denom t θ (k + 1) := by
          rw [hck, denom_succ]
          rw [add_div]
          rw [add_comm (c (k + 1) / (t - θ (k + 1)) / denom t θ k)
            (r k / denom t θ k), add_assoc]
          congr 1
          field_simp [hE, hfactor]
        _ = ∑ h ∈ range (k + 1), r h / denom t θ h
            + c (k + 1) / denom t θ (k + 1) := by
          rw [Finset.sum_range_succ]

/-- 有限个固定系数 `d_i` 的向量版本：`r_h=Σ_i d_i β_{h,i}`。 -/
theorem iterate_linear_eq_sum (t : U) (θ : ℕ → U) (c : ℕ → U)
    (d : ι → U) (β : ℕ → ι → U)
    (hθ : ∀ h, t - θ (h + 1) ≠ 0)
    (hstep : ∀ h, c h = c (h + 1) / (t - θ (h + 1))
      + ∑ i, d i * β h i)
    (k : ℕ) :
    c 0 = (∑ i, d i * ∑ h ∈ range k, β h i / denom t θ h)
      + c k / denom t θ k := by
  rw [iterate_eq_sum_div t θ c (fun h => ∑ i, d i * β h i) hθ hstep k]
  congr 1
  have hr : ∀ h, (∑ i, d i * β h i) / denom t θ h =
      ∑ i, d i * (β h i / denom t θ h) := by
    intro h
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl (fun h _ => hr h)]
  have hcomm : ∀ (s : Finset ℕ) (f : ℕ → ι → U),
      ∑ h ∈ s, ∑ i : ι, f h i = ∑ i : ι, ∑ h ∈ s, f h i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]
  rw [hcomm (range k) (fun h i => d i * (β h i / denom t θ h))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- 累计分子 `M_k=∏_{j=1}^k f_j`。 -/
noncomputable def numer (t : U) (θ : ℕ → U) : ℕ → U := denom t θ

/-- **Kubota 原方程的乘法迭代**：
`c_0=M_k c_k+Σ_{h<k}M_{h+1} r_h`，其中 `M_h=∏_{j=1}^h f_j`。 -/
theorem iterate_mul_eq_sum (t : U) (θ : ℕ → U) (c r : ℕ → U)
    (hstep : ∀ h, c h = (t - θ (h + 1)) * (c (h + 1) + r h))
    (k : ℕ) :
    c 0 = numer t θ k * c k + ∑ h ∈ range k, numer t θ (h + 1) * r h := by
  induction k with
  | zero => simp [numer, denom_zero]
  | succ k ih =>
      calc
        c 0 = numer t θ k * c k + ∑ h ∈ range k, numer t θ (h + 1) * r h := ih
        _ = numer t θ (k + 1) * c (k + 1) +
            (∑ h ∈ range k, numer t θ (h + 1) * r h + numer t θ (k + 1) * r k) := by
          rw [hstep k]
          simp only [numer, denom_succ]
          ring
        _ = numer t θ (k + 1) * c (k + 1) +
            ∑ h ∈ range (k + 1), numer t θ (h + 1) * r h := by
          rw [Finset.sum_range_succ]

/-- 乘法迭代的有限系数向量版。 -/
theorem iterate_mul_linear_eq_sum (t : U) (θ : ℕ → U) (c : ℕ → U)
    (d : ι → U) (β : ℕ → ι → U)
    (hstep : ∀ h, c h = (t - θ (h + 1)) *
      (c (h + 1) + ∑ i, d i * β h i))
    (k : ℕ) :
    c 0 = numer t θ k * c k +
      ∑ i, d i * ∑ h ∈ range k, numer t θ (h + 1) * β h i := by
  rw [iterate_mul_eq_sum t θ c (fun h => ∑ i, d i * β h i) hstep k]
  congr 1
  have hcomm : ∀ (s : Finset ℕ) (f : ℕ → ι → U),
      ∑ h ∈ s, ∑ i : ι, f h i = ∑ i : ι, ∑ h ∈ s, f h i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]
  have hr : ∀ h, numer t θ (h + 1) * ∑ i, d i * β h i =
      ∑ i, numer t θ (h + 1) * (d i * β h i) := by
    intro h
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun h _ => hr h)]
  rw [hcomm (range k) (fun h i => numer t θ (h + 1) * (d i * β h i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

end PellarinForward
end Positive
end FormalDerivativeSchanuel
