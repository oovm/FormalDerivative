import FormalDerivative.Algebra.FunctionFieldDivisor

/-!
# 除子根基、支撑次数与逐点比较

Mason–Stothers 的最终装配需要三件簿记工具：

1. **逐点比较**：若除子 `D` 在每个位置的系数都不超过 `E`，则 `deg D ≤ deg E`；
2. **支撑次数**：`supportDegree D = Σ_{P ∈ supp D} deg P`，即“`D` 非零的位置个数”的
   加权计数；它等于根基除子 `divisorRadical D` 的次数；
3. **离散度的支撑次数**：对 `a + b = c`，`spreadDegree` 的支撑正是
   “三值不全相等”的位置集合 `S`，因此 `#S = supportDegree (divisorSpread ...)`。

这三件工具把逐位置的局部阶不等式
`ord W + ord(dX) ≥ (max + min) − 1_S` 累加成整体不等式
`minDeg + #S ≥ 2 − 2g`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-! ## 除子次数的支撑求和形式 -/

/-- 除子次数写成支撑上的有限和。 -/
theorem fullDivisorDegree_eq_sum_support (D : Place F K →₀ ℤ) :
    fullDivisorDegree F K D =
      ∑ P ∈ D.support, D P * (placeDegreeFull F K P : ℤ) := by
  rw [fullDivisorDegree]
  rfl

/-- 除子次数写成任意包含支撑的有限集上的和。 -/
theorem fullDivisorDegree_eq_sum_finset (D : Place F K →₀ ℤ) {s : Finset (Place F K)}
    (h : D.support ⊆ s) :
    fullDivisorDegree F K D =
      ∑ P ∈ s, D P * (placeDegreeFull F K P : ℤ) := by
  rw [fullDivisorDegree_eq_sum_support]
  refine Finset.sum_subset h ?_
  intro P _
  intro hP
  have hP0 : D P = 0 := by
    by_contra hne
    exact hP (Finsupp.mem_support_iff.mpr hne)
  simp [hP0]

/-- **逐点比较**：系数逐点不超过则次数不超过。 -/
theorem fullDivisorDegree_le_of_apply_le {D E : Place F K →₀ ℤ} (h : ∀ P, D P ≤ E P) :
    fullDivisorDegree F K D ≤ fullDivisorDegree F K E := by
  classical
  have h1 : fullDivisorDegree F K D =
      ∑ P ∈ D.support ∪ E.support, D P * (placeDegreeFull F K P : ℤ) :=
    fullDivisorDegree_eq_sum_finset F K D (Finset.subset_union_left)
  have h2 : fullDivisorDegree F K E =
      ∑ P ∈ D.support ∪ E.support, E P * (placeDegreeFull F K P : ℤ) :=
    fullDivisorDegree_eq_sum_finset F K E (Finset.subset_union_right)
  rw [h1, h2]
  exact Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (h P) (by positivity)

/-! ## 根基除子 -/

/-- 除子的根基：系数非零的位置取 1，其余取 0。 -/
noncomputable def divisorRadical (D : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  D.mapRange (fun n => if n = 0 then 0 else 1) (by simp)

@[simp]
theorem divisorRadical_apply (D : Place F K →₀ ℤ) (P : Place F K) :
    divisorRadical F K D P = if D P = 0 then (0 : ℤ) else 1 := by
  simp [divisorRadical]

/-- 根基除子的支撑与原除子相同。 -/
theorem support_divisorRadical (D : Place F K →₀ ℤ) :
    (divisorRadical F K D).support = D.support := by
  rw [divisorRadical, Finsupp.support_mapRange_eq (f := fun n : ℤ => if n = 0 then 0 else 1)
    (by simp)]
  intro x hx
  by_contra h
  rw [if_neg h] at hx
  exact one_ne_zero hx

@[simp]
theorem divisorRadical_zero : divisorRadical F K (0 : Place F K →₀ ℤ) = 0 := by
  rw [divisorRadical, Finsupp.mapRange_zero]

/-- 取负不改变根基。 -/
@[simp]
theorem divisorRadical_neg (D : Place F K →₀ ℤ) :
    divisorRadical F K (-D) = divisorRadical F K D := by
  ext P
  simp [divisorRadical_apply]

/-- 根基的系数逐点不超过和的根基之和。 -/
theorem divisorRadical_add_apply_le (D E : Place F K →₀ ℤ) (P : Place F K) :
    divisorRadical F K (D + E) P ≤ divisorRadical F K D P + divisorRadical F K E P := by
  rw [divisorRadical_apply, divisorRadical_apply, divisorRadical_apply, Finsupp.add_apply]
  split_ifs <;> omega

/-! ## 支撑次数 -/

/-- 支撑次数：只在支撑上计入位置次数。 -/
noncomputable def supportDegree (D : Place F K →₀ ℤ) : ℤ :=
  ∑ P ∈ D.support, (placeDegreeFull F K P : ℤ)

/-- 支撑次数非负。 -/
theorem supportDegree_nonneg (D : Place F K →₀ ℤ) : 0 ≤ supportDegree F K D :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- 支撑次数对支撑的单调性。 -/
theorem supportDegree_le_of_support_subset {D E : Place F K →₀ ℤ}
    (h : D.support ⊆ E.support) : supportDegree F K D ≤ supportDegree F K E :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

/-- 根基除子的次数等于支撑次数。 -/
theorem fullDivisorDegree_divisorRadical (D : Place F K →₀ ℤ) :
    fullDivisorDegree F K (divisorRadical F K D) = supportDegree F K D := by
  rw [fullDivisorDegree_eq_sum_support, support_divisorRadical]
  refine Finset.sum_congr rfl ?_
  intro P hP
  have hP0 : D P ≠ 0 := Finsupp.mem_support_iff.mp hP
  rw [divisorRadical_apply, if_neg hP0]
  ring

/-- 支撑次数就是根基除子的次数（定义式接口）。 -/
theorem supportDegree_eq_fullDivisorDegree_radical (D : Place F K →₀ ℤ) :
    supportDegree F K D = fullDivisorDegree F K (divisorRadical F K D) :=
  (fullDivisorDegree_divisorRadical F K D).symm

/-! ## 离散度的支撑次数（`#S`） -/

/-- `a + b = c` 中“三值不全相等”的位置计数权重和 `#S`。 -/
noncomputable def spreadSupportDegree (a b c : K) : ℤ :=
  supportDegree F K (divisorSpread F K (trueDivisorFinsupp F K a)
    (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c))

/-- `#S` 非负。 -/
theorem spreadSupportDegree_nonneg (a b c : K) : 0 ≤ spreadSupportDegree F K a b c :=
  supportDegree_nonneg F K _

/-- `#S` 是离散度除子的根基次数。 -/
theorem spreadSupportDegree_eq_radicalDegree (a b c : K) :
    spreadSupportDegree F K a b c =
      fullDivisorDegree F K (divisorRadical F K (divisorSpread F K
        (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
        (trueDivisorFinsupp F K c))) :=
  supportDegree_eq_fullDivisorDegree_radical F K _

/-- 离散度的支撑次数不超过离散度次数本身（系数绝对值至少为 1）。 -/
theorem spreadSupportDegree_le_spreadDegree (a b c : K) :
    spreadSupportDegree F K a b c ≤ spreadDegree F K a b c := by
  rw [spreadSupportDegree_eq_radicalDegree, spreadDegree]
  refine fullDivisorDegree_le_of_apply_le F K ?_
  intro P
  rw [divisorRadical_apply]
  by_cases hP : divisorSpread F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
      (trueDivisorFinsupp F K c) P = 0
  · simp [hP]
  · rw [if_neg hP, divisorSpread_apply]
    have h := divisorSpread_nonneg F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
      (trueDivisorFinsupp F K c) P
    rw [divisorSpread_apply] at h
    have hP' : max ((trueDivisorFinsupp F K a) P)
        (max ((trueDivisorFinsupp F K b) P) ((trueDivisorFinsupp F K c) P)) -
        min ((trueDivisorFinsupp F K a) P)
          (min ((trueDivisorFinsupp F K b) P) ((trueDivisorFinsupp F K c) P)) ≠ 0 := by
      rw [← divisorSpread_apply]
      exact hP
    omega

end

end FormalDerivative
