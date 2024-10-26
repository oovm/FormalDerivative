import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Stepanov 基础设施：曲线函数代数、范数与零点/极点预算

对 `E: y² = x(x-1)(x-2)` over 特征 `5` 的域 `F`，本文件提供：

* 曲线函数代数 `A(x) + y B(x)`（乘法用 `y² = M(x)`）；
* 求值 `evalAt`、范数 `norm = A² - M B²`、极点预算 `poleBudget`；
* `norm_natDegree_le_poleBudget`：范数次数 ≤ 极点预算；
* `sum_rootMultiplicity_le_natDegree`：任意多项式在任意点集上的零点重数和 ≤ 次数；
* `zero_budget`：函数 `F = A+yB` 的范数零点重数和 ≤ `F` 的极点预算；
* `norm_eval_eq_mul`：`norm` 在 `a` 的取值等于 `F(a,b)F(a,-b)`。

这是零点/极点预算的代数层。曲线上的局部参数、Hasse 系数与把范数重数
传给 `F` 在具体点的阶，仍未在本文件形式化。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [CharP F 5]

/-- 曲线右端 `M(x) = x(x-1)(x-2)`。 -/
noncomputable def M2P : F[X] :=
  X * (X - C 1) * (X - C 2)

/-- `M` 首一。 -/
theorem monic_M2P : Monic (M2P (F := F)) := by
  unfold M2P
  exact Monic.mul (Monic.mul monic_X (monic_X_sub_C 1)) (monic_X_sub_C 2)

/-- `M` 的次数为 `3`。 -/
theorem natDegree_M2P : (M2P (F := F)).natDegree = 3 := by
  unfold M2P
  rw [Monic.natDegree_mul (Monic.mul monic_X (monic_X_sub_C 1)) (monic_X_sub_C 2),
    Monic.natDegree_mul monic_X (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C]
  norm_num

/-- 曲线函数 `A(x) + y B(x)`。 -/
structure CurveFun where
  a : F[X]
  b : F[X]

namespace CurveFun

/-- 零函数。 -/
noncomputable instance : Zero (CurveFun (F := F)) := ⟨⟨0, 0⟩⟩

/-- 用 `y² = M(x)` 的乘法。 -/
noncomputable def mul (f g : CurveFun (F := F)) : CurveFun (F := F) :=
  ⟨f.a * g.a + M2P * f.b * g.b, f.a * g.b + f.b * g.a⟩

noncomputable instance : Mul (CurveFun (F := F)) := ⟨mul⟩

/-- 在点 `(x,y)` 取值。 -/
noncomputable def evalAt (f : CurveFun (F := F)) (x y : F) : F :=
  f.a.eval x + y * f.b.eval x

/-- 范数 `A² - M B²`。 -/
noncomputable def norm (f : CurveFun (F := F)) : F[X] :=
  f.a ^ 2 - M2P * f.b ^ 2

/-- 极点预算：`max(2 deg A, 3 + 2 deg B)`。 -/
noncomputable def poleBudget (f : CurveFun (F := F)) : ℕ :=
  max (2 * f.a.natDegree) (3 + 2 * f.b.natDegree)

/-- 范数次数不超过极点预算。 -/
theorem norm_natDegree_le_poleBudget (f : CurveFun (F := F)) :
    f.norm.natDegree ≤ f.poleBudget := by
  unfold norm poleBudget
  have h1 : (f.a ^ 2).natDegree ≤ 2 * f.a.natDegree := by
    simpa using (natDegree_pow_le (p := f.a) (n := 2))
  have h2 : (M2P * f.b ^ 2).natDegree ≤ 3 + 2 * f.b.natDegree := by
    calc (M2P * f.b ^ 2).natDegree ≤ (M2P (F := F)).natDegree + (f.b ^ 2).natDegree :=
          natDegree_mul_le
      _ ≤ 3 + 2 * f.b.natDegree := by
          gcongr
          · exact le_of_eq (natDegree_M2P (F := F))
          · simpa using (natDegree_pow_le (p := f.b) (n := 2))
  calc (f.a ^ 2 - M2P * f.b ^ 2).natDegree
      ≤ max ((f.a ^ 2).natDegree) ((M2P * f.b ^ 2).natDegree) :=
        natDegree_sub_le _ _
    _ ≤ max (2 * f.a.natDegree) (3 + 2 * f.b.natDegree) :=
        max_le_max h1 h2

/-- 范数在 `a` 的取值等于 `F(a,b)F(a,-b)`（当 `b² = M(a)`）。 -/
theorem norm_eval_eq_mul (f : CurveFun (F := F)) {a b : F}
    (hb : b ^ 2 = (M2P (F := F)).eval a) :
    f.norm.eval a = f.evalAt a b * f.evalAt a (-b) := by
  have h : f.evalAt a b * f.evalAt a (-b) =
      f.a.eval a ^ 2 - b ^ 2 * f.b.eval a ^ 2 := by
    unfold evalAt
    ring
  rw [h, hb]
  unfold norm
  simp only [eval_sub, eval_mul, eval_pow]

/-- 若 `F(a,b)=0`，则 `a` 是范数的根。 -/
theorem norm_eval_zero_of_evalAt_zero (f : CurveFun (F := F)) {a b : F}
    (hb : b ^ 2 = (M2P (F := F)).eval a) (h : f.evalAt a b = 0) :
    f.norm.eval a = 0 := by
  rw [norm_eval_eq_mul f hb, h, zero_mul]

end CurveFun

/-- 任意多项式在任意点集上的零点重数和不超过次数。 -/
theorem sum_rootMultiplicity_le_natDegree [DecidableEq F] (p : F[X]) (S : Finset F) :
    ∑ a ∈ S, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  have hsubset : S.filter (fun a => p.roots.count a ≠ 0) ⊆ p.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero ha.2))
  calc ∑ a ∈ S, p.rootMultiplicity a
      = ∑ a ∈ S, p.roots.count a := by
        apply Finset.sum_congr rfl
        intro a _
        exact (Polynomial.count_roots p).symm
    _ = ∑ a ∈ S.filter (fun a => p.roots.count a ≠ 0), p.roots.count a := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : p.roots.count a = 0 <;> simp [h]
    _ ≤ ∑ a ∈ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
    _ = p.roots.card := Multiset.toFinset_sum_count_eq p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- 零点重数预算：`F` 的范数在任意点集上的零点重数和 ≤ 极点预算。 -/
theorem zero_budget [DecidableEq F] (f : CurveFun (F := F)) (S : Finset F) :
    ∑ a ∈ S, f.norm.rootMultiplicity a ≤ f.poleBudget :=
  (sum_rootMultiplicity_le_natDegree f.norm S).trans
    (CurveFun.norm_natDegree_le_poleBudget f)

end FormalDerivativeRiemann
