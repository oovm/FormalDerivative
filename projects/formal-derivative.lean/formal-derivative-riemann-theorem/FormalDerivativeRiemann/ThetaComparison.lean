import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

import FormalDerivativeRiemann.FiniteDirichlet

/-!
# theta 局部比较：单项提升、缺陷与非零输出

来源声明取经典 Jacobi theta 级数的单项（局部形式）

`θ_n(t) = exp (-π n² t)`，

它是 `θ(t) = ∑_{n ∈ ℤ} exp (-π n² t)` 的第 `n` 项；本文件只处理有限和，
不求整个级数，也不使用 Poisson 求和或函数方程。

固定提升 `T(F)(t) = ∑ c_n exp (-π n² t)`。左侧是形式导子
`D_ℓ [n] = log n [n]`，右侧取目标算子 `D' = -d/dt`，于是

`C(F, t) = T(D_ℓ F)(t) - D'(T F)(t) = T(D_ℓ F)(t) + d/dt T(F)(t)`。

对单项 `c [n]`，精确缺陷为

`C(c [n], t) = c (log n - π n²) exp (-π n² t)`。

在 `n = 2`、`c = 1` 时该缺陷处处非零，提升输出 `exp (-4π t)` 也非零。
并且不存在统一常数把 `log n` 缩放成 `π n²`；`π n²` 本身也不满足乘法加性，
因此 theta 侧拉回的权重不是形式导子。

缺失数据：完整 theta 级数的收敛与 Poisson 求和、格/第二矩/尺寸估计仍在
本项目之外；本文件不能签收“theta 提升解释求导并堆重数”的全局结论。
-/

namespace FormalDerivativeRiemann

open FormalDerivative

/-- 经典 theta 级数的第 `n` 个单项：`exp (-π n² t)`。 -/
noncomputable def thetaTerm (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(Real.pi * (n : ℝ) ^ 2 * t))

/-- theta 侧的乘法权重：`π n²`。 -/
noncomputable def thetaWeight (n : ℕ) : ℝ :=
  Real.pi * (n : ℝ) ^ 2

/-- `thetaWeight` 限制到正整数乘法对象。 -/
noncomputable def thetaWeightPos (n : NatPos) : ℝ :=
  thetaWeight n.1

/-- 有限 theta 提升：`T(F)(s) = ∑ c_n exp (-π n² s)`。 -/
noncomputable def thetaLift (s : ℝ) (F : MonoidAlgebra ℝ NatPos) : ℝ :=
  Finsupp.linearCombination ℝ (fun n : NatPos => thetaTerm n.1 s) F.coeff

/-- theta 单项恒为正，因此提升输出非零。 -/
theorem thetaTerm_pos (n : ℕ) (t : ℝ) : 0 < thetaTerm n t :=
  Real.exp_pos _

/-- 单项的局部 theta 声明：`d/dt exp (-π n² t) = -π n² exp (-π n² t)`。 -/
theorem hasDerivAt_thetaTerm (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => thetaTerm n s)
      (-(thetaWeight n) * thetaTerm n t) t := by
  unfold thetaTerm thetaWeight
  have h_inner : HasDerivAt (fun s : ℝ => -(Real.pi * (n : ℝ) ^ 2 * s))
      (-(Real.pi * (n : ℝ) ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.pi * (n : ℝ) ^ 2 * s)
        (Real.pi * (n : ℝ) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi * (n : ℝ) ^ 2)
    exact h1.neg
  have h2 := (Real.hasDerivAt_exp (-(Real.pi * (n : ℝ) ^ 2 * t))).comp t h_inner
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h2

/-- 提升对系数函数线性：加法。 -/
theorem thetaLift_add (s : ℝ) (F G : MonoidAlgebra ℝ NatPos) :
    thetaLift s (F + G) = thetaLift s F + thetaLift s G := by
  simp only [thetaLift, MonoidAlgebra.coeff_add]
  exact
    (Finsupp.linearCombination ℝ (fun n : NatPos => thetaTerm n.1 s)).map_add
      F.coeff G.coeff

/-- 提升对系数函数线性：标量。 -/
theorem thetaLift_smul (s r : ℝ) (F : MonoidAlgebra ℝ NatPos) :
    thetaLift s (r • F) = r * thetaLift s F := by
  simp only [thetaLift, MonoidAlgebra.coeff_smul]
  rw [map_smul]
  rfl

/-- 提升在单个乘法符号上的取值。 -/
@[simp] theorem thetaLift_of (s : ℝ) (m : NatPos) :
    thetaLift s (MonoidAlgebra.of ℝ NatPos m) = thetaTerm m.1 s := by
  simp [thetaLift, MonoidAlgebra.of_apply]

/-- 提升在带系数单项上的取值。 -/
@[simp] theorem thetaLift_single (s : ℝ) (n : NatPos) (c : ℝ) :
    thetaLift s (MonoidAlgebra.single n c) = c * thetaTerm n.1 s := by
  simp [thetaLift, MonoidAlgebra.coeff_single, smul_eq_mul]

/-- theta 权重写成形式导子的载体；它不满足 Leibniz 律，仅用于记录目标侧的乘子。 -/
noncomputable def thetaWeightEnd : WeightedEnd ℝ NatPos :=
  weightedDerivation thetaWeightPos

/-- 目标乘子在单个符号上的取值。 -/
@[simp] theorem thetaWeightEnd_single (n : NatPos) (c : ℝ) :
    thetaWeightEnd (MonoidAlgebra.single n c) =
      MonoidAlgebra.single n (c * thetaWeight n.1) := by
  simp [thetaWeightEnd, thetaWeightPos, weightedDerivation_single]

/-- 有限提升的导数：`d/dt T(F) = -T(π n² · F)`。 -/
theorem hasDerivAt_thetaLift (s : ℝ) (F : MonoidAlgebra ℝ NatPos) :
    HasDerivAt (fun t => thetaLift t F) (-thetaLift s (thetaWeightEnd F)) s := by
  induction F using MonoidAlgebra.induction_on with
  | of m =>
      have h := hasDerivAt_thetaTerm m.1 s
      simpa [thetaWeightEnd, thetaWeightPos, MonoidAlgebra.of_apply,
        weightedDerivation_single, smul_eq_mul, neg_mul, mul_assoc] using h
  | add F G ihF ihG =>
      have h : HasDerivAt (fun t => thetaLift t F + thetaLift t G)
          (-thetaLift s (thetaWeightEnd F) + -thetaLift s (thetaWeightEnd G)) s :=
        ihF.add ihG
      simpa [thetaLift_add, map_add, neg_add, add_comm] using h
  | smul r F ihF =>
      have h := ihF.const_mul r
      simpa [thetaLift_smul, map_smul, smul_eq_mul, mul_neg] using h

/-- 比较缺陷 `C = T ∘ D_ℓ - (-d/dt) ∘ T`。 -/
noncomputable def thetaDefect (F : MonoidAlgebra ℝ NatPos) (s : ℝ) : ℝ :=
  thetaLift s (dirichletDerivation F) + deriv (fun t => thetaLift t F) s

/-- 单项输入的精确缺陷：`C(c [n], s) = c (log n - π n²) exp (-π n² s)`。 -/
theorem thetaDefect_single (s : ℝ) (n : NatPos) (c : ℝ) :
    thetaDefect (MonoidAlgebra.single n c) s =
      c * (Real.log (n.1 : ℝ) - thetaWeight n.1) * thetaTerm n.1 s := by
  have hderiv : deriv (fun t => thetaLift t (MonoidAlgebra.single n c)) s =
      -((c * thetaWeight n.1) * thetaTerm n.1 s) := by
    rw [(hasDerivAt_thetaLift s (MonoidAlgebra.single n c)).deriv,
      thetaWeightEnd_single, thetaLift_single]
  unfold thetaDefect
  rw [hderiv]
  simp only [dirichletDerivation_single, thetaLift_single]
  ring

/-- 提升输出非零：输入 `[2]` 给出 `exp (-4π s)`。 -/
theorem thetaLift_two_ne_zero (s : ℝ) :
    thetaLift s (MonoidAlgebra.single ⟨2, by norm_num⟩ 1) ≠ 0 := by
  rw [thetaLift_single]
  simpa using ne_of_gt (thetaTerm_pos 2 s)

/-- 输入 `[2]` 的缺陷处处非零。 -/
theorem thetaDefect_two_ne_zero (s : ℝ) :
    thetaDefect (MonoidAlgebra.single ⟨2, by norm_num⟩ 1) s ≠ 0 := by
  rw [thetaDefect_single]
  have hlog : Real.log 2 < thetaWeight 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢
      exact this
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hθ : thetaWeight 2 = Real.pi * 4 := by norm_num [thetaWeight]
    rw [hθ]
    nlinarith
  have hdiff : Real.log 2 - thetaWeight 2 ≠ 0 := by linarith
  have hterm : thetaTerm 2 s ≠ 0 := ne_of_gt (thetaTerm_pos 2 s)
  simpa [one_mul, mul_assoc] using mul_ne_zero hdiff hterm

/-- theta 权重不是乘法加性的，因此不能直接作为形式导子的权重。 -/
theorem thetaWeight_not_additive :
    ¬ ∀ a b : ℕ, thetaWeight (a * b) = thetaWeight a + thetaWeight b := by
  intro h
  have h22 := h 2 2
  norm_num [thetaWeight] at h22
  have hpi : Real.pi = 0 := by linarith
  exact Real.pi_ne_zero hpi

/-- 不存在统一常数把形式权重 `log n` 缩放成 theta 权重 `π n²`。 -/
theorem no_constant_scale_log_theta :
    ¬ ∃ c : ℝ, ∀ n : ℕ, c * Real.log (n : ℝ) = thetaWeight n := by
  rintro ⟨c, h⟩
  have h2 : c * Real.log 2 = Real.pi * 4 := by
    have := h 2
    norm_num [thetaWeight] at this
    exact this
  have h4 : c * Real.log 4 = Real.pi * 16 := by
    have := h 4
    norm_num [thetaWeight] at this
    exact this
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog4] at h4
  have hpi : Real.pi = 0 := by nlinarith
  exact Real.pi_ne_zero hpi

end FormalDerivativeRiemann
