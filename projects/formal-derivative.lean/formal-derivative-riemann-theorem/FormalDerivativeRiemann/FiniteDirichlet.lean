import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import FormalDerivative.Algebra.MonoidAlgebra
import FormalDerivative.Foundation.PrimeMonoid

/-!
# 有限 Dirichlet 和上的形式导子实现

在正整数乘法幺半群代数 `ℝ[NatPos]` 上取权重 `ℓ(n) = log n`，
形式导子按基向量延拓为 `D_ℓ [n] = ℓ(n) • [n]`。

赋值 `Φ_s (∑ c_n [n]) = ∑ c_n n^(-s)` 把每个乘法符号送到 `n^(-s)`。
逐项求导给出

`Φ_s (D_ℓ F) = -∂_s Φ_s (F)`，

即 `ℓ = log` 恰好实现 `-∂/∂s`；负号来自 `d/ds n^(-s)`。

本文件只处理有限和，不涉及 `ζ` 的解析延拓、theta 提升或零点信息。
-/

namespace FormalDerivativeRiemann

open FormalDerivative

/-- 有限 Dirichlet 和的乘法权重：`ℓ(n) = log n`。 -/
noncomputable def dirichletWeight (n : NatPos) : ℝ :=
  Real.log (n.1 : ℝ)

/-- `log` 权重在正整数乘法上是加性的。 -/
theorem dirichletWeight_mul (a b : NatPos) :
    dirichletWeight (a * b) = dirichletWeight a + dirichletWeight b := by
  have hval : ((a * b).1 : ℝ) = (a.1 : ℝ) * (b.1 : ℝ) := by
    rw [show (a * b).1 = a.1 * b.1 from rfl]
    push_cast
    rfl
  have ha : (a.1 : ℝ) ≠ 0 := by exact_mod_cast a.2
  have hb : (b.1 : ℝ) ≠ 0 := by exact_mod_cast b.2
  simp only [dirichletWeight, hval]
  exact Real.log_mul ha hb

/-- 权重 `ℓ(n) = log n` 的形式导子。 -/
noncomputable def dirichletDerivation : WeightedEnd ℝ NatPos :=
  weightedDerivation dirichletWeight

/-- `dirichletDerivation` 满足 Leibniz 律。 -/
theorem dirichletDerivation_leibniz (f g : MonoidAlgebra ℝ NatPos) :
    dirichletDerivation (f * g) =
      dirichletDerivation f * g + f * dirichletDerivation g :=
  weightedDerivation_leibniz dirichletWeight dirichletWeight_mul f g

/-- 形式导子在单个乘法符号上的取值。 -/
@[simp] theorem dirichletDerivation_single (n : NatPos) (c : ℝ) :
    dirichletDerivation (MonoidAlgebra.single n c) =
      MonoidAlgebra.single n (c * Real.log (n.1 : ℝ)) := by
  simp [dirichletDerivation, dirichletWeight, weightedDerivation_single]

/-- 有限 Dirichlet 和赋值：`Φ_s (∑ c_n [n]) = ∑ c_n n^(-s)`。 -/
noncomputable def dirichletEval (s : ℝ) (F : MonoidAlgebra ℝ NatPos) : ℝ :=
  Finsupp.linearCombination ℝ (fun n : NatPos => (n.1 : ℝ) ^ (-s)) F.coeff

/-- 赋值对系数函数线性：加法。 -/
theorem dirichletEval_add (s : ℝ) (F G : MonoidAlgebra ℝ NatPos) :
    dirichletEval s (F + G) = dirichletEval s F + dirichletEval s G := by
  simp only [dirichletEval, MonoidAlgebra.coeff_add]
  exact
    (Finsupp.linearCombination ℝ (fun n : NatPos => (n.1 : ℝ) ^ (-s))).map_add
      F.coeff G.coeff

/-- 赋值对系数函数线性：标量。 -/
theorem dirichletEval_smul (s r : ℝ) (F : MonoidAlgebra ℝ NatPos) :
    dirichletEval s (r • F) = r * dirichletEval s F := by
  simp only [dirichletEval, MonoidAlgebra.coeff_smul]
  rw [map_smul]
  rfl

/-- 赋值在单个乘法符号上的取值。 -/
@[simp] theorem dirichletEval_of (s : ℝ) (m : NatPos) :
    dirichletEval s (MonoidAlgebra.of ℝ NatPos m) = (m.1 : ℝ) ^ (-s) := by
  simp [dirichletEval, MonoidAlgebra.of_apply]

/-- 有限 Dirichlet 和逐项求导：`∂_s Φ_s(F) = -Φ_s(D_ℓ F)`。 -/
theorem hasDerivAt_dirichletEval (s : ℝ) (F : MonoidAlgebra ℝ NatPos) :
    HasDerivAt (fun t => dirichletEval t F) (-dirichletEval s (dirichletDerivation F)) s := by
  induction F using MonoidAlgebra.induction_on with
  | of m =>
      have hm : (0 : ℝ) < (m.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero m.2
      have h :=
        (Real.hasStrictDerivAt_const_rpow hm (-s)).hasDerivAt.comp s (hasDerivAt_neg (x := s))
      have h' : HasDerivAt (fun t : ℝ => (m.1 : ℝ) ^ (-t))
          (-(Real.log (m.1 : ℝ) * (m.1 : ℝ) ^ (-s))) s := by
        convert h using 1
        · ext t
          rfl
        · ring
      simpa [dirichletEval, dirichletDerivation, dirichletWeight, MonoidAlgebra.of_apply,
        weightedDerivation_single, smul_eq_mul] using h'
  | add F G ihF ihG =>
      have h : HasDerivAt (fun t => dirichletEval t F + dirichletEval t G)
          (-dirichletEval s (dirichletDerivation F) +
            -dirichletEval s (dirichletDerivation G)) s :=
        ihF.add ihG
      simpa [dirichletEval_add, map_add, neg_add, add_comm] using h
  | smul r F ihF =>
      have h := ihF.const_mul r
      simpa [dirichletEval_smul, map_smul, smul_eq_mul, mul_neg] using h

/-- 精确比较式：`Φ_s(D_ℓ F) = -∂_s Φ_s(F)`。 -/
theorem dirichletEval_derivation (s : ℝ) (F : MonoidAlgebra ℝ NatPos) :
    dirichletEval s (dirichletDerivation F) = -deriv (fun t => dirichletEval t F) s := by
  rw [(hasDerivAt_dirichletEval s F).deriv]
  ring

/-- 单个乘法符号上的带符号交换式。 -/
theorem dirichletEval_derivation_single (s : ℝ) (n : NatPos) (c : ℝ) :
    dirichletEval s (dirichletDerivation (MonoidAlgebra.single n c)) =
      c * Real.log (n.1 : ℝ) * (n.1 : ℝ) ^ (-s) := by
  simp [dirichletEval, smul_eq_mul, mul_assoc]

end FormalDerivativeRiemann
