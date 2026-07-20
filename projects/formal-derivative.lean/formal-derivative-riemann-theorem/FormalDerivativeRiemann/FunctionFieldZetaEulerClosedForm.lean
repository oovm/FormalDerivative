import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import FormalDerivativeRiemann.ZetaClosedForm

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般函数域 Euler ζ 的闭式接口

Euler 乘积 `Z(u) = ∏_P (1 − u^{deg P})^{-1}` 的对数导数系数是

`eulerB F K r = Σ_{d | r} d · #P_d`。

本文件证明：只要存在有限带重数谱 `α : Multiset ℂ` 使

`eulerB r = q^r + 1 − Σ_{α ∈ s} α^r`（`r ≥ 1`），

则 Euler 侧幂级数恰为

`placeZetaSer = (∏_{α ∈ s} (1 − α u)) · (1 − u)^{-1} · (1 − q u)^{-1}`。

这正是把点数（Frobenius 迹）翻译成 ζ 函数分子多项式 `L(u)` 的形式步骤；
后续只需几何侧给出 `α` 的存在性与模长 `‖α‖ = √q`。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial PowerSeries Finset
open scoped BigOperators Polynomial RatFunc

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 几何级数的系数与基础引理 -/

@[simp]
theorem coeff_geomOne (n : ℕ) : PowerSeries.coeff n (geomOne : ℂ⟦X⟧) = 1 := by
  simp [geomOne]

@[simp]
theorem coeff_geomGeom (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (geomGeom c) = c ^ n := by
  simp [geomGeom]

@[simp]
theorem constantCoeff_geomOne : PowerSeries.constantCoeff (geomOne : ℂ⟦X⟧) = 1 := by
  simp [geomOne]

@[simp]
theorem constantCoeff_geomGeom (c : ℂ) :
    PowerSeries.constantCoeff (geomGeom c) = 1 := by
  simp [geomGeom]

/-- `Gs c` 与系数形式 `geomGeom c` 相同。 -/
theorem Gs_eq_geomGeom (c : ℂ) : Gs c = (geomGeom c : ℂ⟦X⟧) := by
  ext n
  simp [geomGeom]

/-- `geomGeom c · (1 − c u) = 1`。 -/
theorem geomGeom_mul_one_sub (c : ℂ) :
    geomGeom c * (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧) = 1 := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧) ≠ 0 := by
    simp
  rw [geomGeom_eq_inv, mul_comm]
  exact PowerSeries.mul_inv_cancel _ hc

/-- `geomGeom c` 的导数。 -/
theorem derivative_geomGeom (c : ℂ) :
    d⁄dX (geomGeom c) = (PowerSeries.C c * geomGeom c) * geomGeom c := by
  have h := derivative_Gs c
  rw [Gs_eq_geomGeom c] at h
  simpa [pow_two, mul_assoc] using h

/-- 乘积求导的一般形式。 -/
theorem derivative_mul (f g : ℂ⟦X⟧) :
    d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  simpa [smul_eq_mul] using Derivation.leibniz (D := d⁄dX) f g

/-- 两个解同一线性微分方程的函数之积仍解以系数相加的方程。 -/
theorem derivative_mul_of_derivative_eq {a b f g : ℂ⟦X⟧}
    (hf : d⁄dX f = a * f) (hg : d⁄dX g = b * g) :
    d⁄dX (f * g) = (a + b) * (f * g) := by
  rw [derivative_mul, hf, hg]
  ring

/-! ## Euler 分子多项式 -/

/-- 由带重数特征谱组装 Euler 分子：`L(u) = ∏_{α ∈ s} (1 − α u)`。 -/
noncomputable def eulerNumerator (s : Multiset ℂ) : ℂ⟦X⟧ :=
  (s.map fun c => 1 - PowerSeries.C c * PowerSeries.X).prod

theorem eulerNumerator_cons (a : ℂ) (s : Multiset ℂ) :
    eulerNumerator (a ::ₘ s) =
      (1 - PowerSeries.C a * PowerSeries.X) * eulerNumerator s := by
  simp [eulerNumerator]

@[simp]
theorem constantCoeff_eulerNumerator (s : Multiset ℂ) :
    PowerSeries.constantCoeff (eulerNumerator s) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerNumerator]
  | cons a s ih => rw [eulerNumerator_cons, map_mul]; simp [ih]

/-- Euler 分子的对数导数 `L'/L = −Σ α/(1 − α u)`，求和保留重数。 -/
theorem derivative_eulerNumerator (s : Multiset ℂ) :
    d⁄dX (eulerNumerator s) =
      eulerNumerator s * (-(s.map fun c => PowerSeries.C c * geomGeom c).sum) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [eulerNumerator]
  | cons a s ih =>
      have hfactor : d⁄dX (1 - PowerSeries.C a * PowerSeries.X : ℂ⟦X⟧)
          = -(PowerSeries.C a) := derivative_one_sub_C_mul_X a
      rw [eulerNumerator_cons, derivative_mul, ih, hfactor]
      rw [Multiset.map_cons, Multiset.sum_cons]
      set P : ℂ⟦X⟧ := eulerNumerator s with hP
      set S : ℂ⟦X⟧ := (s.map fun c => PowerSeries.C c * geomGeom c).sum with hS
      have hcancel :
          PowerSeries.C a * geomGeom a * (1 - PowerSeries.C a * PowerSeries.X : ℂ⟦X⟧)
            = PowerSeries.C a := by
        rw [mul_assoc, geomGeom_mul_one_sub, mul_one]
      have hCPA :
          (PowerSeries.C a * geomGeom a)
              * ((1 - PowerSeries.C a * PowerSeries.X) * P)
            = PowerSeries.C a * P := by
        rw [← mul_assoc, hcancel]
      have hmain : P * (-(PowerSeries.C a)) =
          (1 - PowerSeries.C a * PowerSeries.X) * P
            * (-(PowerSeries.C a * geomGeom a)) := by
        calc
          P * (-(PowerSeries.C a)) = -(PowerSeries.C a * P) := by ring
          _ = -((PowerSeries.C a * geomGeom a)
                * ((1 - PowerSeries.C a * PowerSeries.X) * P)) := by
                rw [hCPA]
          _ = (1 - PowerSeries.C a * PowerSeries.X) * P
                * (-(PowerSeries.C a * geomGeom a)) := by ring
      rw [hmain]
      ring

/-! ## 对数导数系数序列的闭式识别 -/

/-- 若 `eulerB r = q^r + 1 − Σ α^r`，则 Euler 对数导数级数取闭式。 -/
theorem placeLogDerivShift_eq_of_eigen {s : Multiset ℂ}
    (h : ∀ r : ℕ, 1 ≤ r →
      eulerB F K r = (Fintype.card F : ℂ) ^ r + 1 - (s.map fun c => c ^ r).sum) :
    placeLogDerivShift F K =
      geomOne + PowerSeries.C (Fintype.card F : ℂ) * geomGeom (Fintype.card F : ℂ)
        - (s.map fun c => PowerSeries.C c * geomGeom c).sum := by
  ext n
  rw [placeLogDerivShift, PowerSeries.coeff_mk]
  rw [h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))]
  simp only [map_add, map_sub, map_multiset_sum, PowerSeries.coeff_C_mul,
    coeff_geomOne, coeff_geomGeom]
  have hq : (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ n
      = (Fintype.card F : ℂ) ^ (n + 1) := by
    rw [mul_comm, pow_succ]
  change (Fintype.card F : ℂ) ^ (n + 1) + 1 - (s.map fun c => c ^ (n + 1)).sum =
    1 + (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ n -
      ((s.map fun c => PowerSeries.C c * geomGeom c).map (PowerSeries.coeff n)).sum
  have hcoeff :
      ((s.map fun c => PowerSeries.C c * geomGeom c).map (PowerSeries.coeff n)).sum =
        (s.map fun c => c * c ^ n).sum := by
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  have hsum : (s.map fun c => c * c ^ n).sum = (s.map fun c => c ^ (n + 1)).sum := by
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    rw [mul_comm, pow_succ]
  rw [hcoeff, hq, hsum]
  ring

/-- **Euler ζ 的闭式**：存在特征值使对数导数匹配时，
`placeZetaSer = L(u) · (1−u)^{-1} · (1−qu)^{-1}`。 -/
theorem placeZetaSer_eq_eulerClosedForm {s : Multiset ℂ}
    (h : ∀ r : ℕ, 1 ≤ r →
      eulerB F K r = (Fintype.card F : ℂ) ^ r + 1 - (s.map fun c => c ^ r).sum) :
    placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ) := by
  classical
  set q : ℂ := (Fintype.card F : ℂ) with hq
  set aNum : ℂ⟦X⟧ := -(s.map fun c => PowerSeries.C c * geomGeom c).sum with haNum
  set S : ℂ⟦X⟧ := geomOne + PowerSeries.C q * geomGeom q + aNum with hS
  have hshift : placeLogDerivShift F K = S := by
    rw [placeLogDerivShift_eq_of_eigen F K h]
    simp only [S, aNum]
    ring
  have hnum : d⁄dX (eulerNumerator s) = aNum * eulerNumerator s := by
    rw [derivative_eulerNumerator, ← haNum, mul_comm]
  have hone : d⁄dX (geomOne : ℂ⟦X⟧) = geomOne * geomOne := deriv_geomOne
  have hprod1 : d⁄dX (eulerNumerator s * geomOne)
      = (aNum + geomOne) * (eulerNumerator s * geomOne) :=
    derivative_mul_of_derivative_eq hnum hone
  have hprod2 : d⁄dX (eulerNumerator s * geomOne * geomGeom q)
      = (aNum + geomOne + PowerSeries.C q * geomGeom q)
        * (eulerNumerator s * geomOne * geomGeom q) :=
    derivative_mul_of_derivative_eq hprod1 (derivative_geomGeom q)
  have hclosed : d⁄dX (eulerNumerator s * geomOne * geomGeom q)
      = S * (eulerNumerator s * geomOne * geomGeom q) := by
    rw [hprod2]
    congr 1
    simp only [S]
    ring
  refine eq_of_derivative_eq_mul (g := S) ?_ hclosed ?_
  · rw [derivative_placeZetaSer, hshift]
  · rw [constantCoeff_placeZetaSer]
    simp [constantCoeff_eulerNumerator]

/-- **从 ζ 的有理分子反向读出 Frobenius 迹**。

若已知 `Z=L_s(u)/((1-u)(1-qu))`，则 `uZ'/Z` 的系数必为
`q^r+1−Σα^r`。这避免了先经 Newton 恒等式转换。 -/
theorem eulerB_eq_eigen_of_placeZetaSer_eq_closedForm {s : Multiset ℂ}
    (hZ : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ)) :
    ∀ r : ℕ, 1 ≤ r →
      eulerB F K r = (Fintype.card F : ℂ) ^ r + 1 - (s.map fun c => c ^ r).sum := by
  classical
  set q : ℂ := (Fintype.card F : ℂ) with hq
  set aNum : ℂ⟦X⟧ := -(s.map fun c => PowerSeries.C c * geomGeom c).sum with haNum
  set S : ℂ⟦X⟧ := geomOne + PowerSeries.C q * geomGeom q + aNum with hS
  have hnum : d⁄dX (eulerNumerator s) = aNum * eulerNumerator s := by
    rw [derivative_eulerNumerator, ← haNum, mul_comm]
  have hone : d⁄dX (geomOne : ℂ⟦X⟧) = geomOne * geomOne := deriv_geomOne
  have hprod1 : d⁄dX (eulerNumerator s * geomOne)
      = (aNum + geomOne) * (eulerNumerator s * geomOne) :=
    derivative_mul_of_derivative_eq hnum hone
  have hprod2 : d⁄dX (eulerNumerator s * geomOne * geomGeom q)
      = (aNum + geomOne + PowerSeries.C q * geomGeom q)
        * (eulerNumerator s * geomOne * geomGeom q) :=
    derivative_mul_of_derivative_eq hprod1 (derivative_geomGeom q)
  have hclosed : d⁄dX (eulerNumerator s * geomOne * geomGeom q)
      = S * (eulerNumerator s * geomOne * geomGeom q) := by
    rw [hprod2]
    congr 1
    simp only [S]
    ring
  have hshift : placeLogDerivShift F K = S := by
    have hderiv : d⁄dX (placeZetaSer F K) = S * placeZetaSer F K := by
      rw [hZ]
      exact hclosed
    have hZunit : placeZetaSer F K ≠ 0 := by
      intro hzero
      have hc := congrArg PowerSeries.constantCoeff hzero
      rw [constantCoeff_placeZetaSer] at hc
      simp at hc
    apply mul_right_cancel₀ hZunit
    rw [← derivative_placeZetaSer, hderiv]
  intro r hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hcoeff := congrArg (PowerSeries.coeff n) hshift
  rw [placeLogDerivShift, PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff]
  simp only [S, aNum, map_add, map_neg, map_multiset_sum, PowerSeries.coeff_C_mul,
    coeff_geomOne, coeff_geomGeom]
  change 1 + q * q ^ n -
    ((s.map fun c => PowerSeries.C c * geomGeom c).map (PowerSeries.coeff n)).sum =
      q ^ (n + 1) + 1 - (s.map fun c => c ^ (n + 1)).sum
  have hcoeffSum :
      ((s.map fun c => PowerSeries.C c * geomGeom c).map (PowerSeries.coeff n)).sum =
        (s.map fun c => c * c ^ n).sum := by
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  have hpow : (s.map fun c => c * c ^ n).sum = (s.map fun c => c ^ (n + 1)).sum := by
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    rw [mul_comm, pow_succ]
  rw [hcoeffSum, hpow]
  have hqpow : q * q ^ n = q ^ (n + 1) := by rw [pow_succ]; ring
  rw [hqpow]
  ring

/-! ## Euler ζ 的系数递推 -/

/-- **系数递推**：`(n+1) · [u^{n+1}] Z = Σ_{i+j=n} eulerB(i+1) · [u^j] Z`。
这是把逐层点数 `eulerB` 翻译成 ζ 系数的基本恒等式。 -/
theorem coeff_succ_placeZetaSer (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) (placeZetaSer F K)
      = ∑ q ∈ Finset.antidiagonal n,
          eulerB F K (q.1 + 1) * PowerSeries.coeff q.2 (placeZetaSer F K) := by
  have h := congrArg (PowerSeries.coeff n) (derivative_placeZetaSer F K)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h
  have hshift : ∀ m : ℕ,
      PowerSeries.coeff m (placeLogDerivShift F K) = eulerB F K (m + 1) := by
    intro m
    rw [placeLogDerivShift, PowerSeries.coeff_mk]
  simp only [hshift] at h
  rw [mul_comm] at h
  simpa using h

end GeneralFunctionField
end FormalDerivativeRiemann
