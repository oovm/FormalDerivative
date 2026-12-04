import FormalDerivativeRiemann.KummerPowerDimGen
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意 `m` 的结式范数（逻辑块 S58）

在 `Polynomial (F[X])` 中令 `f_D(Y)=Y^m-D(X)`。对任意 `u(X,Y)` 定义

`normM m D u := Res_Y(f_D(Y), u(X,Y))`，结果是 `F[X]` 中的多项式。

本块只建立与具体分量表示无关的通用事实：范数乘法性、系数纯量乘和
`Y`-常数多项式的公式。各分量的 `m` 列加权次数预算与非零性属于后续参数块，
不能由这些一般事实替代。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial

variable {F : Type*} [Field F]

/-- `Y^m-D(X)`，系数环为 `F[X]`。 -/
noncomputable def kummerPolyY (m : ℕ) (D : F[X]) : Polynomial (F[X]) :=
  Polynomial.X ^ m - Polynomial.C D

/-- 任意 `u(X,Y)` 对 `Y^m-D` 的结式范数。 -/
noncomputable def normM (m : ℕ) (D : F[X]) (u : Polynomial (F[X])) : F[X] :=
  resultant (kummerPolyY m D) u m u.natDegree

/-- `Y^m-D` 对 `Y` 的次数恰为 `m`（`m>0`）。 -/
theorem natDegree_kummerPolyY (m : ℕ) (hm : 0 < m) (D : F[X]) :
    (kummerPolyY m D).natDegree = m := by
  rw [kummerPolyY]
  have hdeg : (Polynomial.X ^ m : Polynomial (F[X])).natDegree = m := natDegree_X_pow m
  have hC : (Polynomial.C D : Polynomial (F[X])).natDegree = 0 := natDegree_C D
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> omega

/-- **非零多项式的范数乘法性**。零多项式的实际次数为 `0`，需另行约定。 -/
theorem normM_mul_of_ne_zero (m : ℕ) (hm : 0 < m) (D : F[X])
    {u v : Polynomial (F[X])} (hu : u ≠ 0) (hv : v ≠ 0) :
    normM m D (u * v) = normM m D u * normM m D v := by
  unfold normM
  have hdeg : (kummerPolyY m D).natDegree ≤ m := (natDegree_kummerPolyY m hm D).le
  have h := resultant_mul_right (kummerPolyY m D) u v m hdeg
  have huv : (u * v).natDegree = u.natDegree + v.natDegree := natDegree_mul hu hv
  rw [huv]
  exact h

/-- 底环非零纯量乘的范数公式：`Norm(cu)=c^m Norm(u)`。 -/
theorem normM_C_mul_of_ne_zero (m : ℕ) (D : F[X]) {c : F[X]} (hc : c ≠ 0)
    (u : Polynomial (F[X])) :
    normM m D (Polynomial.C c * u) = c ^ m * normM m D u := by
  unfold normM
  rw [natDegree_C_mul hc, resultant_C_mul_right]

/-- 沿 `eval x : F[X] → F` 映射后，`kummerPolyY` 变为 `Y^m-D(x)`。 -/
theorem map_kummerPolyY_eval (m : ℕ) (D : F[X]) (x : F) :
    (kummerPolyY m D).map (Polynomial.evalRingHom x)
      = Polynomial.X ^ m - Polynomial.C (D.eval x) := by
  rw [kummerPolyY, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  rfl

/-- **范数与底域求值交换**：`Norm(u)(x)` 等于在 `D(x)` 上对 `u(x,Y)` 取结式。 -/
theorem eval_normM (m : ℕ) (D : F[X]) (u : Polynomial (F[X])) (x : F) :
    (normM m D u).eval x
      = resultant (Polynomial.X ^ m - Polynomial.C (D.eval x) : F[X])
          (u.map (Polynomial.evalRingHom x)) m u.natDegree := by
  unfold normM
  have hmap := resultant_map_map (φ := Polynomial.evalRingHom x)
    (f := kummerPolyY m D) (g := u) (m := m) (n := u.natDegree)
  change (Polynomial.evalRingHom x) ((kummerPolyY m D).resultant u m u.natDegree) = _
  rw [← hmap, map_kummerPolyY_eval]

/-- `Y`-常数多项式 `C a` 的范数是 `a^m`。 -/
theorem normM_C (m : ℕ) (D : F[X]) (a : F[X]) :
    normM m D (Polynomial.C a) = a ^ m := by
  unfold normM
  rw [resultant_C_right]
  simp

end Kummer
end FormalDerivativeRiemann
