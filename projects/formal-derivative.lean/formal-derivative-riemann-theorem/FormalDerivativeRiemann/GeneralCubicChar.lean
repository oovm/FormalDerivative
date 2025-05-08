import FormalDerivativeRiemann.GeneralCubicL
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 任意三次模的统一二次特征 `χ_f(P)=η(Res(P,f))`

`GeneralCubicL` 的三点特征只对分裂模 `f=(X-a)(X-b)(X-c)` 定义。本文件给出
对任意多项式 `f` 都成立的统一写法

`χ_f(P) = η(Res(P,f))`，

并证明：

* `chiResC_one`、`chiResC_mul`：`χ_f(1)=1`、完全乘法（`f` 非常数）；
* `chiResC_split`：分裂模时与三点特征 `chiQCabc` 一致。

这为不可约/混合三次模的 L 闭合提供统一的特征定义；其点数读数所需的
范数—结式恒等式 `N_{k(β)/k}(r(β)) = ±Res(f,r)` 与仿射平面特征和仍在后续块。
-/

namespace FormalDerivativeRiemann

open Polynomial MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 任意模的二次特征：`χ_f(P)=η(Res(P,f))`（整数值）。 -/
noncomputable def chiRes (f : k[X]) (P : k[X]) : ℤ :=
  quadraticChar k (P.resultant f)

/-- 复值版本。 -/
noncomputable def chiResC (f : k[X]) (P : k[X]) : ℂ :=
  (chiRes f P : ℂ)

theorem chiResC_one (f : k[X]) : chiResC f 1 = 1 := by
  unfold chiResC chiRes
  simp

/-- 完全乘法（`f` 非常数，故 `Res(0,f)=0`）。 -/
theorem chiResC_mul (f P Q : k[X]) (hf : 0 < f.natDegree) :
    chiResC f (P * Q) = chiResC f P * chiResC f Q := by
  unfold chiResC chiRes
  by_cases hP : P = 0
  · subst hP
    simp [hf.ne']
  by_cases hQ : Q = 0
  · subst hQ
    simp [hf.ne']
  rw [natDegree_mul hP hQ, resultant_mul_left P Q f f.natDegree le_rfl, map_mul]
  push_cast
  ring

/-- 分裂模时的三点取值。 -/
theorem resultant_split (a b c : k) (P : k[X]) :
    P.resultant (Mabc a b c)
      = (-1) ^ P.natDegree * (P.eval a * P.eval b * P.eval c) := by
  have hprod : (∏ i : Fin 3, (X - C (![a, b, c] i) : k[X])) = Mabc a b c := by
    simp [Mabc, Fin.prod_univ_three]
  rw [← hprod, resultant_prod_right (s := Finset.univ) (f := P)
    (g := fun i : Fin 3 => (X - C (![a, b, c] i) : k[X])) P.natDegree le_rfl (by simp)]
  have hterm : ∀ i : Fin 3, P.resultant (X - C (![a, b, c] i) : k[X]) P.natDegree
      = (-1) ^ P.natDegree * P.eval (![a, b, c] i) := by
    intro i
    simpa using resultant_X_sub_C_right (f := P) (![a, b, c] i) (m := P.natDegree) le_rfl
  rw [Finset.prod_congr rfl (fun i _ => hterm i), Fin.prod_univ_three]
  have h3 : ((-1 : k) ^ P.natDegree) ^ 3 = (-1 : k) ^ P.natDegree := by
    have h2 : ((-1 : k) ^ P.natDegree) ^ 2 = 1 := by
      rw [← pow_mul]
      exact Even.neg_one_pow ⟨P.natDegree, by ring⟩
    calc ((-1 : k) ^ P.natDegree) ^ 3
        = ((-1 : k) ^ P.natDegree) ^ 2 * ((-1 : k) ^ P.natDegree) := by ring
      _ = 1 * ((-1 : k) ^ P.natDegree) := by rw [h2]
      _ = (-1 : k) ^ P.natDegree := one_mul _
  calc ((-1) ^ P.natDegree * P.eval (![a, b, c] 0))
        * ((-1) ^ P.natDegree * P.eval (![a, b, c] 1))
        * ((-1) ^ P.natDegree * P.eval (![a, b, c] 2))
      = ((-1 : k) ^ P.natDegree) ^ 3
          * (P.eval (![a, b, c] 0) * P.eval (![a, b, c] 1) * P.eval (![a, b, c] 2)) := by
          ring
    _ = (-1) ^ P.natDegree
          * (P.eval (![a, b, c] 0) * P.eval (![a, b, c] 1) * P.eval (![a, b, c] 2)) := by
          rw [h3]
    _ = (-1) ^ P.natDegree * (P.eval a * P.eval b * P.eval c) := by
          simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]

/-- 分裂模时统一特征与三点特征一致。 -/
theorem chiResC_split (a b c : k) (P : k[X]) :
    chiResC (Mabc a b c) P = chiQCabc a b c P := by
  unfold chiResC chiRes chiQCabc chiQabc
  rw [resultant_split]
  simp only [map_mul, map_pow]

end FormalDerivativeRiemann
