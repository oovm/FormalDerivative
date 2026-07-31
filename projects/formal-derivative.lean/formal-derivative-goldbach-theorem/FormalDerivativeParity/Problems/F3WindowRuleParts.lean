import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum.Prime
import FormalDerivativeParity.Problems.F3TemplateIrreducible
import FormalDerivativeParity.Problems.F3WindowSextic

/-!
# §7.1 选择规则的算术零件

18 号蓝图 §7.1 的规则要把模板从中心坐标搬回目标并把 $H^3$ 拆成两段。
本模块交付三个可复用的算术事实（在 $\\mathbb F_3$ 上）：

* `zmod3_cube`：$b^3=b$（Frobenius，$b\\in\\mathbb F_3$）；
* `add_pow_three`：$(u+v)^3=u^3+v^3$（特征三的二项式塌缩）；
* `A5_add_Q0` / `B5_add_Q1` / `A5_add_Q2`：模板与目标在中心坐标下的拼合恒等式
  $x^6+b=P_b+Q_b$。

拼合恒等式经 $\\mathbb Z[X]$ 上带 $3e$ 误差项的恒等式传送（与见证块同一路线）。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- 特征三下 $b^3=b$。 -/
theorem zmod3_cube_self (b : ZMod 3) : b ^ 3 = b := by
  have h : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
  have hv : b.val < 3 := ZMod.val_lt b
  rw [h]
  have h0 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · rw [h0, Nat.cast_zero]; decide
  · rw [h1, Nat.cast_one]; decide
  · rw [h2, Nat.cast_ofNat]; decide

/-- 特征三的二项式塌缩：$(u+v)^3=u^3+v^3$。 -/
theorem add_pow_three (u v : (ZMod 3)[X]) : (u + v) ^ 3 = u ^ 3 + v ^ 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  simpa using add_pow_char (R := (ZMod 3)[X]) (p := 3) u v

/-- $A_5+Q_0=x^6$。 -/
theorem A5_add_Q0 : A5 + Q0 = (X ^ 6 : (ZMod 3)[X]) := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) +
      (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      X ^ 6 + 3 * (1 + X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_X, h3map, zero_mul,
    add_zero] at hm
  simpa [A5, Q0] using hm

/-- $B_5+Q_1=x^6+1$。 -/
theorem B5_add_Q1 : B5 + Q1 = (X ^ 6 + 1 : (ZMod 3)[X]) := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) +
      (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      X ^ 6 + 1 + 3 * (1 + X + X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_X, h3map, zero_mul,
    add_zero] at hm
  simpa [B5, Q1] using hm

/-- $A_5+Q_2=x^6+2$。 -/
theorem A5_add_Q2 : A5 + Q2 = (X ^ 6 + 2 : (ZMod 3)[X]) := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) +
      (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      X ^ 6 + 2 + 3 * (X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_zero,
    Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_X, h3map, zero_mul,
    add_zero] at hm
  simpa [A5, Q2] using hm

end FormalDerivativeParity

