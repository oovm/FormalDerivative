import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import FormalDerivativeParity.Problems.PolynomialCubeDerivative
import FormalDerivativeParity.Problems.AdditiveObstruction

/-!
# 交叉项 $J_F(P)=P'Q-PQ'$：立方扰动层上的坐标，不是约束

固定 $\mathbb F_3[T]$。对 $P+Q=F$ 记
$$W(P,Q)=P'Q-PQ',\qquad J_F(P)=W(P,F-P)=FP'-F'P .$$
立方扰动层取 $(P,Q)\mapsto(P+U^3,\ Q-U^3)$。特征三下 $(U^3)'=0$，故两端导数
在整层上不变；$J$ 的变化恰为
$$J_F(P+U^3)-J_F(P)=-F'U^3 .$$

本模块把该观察做成定理，并给出对照目标
$$F_0=T^{3k}-T^{3k-3}=T^{3k-3}(T-1)^3,\qquad
  F_1=T^{3k}-T^{3k-1}=T^{3k-1}(T-1).$$
二者在 $k\ge2$ 时支撑相同（$\{T,T-1\}$）、同为 $T^{3k-3}$ 的倍数（低窗计数一致），但
$$F_0'=0,\qquad F_1'=T^{3k-2}\ne0 .$$
结论是一个二分：

* `crossTerm_layer_invariant` / `targetZero_layer_blind`：$F_0$（以及任何立方
  目标 $H^3$，见 `crossTerm_layer_blind_of_cube`）上，$J$ 在整层上是**常值**；
* `crossTerm_layer_injective` / `targetOne_layer_injective`：$F_1$ 上，$J$ 在层上
  是**单射**，层内两个候选给出同一交叉项当且仅当扰动相同。

两种情形都不提供层内约束：常值时没有筛选力；单射时 $J$ 只是扰动的重编码
（给定 $P'$ 后 $J$ 与 $P$ 互相决定，`eq_of_derivative_eq_of_crossTerm_eq`）。
在目标根处 $J(a)=-F'(a)P(a)$：重根处恒为零，单根处对不可约端自动非零
（`crossTerm_eval_ne_zero_of_simple_root`）。因此交叉项不能排除任何分解类型；
本模块执行这一检验，不进入主攻。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

noncomputable section

/-! ## 交叉项的计算规则（任意交换环） -/

section Calculus

variable {R : Type*} [CommRing R]

/-- 两端交叉项（Wronskian）：$W(P,Q)=P'Q-PQ'$。 -/
def crossTerm (P Q : R[X]) : R[X] := P.derivative * Q - P * Q.derivative

/-- 双线性展开。 -/
theorem crossTerm_add_add (P₁ P₂ Q₁ Q₂ : R[X]) :
    crossTerm (P₁ + P₂) (Q₁ + Q₂) =
      crossTerm P₁ Q₁ + crossTerm P₁ Q₂ + crossTerm P₂ Q₁ + crossTerm P₂ Q₂ := by
  unfold crossTerm
  rw [derivative_add, derivative_add]
  ring

/-- 反对称的自配对：$W(P,P)=0$。 -/
theorem crossTerm_self (P : R[X]) : crossTerm P P = 0 := by
  unfold crossTerm
  ring

/-- 和固定时交叉项只依赖第一端：$J_F(P)=FP'-F'P$。 -/
theorem crossTerm_sub (P F : R[X]) :
    crossTerm P (F - P) = F * P.derivative - F.derivative * P := by
  unfold crossTerm
  rw [derivative_sub]
  ring

/-! ## 立方扰动下的变化 -/

section CharThree

variable [CharP R 3]

/-- 左端取立方：$W(U^3,Q)=-U^3Q'$。 -/
theorem crossTerm_cube_left (U Q : R[X]) :
    crossTerm (U ^ 3) Q = -(U ^ 3 * Q.derivative) := by
  unfold crossTerm
  rw [derivative_cube, zero_mul, zero_sub]

/-- 右端取立方：$W(P,U^3)=U^3P'$。 -/
theorem crossTerm_cube_right (P U : R[X]) :
    crossTerm P (U ^ 3) = U ^ 3 * P.derivative := by
  unfold crossTerm
  rw [derivative_cube, mul_zero, sub_zero]
  ring

/-- **立方扰动下的交叉项**：$W(P+U^3,Q-U^3)=W(P,Q)-U^3(P'+Q')$。 -/
theorem crossTerm_shift_cube (P Q U : R[X]) :
    crossTerm (P + U ^ 3) (Q - U ^ 3) =
      crossTerm P Q - U ^ 3 * (P.derivative + Q.derivative) := by
  unfold crossTerm
  rw [derivative_add, derivative_sub, derivative_cube]
  ring

/-- **层形式**：保持和 $F$ 时，扰动只通过 $-U^3F'$ 改变交叉项。 -/
theorem crossTerm_layer (F P U : R[X]) :
    crossTerm (P + U ^ 3) (F - (P + U ^ 3)) =
      crossTerm P (F - P) - U ^ 3 * F.derivative := by
  rw [show F - (P + U ^ 3) = F - P - U ^ 3 from by rw [sub_sub]]
  rw [crossTerm_shift_cube, derivative_sub]
  ring

/-- 导数为零的目标：整层的交叉项都相同。 -/
theorem crossTerm_layer_invariant (F P : R[X]) (hF : F.derivative = 0) (U V : R[X]) :
    crossTerm (P + U ^ 3) (F - (P + U ^ 3)) =
      crossTerm (P + V ^ 3) (F - (P + V ^ 3)) := by
  rw [crossTerm_layer, crossTerm_layer, hF]
  ring

/-- **立方目标上交叉项全盲**：$F=H^3$ 时任意立方层上 $J$ 都取同值。 -/
theorem crossTerm_layer_blind_of_cube (H P U V : (ZMod 3)[X]) :
    crossTerm (P + U ^ 3) (H ^ 3 - (P + U ^ 3)) =
      crossTerm (P + V ^ 3) (H ^ 3 - (P + V ^ 3)) := by
  have hH : (H ^ 3 : (ZMod 3)[X]).derivative = 0 := derivative_cube H
  exact crossTerm_layer_invariant (H ^ 3) P hH U V

section Domain

variable [NoZeroDivisors R]

/-- **导数非零时交叉项在层上单射**：它唯一记录扰动。 -/
theorem crossTerm_layer_injective (F P : R[X]) (hF : F.derivative ≠ 0) :
    Function.Injective (fun U : R[X] => crossTerm (P + U ^ 3) (F - (P + U ^ 3))) := by
  intro U V h
  simp only [] at h
  rw [crossTerm_layer, crossTerm_layer] at h
  have hmul : U ^ 3 * F.derivative = V ^ 3 * F.derivative := by
    have halign : U ^ 3 * F.derivative - V ^ 3 * F.derivative =
        (crossTerm P (F - P) - V ^ 3 * F.derivative) -
          (crossTerm P (F - P) - U ^ 3 * F.derivative) := by ring
    have hzero : U ^ 3 * F.derivative - V ^ 3 * F.derivative = 0 := by
      rw [halign, ← h, sub_self]
    exact sub_eq_zero.mp hzero
  have hcube : U ^ 3 = V ^ 3 := mul_right_cancel₀ hF hmul
  have hzero : (U - V) ^ 3 = 0 := by
    rw [sub_pow_char, hcube, sub_self]
  have h2 : (U - V) * (U - V) ^ 2 = 0 := by
    rw [← pow_succ']
    exact hzero
  rcases mul_eq_zero.mp h2 with h' | h'
  · exact sub_eq_zero.mp h'
  · have h3 : (U - V) * (U - V) = 0 := by simpa [pow_two] using h'
    rcases mul_eq_zero.mp h3 with h'' | h''
    · exact sub_eq_zero.mp h''
    · exact sub_eq_zero.mp h''

/-- 层内交叉项相等当且仅当扰动相等（$F'\ne0$）。 -/
theorem crossTerm_layer_eq_iff (F P : R[X]) (hF : F.derivative ≠ 0) (U V : R[X]) :
    crossTerm (P + U ^ 3) (F - (P + U ^ 3)) =
      crossTerm (P + V ^ 3) (F - (P + V ^ 3)) ↔ U = V :=
  ⟨fun h => crossTerm_layer_injective F P hF h, fun h => by rw [h]⟩

end Domain

end CharThree

end Calculus

section Recode

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- **交叉项是候选的重编码，不是约束**：给定 $P'$ 后，$J$ 完全决定 $P$。 -/
theorem eq_of_derivative_eq_of_crossTerm_eq {F P₁ P₂ : R[X]}
    (hder : P₁.derivative = P₂.derivative)
    (hJ : crossTerm F P₁ = crossTerm F P₂) (hF : F.derivative ≠ 0) : P₁ = P₂ := by
  unfold crossTerm at hJ
  rw [hder] at hJ
  have hzero : F.derivative * (P₁ - P₂) = 0 := by
    have hlin : F.derivative * (P₁ - P₂) =
        (F.derivative * P₁ - F * P₂.derivative) -
          (F.derivative * P₂ - F * P₂.derivative) := by ring
    rw [hlin, hJ, sub_self]
  rcases mul_eq_zero.mp hzero with h' | h'
  · exact absurd h' hF
  · exact sub_eq_zero.mp h'

end Recode

/-! ## 对照目标 $F_0$ 与 $F_1$ -/

section Targets

/-- 对照目标 $F_0=T^{3k}-T^{3k-3}=T^{3k-3}(T-1)^3$（立方）。 -/
def targetZero (k : ℕ) : (ZMod 3)[X] := X ^ (3 * k) - X ^ (3 * k - 3)

/-- 对照目标 $F_1=T^{3k}-T^{3k-1}=T^{3k-1}(T-1)$（非立方）。 -/
def targetOne (k : ℕ) : (ZMod 3)[X] := X ^ (3 * k) - X ^ (3 * k - 1)

/-- $F_0$ 是立方：$T^{3k}-T^{3k-3}=(T^{k-1}(T-1))^3$。 -/
theorem targetZero_eq_cube (k : ℕ) (hk : 1 ≤ k) :
    targetZero k = (X ^ (k - 1) * (X - 1)) ^ 3 := by
  have hcube : ((X - 1) ^ 3 : (ZMod 3)[X]) = X ^ 3 - 1 := by
    rw [show (X - 1 : (ZMod 3)[X]) = X + (-1) by ring, add_cube]
    ring
  have hkm : (k - 1) * 3 = 3 * k - 3 := by omega
  rw [targetZero, mul_pow, ← pow_mul, hcube, hkm, mul_sub, mul_one, ← pow_add,
    show 3 * k - 3 + 3 = 3 * k from by omega]

/-- $F_0'=0$：立方目标的导数消失。 -/
theorem targetZero_derivative (k : ℕ) (hk : 1 ≤ k) :
    (targetZero k).derivative = 0 := by
  rw [targetZero_eq_cube k hk, derivative_cube]

/-- $F_1'=T^{3k-2}$：非立方目标的导数不消失。 -/
theorem targetOne_derivative (k : ℕ) (hk : 1 ≤ k) :
    (targetOne k).derivative = X ^ (3 * k - 2) := by
  rw [targetOne, derivative_sub, derivative_X_pow, derivative_X_pow,
    show 3 * k - 1 - 1 = 3 * k - 2 from by omega]
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have h0 : (Polynomial.C (((3 * k : ℕ) : ZMod 3)) : (ZMod 3)[X]) = 0 := by
    have hcast : ((3 * k : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_mul, h3, zero_mul]
    rw [hcast, Polynomial.C_0]
  have h1 : (Polynomial.C (((3 * k - 1 : ℕ) : ZMod 3)) : (ZMod 3)[X]) = -1 := by
    have hcast : ((3 * k - 1 : ℕ) : ZMod 3) = -1 := by
      have hk1 : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
      rw [hk1, Nat.cast_add, Nat.cast_mul, h3, zero_mul, zero_add]
      decide
    rw [hcast, map_neg, Polynomial.C_1]
  rw [h0, h1]
  ring

/-- $F_1$ 在 $1$ 处为零（$1$ 是单根）。 -/
theorem targetOne_eval_one (k : ℕ) : (targetOne k).eval 1 = 0 := by
  rw [targetOne]
  simp

/-- $F_0$ 在 $1$ 处为零（$1$ 是三重根）。 -/
theorem targetZero_eval_one (k : ℕ) : (targetZero k).eval 1 = 0 := by
  rw [targetZero]
  simp

/-- $F_1$ 在 $0$ 处为零（$0$ 是 $3k-1\ge2$ 重根）。 -/
theorem targetOne_eval_zero (k : ℕ) (hk : 1 ≤ k) : (targetOne k).eval 0 = 0 := by
  have hpos : 3 * k - 1 ≠ 0 := by omega
  rw [targetOne]
  simp [hpos]; omega

/-- $F_0$ 在 $0$ 处为零（$0$ 是 $3k-3\ge3$ 重根，$k\ge2$）。 -/
theorem targetZero_eval_zero (k : ℕ) (hk : 2 ≤ k) : (targetZero k).eval 0 = 0 := by
  have hpos : 3 * k - 3 ≠ 0 := by omega
  rw [targetZero]
  simp [hpos]; omega

/-- 两个目标都模 $T^{3k-3}$ 同余（同为零）：低窗计数一致。 -/
theorem targetZero_dvd (k : ℕ) (hk : 1 ≤ k) :
    (X ^ (3 * k - 3) : (ZMod 3)[X]) ∣ targetZero k := by
  refine ⟨X ^ 3 - 1, ?_⟩
  rw [targetZero, mul_sub, mul_one, ← pow_add,
    show 3 * k - 3 + 3 = 3 * k from by omega]

/-- $F_1$ 同样被 $T^{3k-3}$ 整除：与 $F_0$ 落在同一低窗。 -/
theorem targetOne_dvd (k : ℕ) (hk : 1 ≤ k) :
    (X ^ (3 * k - 3) : (ZMod 3)[X]) ∣ targetOne k := by
  refine ⟨X ^ 3 - X ^ 2, ?_⟩
  have h1 : 3 * k - 3 + 3 = 3 * k := by omega
  have h2 : 3 * k - 3 + 2 = 3 * k - 1 := by omega
  have hmul : (X : (ZMod 3)[X]) ^ (3 * k - 3) * (X ^ 3 - X ^ 2) =
      X ^ (3 * k) - X ^ (3 * k - 1) := by
    rw [mul_sub,
      show (X : (ZMod 3)[X]) ^ (3 * k - 3) * X ^ 3 = X ^ (3 * k - 3 + 3) from
        (pow_add X (3 * k - 3) 3).symm,
      show (X : (ZMod 3)[X]) ^ (3 * k - 3) * X ^ 2 = X ^ (3 * k - 3 + 2) from
        (pow_add X (3 * k - 3) 2).symm,
      h1, h2]
  rw [targetOne]
  exact hmul.symm

/-- **$F_0$ 上的层盲性**：$J$ 在整个立方层上取同值。 -/
theorem targetZero_layer_blind (k : ℕ) (hk : 1 ≤ k) (P U V : (ZMod 3)[X]) :
    crossTerm (P + U ^ 3) (targetZero k - (P + U ^ 3)) =
      crossTerm (P + V ^ 3) (targetZero k - (P + V ^ 3)) :=
  crossTerm_layer_invariant (targetZero k) P (targetZero_derivative k hk) U V

/-- **$F_1$ 上的层单射**：$J$ 一一记录扰动，层内无重复值。 -/
theorem targetOne_layer_injective (k : ℕ) (hk : 1 ≤ k) (P : (ZMod 3)[X]) :
    Function.Injective (fun U : (ZMod 3)[X] =>
      crossTerm (P + U ^ 3) (targetOne k - (P + U ^ 3))) := by
  refine crossTerm_layer_injective (targetOne k) P ?_
  rw [targetOne_derivative k hk]
  exact (monic_X.pow (3 * k - 2)).ne_zero

/-- $F_1$ 层内交叉项相等当且仅当扰动相等。 -/
theorem targetOne_layer_eq_iff (k : ℕ) (hk : 1 ≤ k) (P U V : (ZMod 3)[X]) :
    crossTerm (P + U ^ 3) (targetOne k - (P + U ^ 3)) =
      crossTerm (P + V ^ 3) (targetOne k - (P + V ^ 3)) ↔ U = V :=
  ⟨fun h => targetOne_layer_injective k hk P h, fun h => by rw [h]⟩

/-! ## 目标根处的交叉项 -/

/-- 在目标根 $a$ 处，交叉项等于 $-F'(a)P(a)$。 -/
theorem crossTerm_sub_eval_of_root {F P : (ZMod 3)[X]} {a : ZMod 3}
    (hF : F.eval a = 0) :
    (crossTerm P (F - P)).eval a = -(F.derivative.eval a) * P.eval a := by
  rw [crossTerm_sub]
  simp only [eval_sub, eval_mul, hF, zero_mul, zero_sub]
  ring

/-- $F_1$ 的单根 $1$ 处：$J=-P(1)$。 -/
theorem targetOne_crossTerm_eval_one (k : ℕ) (hk : 1 ≤ k) (P : (ZMod 3)[X]) :
    (crossTerm P (targetOne k - P)).eval 1 = - P.eval 1 := by
  rw [crossTerm_sub_eval_of_root (targetOne_eval_one k), targetOne_derivative k hk]
  simp

/-- $F_1$ 的重根 $0$ 处：$J=0$ 恒成立，不携带信息。 -/
theorem targetOne_crossTerm_eval_zero (k : ℕ) (hk : 1 ≤ k) (P : (ZMod 3)[X]) :
    (crossTerm P (targetOne k - P)).eval 0 = 0 := by
  rw [crossTerm_sub_eval_of_root (targetOne_eval_zero k hk), targetOne_derivative k hk]
  have hpos : 3 * k - 2 ≠ 0 := by omega
  simp [hpos]

/-- 简单根处的交叉项对不可约端自动非零。 -/
theorem crossTerm_eval_ne_zero_of_simple_root {F P : (ZMod 3)[X]} {a : ZMod 3}
    (hF : F.eval a = 0) (hF' : F.derivative.eval a ≠ 0) (hP : P.eval a ≠ 0) :
    (crossTerm P (F - P)).eval a ≠ 0 := by
  rw [crossTerm_sub_eval_of_root hF]
  exact mul_ne_zero (neg_ne_zero.mpr hF') hP

/-- **$F_1$ 的单根值不含约束**：不可约端在 $1$ 处自动非零。 -/
theorem targetOne_crossTerm_eval_one_ne_zero (k : ℕ) (hk : 1 ≤ k) {P : (ZMod 3)[X]}
    (hP : Irreducible P) (hdP : 1 < P.natDegree) :
    (crossTerm P (targetOne k - P)).eval 1 ≠ 0 := by
  refine crossTerm_eval_ne_zero_of_simple_root (targetOne_eval_one k) ?_
    (no_root_of_irreducible hP hdP 1)
  rw [targetOne_derivative k hk]
  simp

/-- **$F_0$ 的两个根值都恒为零**：立方目标的交叉项在支撑处不携带信息。 -/
theorem targetZero_crossTerm_eval_zero (k : ℕ) (hk : 2 ≤ k) (P : (ZMod 3)[X]) :
    (crossTerm P (targetZero k - P)).eval 0 = 0 ∧
      (crossTerm P (targetZero k - P)).eval 1 = 0 := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · rw [crossTerm_sub_eval_of_root (targetZero_eval_zero k hk),
      targetZero_derivative k hk1]
    simp
  · rw [crossTerm_sub_eval_of_root (targetZero_eval_one k),
      targetZero_derivative k hk1]
    simp

end Targets

end

end FormalDerivativeParity
