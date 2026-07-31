import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import FormalDerivativeParity.Problems.F3TemplateIrreducible
import FormalDerivativeParity.Problems.F3WindowRuleParts
import FormalDerivativeParity.Problems.F3TargetLayer

/-!
# §7.3 设计者分解：共享参数同余的约化与小条件

设 $H=Ca+TJ$（$a=H(0)$），$P=U^3+T^2J^3$，$Q=H^3-P$。
把扰动参数 $U$ 换成**分解** $H=U+W$：则
$$Q=W^3-T^2J^3,\qquad P+Q=H^3,$$
两端的形状由同一分解读出（`designer_sum`）。共享参数同余
$$T^3-T\mid U+T^2J^3+H$$
经 $J^3\equiv J\pmod{T^3-T}$（`cube_congruent_self`）等价于**小同余**
$$T^3-T\mid W-U+T^2J$$
（`designer_congruence`）。

这给出选择规则的设计视角：先设计稀疏的 $(U,W)$，再检验三点条件。
`sparse_family_congruence` 给出显式无界族：对一切奇 $h=2m+1\ge3$，
$$U=C\beta+C\gamma(T+T^2),\quad W=T^h-T+C\beta,\quad J=T^{h-1}+C\gamma T+(C\gamma-1)$$
满足原始同余，而 $H=U+W$。该族数值上 $P$ 偶尔不可约、$Q$ 未见不可约——
同余的稀疏解极易构造，双不可约的困难完全在因子结构一侧。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- 特征三中 $f^3\equiv f\pmod{T^3-T}$。 -/
theorem cube_congruent_self (f : (ZMod 3)[X]) : X ^ 3 - X ∣ f ^ 3 - f := by
  have hfac : (X : (ZMod 3)[X]) ^ 3 - X = X * (X - 1) * (X + 1) := by ring
  have h0 : (X : (ZMod 3)[X]) ∣ f ^ 3 - f := by
    have h := (dvd_iff_isRoot (a := (0 : ZMod 3)) (p := f ^ 3 - f)).mpr ?_
    · simpa using h
    · simp only [IsRoot, eval_sub, eval_pow, eval_zero]
      exact sub_eq_zero.mpr (zmod3_cube_self _)
  have h1 : (X - 1 : (ZMod 3)[X]) ∣ f ^ 3 - f := by
    have h := (dvd_iff_isRoot (a := (1 : ZMod 3)) (p := f ^ 3 - f)).mpr ?_
    · simpa using h
    · simp only [IsRoot, eval_sub, eval_pow, eval_one]
      exact sub_eq_zero.mpr (zmod3_cube_self _)
  have h2 : (X + 1 : (ZMod 3)[X]) ∣ f ^ 3 - f := by
    have h := (dvd_iff_isRoot (a := (-1 : ZMod 3)) (p := f ^ 3 - f)).mpr ?_
    · simpa using h
    · simp only [IsRoot, eval_sub, eval_pow]
      exact sub_eq_zero.mpr (zmod3_cube_self _)
  have hc01 : IsCoprime (X : (ZMod 3)[X]) (X - 1) := ⟨1, -1, by ring⟩
  have hc02 : IsCoprime (X : (ZMod 3)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hc12 : IsCoprime (X - 1 : (ZMod 3)[X]) (X + 1) := by
    refine ⟨1, -1, ?_⟩
    have h : (1 : (ZMod 3)[X]) * (X - 1) + (-1) * (X + 1) = (-2 : (ZMod 3)[X]) := by
      ring
    rw [h]
    exact hneg2
  have hprod : (X * (X - 1)) * (X + 1) ∣ f ^ 3 - f :=
    (hc02.mul_left hc12).mul_dvd (hc01.mul_dvd h0 h1) h2
  rwa [hfac]

/-- **设计者判据**：在分解 $H=U+W$ 下，原始同余
$T^3-T\mid U+T^2J^3+H$ 等价于小同余 $T^3-T\mid W-U+T^2J$。 -/
theorem designer_congruence {U W J H : (ZMod 3)[X]} (hH : H = U + W) :
    (X ^ 3 - X ∣ U + X ^ 2 * J ^ 3 + H) ↔ (X ^ 3 - X ∣ W - U + X ^ 2 * J) := by
  have hdiff : (U + X ^ 2 * J ^ 3 + H) - (W - U + X ^ 2 * J) =
      X ^ 2 * (J ^ 3 - J) := by
    rw [hH]
    rw [show U + X ^ 2 * J ^ 3 + (U + W) - (W - U + X ^ 2 * J) =
      X ^ 2 * (J ^ 3 - J) + ((3 : ℕ) : (ZMod 3)[X]) * U by ring]
    have h3 : ((3 : ℕ) : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ _
    rw [h3, zero_mul, add_zero]
  have hdvd : X ^ 3 - X ∣ X ^ 2 * (J ^ 3 - J) :=
    dvd_mul_of_dvd_right (cube_congruent_self J) _
  constructor
  · intro h1
    have heq : W - U + X ^ 2 * J = (U + X ^ 2 * J ^ 3 + H) - X ^ 2 * (J ^ 3 - J) := by
      rw [← hdiff]
      ring
    rw [heq]
    exact dvd_sub h1 hdvd
  · intro h2
    have heq : U + X ^ 2 * J ^ 3 + H = (W - U + X ^ 2 * J) + X ^ 2 * (J ^ 3 - J) := by
      rw [← hdiff]
      ring
    rw [heq]
    exact dvd_add h2 hdvd

/-- **设计者分解的两端和**：$(U^3+T^2J^3)+(W^3-T^2J^3)=H^3$（$H=U+W$）。 -/
theorem designer_sum {U W J H : (ZMod 3)[X]} (hH : H = U + W) :
    (U ^ 3 + X ^ 2 * J ^ 3) + (W ^ 3 - X ^ 2 * J ^ 3) = H ^ 3 := by
  rw [hH, add_pow_three]
  ring

/-- 奇次幂：$T^3-T\mid T^{2m+1}-T$。 -/
theorem dvd_X_pow_sub_X_of_odd (m : ℕ) :
    (X : (ZMod 3)[X]) ^ 3 - X ∣ X ^ (2 * m + 1) - X := by
  have hbase : (X ^ 2 - 1 : (ZMod 3)[X]) ∣ (X ^ 2) ^ m - 1 := by
    simpa using sub_dvd_pow_sub_pow (X ^ 2 : (ZMod 3)[X]) 1 m
  have h2 : (X : (ZMod 3)[X]) * (X ^ 2 - 1) ∣ X * ((X ^ 2) ^ m - 1) :=
    mul_dvd_mul_left X hbase
  have h3 : (X : (ZMod 3)[X]) * ((X ^ 2) ^ m - 1) = X ^ (2 * m + 1) - X := by
    rw [← pow_mul, mul_sub, mul_one, ← pow_succ']
  rw [h3] at h2
  refine dvd_trans ?_ h2
  exact ⟨1, by ring⟩

/-- 偶次幂：$T^3-T\mid T^{2m+2}-T^2$。 -/
theorem dvd_X_pow_sub_X_sq_of_even (m : ℕ) :
    (X : (ZMod 3)[X]) ^ 3 - X ∣ X ^ (2 * m + 2) - X ^ 2 := by
  have hbase : (X ^ 2 - 1 : (ZMod 3)[X]) ∣ (X ^ 2) ^ m - 1 := by
    simpa using sub_dvd_pow_sub_pow (X ^ 2 : (ZMod 3)[X]) 1 m
  have h2 : X ^ 2 * (X ^ 2 - 1 : (ZMod 3)[X]) ∣ X ^ 2 * ((X ^ 2) ^ m - 1) :=
    mul_dvd_mul_left (X ^ 2) hbase
  have h3 : (X : (ZMod 3)[X]) ^ 2 * ((X ^ 2) ^ m - 1) = X ^ (2 * m + 2) - X ^ 2 := by
    rw [← pow_mul, mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  rw [h3] at h2
  refine dvd_trans ?_ h2
  exact ⟨X, by ring⟩

/-- **稀疏设计族**：对一切 $m\ge0$（$h=2m+1$ 奇）与 $\beta,\gamma\in\mathbb F_3$，
$U=C\beta+C\gamma(T+T^2)$、$W=T^h-T+C\beta$、$J=T^{h-1}+C\gamma T+(C\gamma-1)$
满足原始共享参数同余 $T^3-T\mid U+T^2J^3+(U+W)$。 -/
theorem sparse_family_congruence (m : ℕ) (β γ : ZMod 3) :
    X ^ 3 - X ∣ (C β + C γ * (X + X ^ 2)) +
      X ^ 2 * (X ^ (2 * m) + C γ * X + (C γ - 1)) ^ 3 +
      ((C β + C γ * (X + X ^ 2)) + (X ^ (2 * m + 1) - X + C β)) := by
  set U : (ZMod 3)[X] := C β + C γ * (X + X ^ 2) with hU
  set W : (ZMod 3)[X] := X ^ (2 * m + 1) - X + C β with hW
  set J : (ZMod 3)[X] := X ^ (2 * m) + C γ * X + (C γ - 1) with hJ
  have hgoal : X ^ 3 - X ∣ U + X ^ 2 * J ^ 3 + (U + W) := by
    rw [designer_congruence (U := U) (W := W) (J := J) (H := U + W) rfl]
    have hident : W - U + X ^ 2 * J =
        (X ^ (2 * m + 1) - X) + (X ^ (2 * m + 2) - X ^ 2) + C γ * (X ^ 3 - X) := by
      rw [hU, hW, hJ]
      ring
    rw [hident]
    exact dvd_add (dvd_add (dvd_X_pow_sub_X_of_odd m) (dvd_X_pow_sub_X_sq_of_even m))
      ⟨C γ, by ring⟩
  simpa [hU, hW, hJ] using hgoal

end FormalDerivativeParity
