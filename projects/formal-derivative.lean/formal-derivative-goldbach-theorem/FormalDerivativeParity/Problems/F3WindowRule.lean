import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Monic
import FormalDerivativeParity.Problems.F3TemplateIrreducible
import FormalDerivativeParity.Problems.F3WindowSextic
import FormalDerivativeParity.Problems.LinearSubstIrreducible
import FormalDerivativeParity.Problems.F3WindowRuleParts

/-!
# §7.1 选择规则（中心坐标版）

对任意 $a\in\mathbb F_3$ 与 $b\in\mathbb F_3$，目标 $F=\big((T-a)^2+b\big)^3$ 有显式表示
$F=P+Q$：$b=0$ 取 $(A_5,Q_0)$、$b=1$ 取 $(B_5,Q_1)$、$b=2$ 取 $(A_5,Q_2)$，
并把它俩同时作 $T\mapsto T-a$ 替换；两端分别首一、次数 $(5,6)$、不可约。

—— 这正是 §7.1 的选择规则在中心坐标下的形态：目标系数只通过 $b=c-a^2$ 进入选择。
（搬回 $T$ 坐标还差平移恒等式 $T^2+aT+c=(T-a)^2+(c-a^2)$。）
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

variable {K : Type*} [Field K]

/-- 首一性经 `X - C a` 替换保持。 -/
theorem monic_comp_X_sub_C {p : K[X]} (hp : p.Monic) (a : K) :
    (p.comp (X - C a)).Monic := by
  rw [show (X - C a : K[X]) = X + C (-a) from by
    rw [Polynomial.C_neg, sub_eq_add_neg]]
  exact hp.comp_X_add_C (-a)

/-- 次数经 `X - C a` 替换保持。 -/
theorem natDegree_comp_X_sub_C {p : K[X]} (a : K) :
    (p.comp (X - C a)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]

/-- $b=0$ 情形：$((T-a)^2+0)^3=A_5^{\mathrm{sub}}+Q_0^{\mathrm{sub}}$。 -/
theorem rule_b0 (a : ZMod 3) :
    (A5.comp (X - C a)).Monic ∧ (A5.comp (X - C a)).natDegree = 5 ∧
      Irreducible (A5.comp (X - C a)) ∧
      (Q0.comp (X - C a)).Monic ∧ (Q0.comp (X - C a)).natDegree = 6 ∧
      Irreducible (Q0.comp (X - C a)) ∧
      ((X - C a) ^ 2 + C (0 : ZMod 3)) ^ 3 =
        A5.comp (X - C a) + Q0.comp (X - C a) := by
  have hcube : ((X - C a) ^ 2 + C (0 : ZMod 3)) ^ 3 = (X - C a) ^ 6 := by
    rw [add_pow_three]
    rw [show ((X - C a) ^ 2) ^ 3 = (X - C a) ^ 6 from by ring]
    rw [show (C (0 : ZMod 3) : (ZMod 3)[X]) = 0 from Polynomial.C_0, zero_pow (by norm_num),
      add_zero]
  refine ⟨monic_comp_X_sub_C A5_monic a, ?_, irreducible_comp_X_sub_C A5_irreducible a,
    monic_comp_X_sub_C Q0_monic a, ?_, irreducible_comp_X_sub_C Q0_irreducible a, ?_⟩
  · rw [natDegree_comp_X_sub_C]; exact A5_deg
  · rw [natDegree_comp_X_sub_C]; exact Q0_deg
  · rw [hcube,
      show (X - C a : (ZMod 3)[X]) ^ 6 = (X ^ 6 : (ZMod 3)[X]).comp (X - C a) from by
        rw [Polynomial.pow_comp, Polynomial.X_comp],
      ← A5_add_Q0, Polynomial.add_comp]

/-- $b=1$ 情形。 -/
theorem rule_b1 (a : ZMod 3) :
    (B5.comp (X - C a)).Monic ∧ (B5.comp (X - C a)).natDegree = 5 ∧
      Irreducible (B5.comp (X - C a)) ∧
      (Q1.comp (X - C a)).Monic ∧ (Q1.comp (X - C a)).natDegree = 6 ∧
      Irreducible (Q1.comp (X - C a)) ∧
      ((X - C a) ^ 2 + C (1 : ZMod 3)) ^ 3 =
        B5.comp (X - C a) + Q1.comp (X - C a) := by
  have hcube : ((X - C a) ^ 2 + C (1 : ZMod 3)) ^ 3 = (X - C a) ^ 6 + 1 := by
    rw [add_pow_three]
    rw [show ((X - C a) ^ 2) ^ 3 = (X - C a) ^ 6 from by ring]
    rw [show (C (1 : ZMod 3) : (ZMod 3)[X]) = 1 from Polynomial.C_1, one_pow,
      show ((1 : (ZMod 3)[X])) = 1 from rfl]
  refine ⟨monic_comp_X_sub_C B5_monic a, ?_, irreducible_comp_X_sub_C B5_irreducible a,
    monic_comp_X_sub_C Q1_monic a, ?_, irreducible_comp_X_sub_C Q1_irreducible a, ?_⟩
  · rw [natDegree_comp_X_sub_C]; exact B5_deg
  · rw [natDegree_comp_X_sub_C]; exact Q1_deg
  · rw [hcube,
      show (X - C a : (ZMod 3)[X]) ^ 6 = (X ^ 6 : (ZMod 3)[X]).comp (X - C a) from by
        rw [Polynomial.pow_comp, Polynomial.X_comp],
      ← Polynomial.add_comp, B5_add_Q1, Polynomial.add_comp, Polynomial.one_comp]

/-- $b=2$ 情形。 -/
theorem rule_b2 (a : ZMod 3) :
    (A5.comp (X - C a)).Monic ∧ (A5.comp (X - C a)).natDegree = 5 ∧
      Irreducible (A5.comp (X - C a)) ∧
      (Q2.comp (X - C a)).Monic ∧ (Q2.comp (X - C a)).natDegree = 6 ∧
      Irreducible (Q2.comp (X - C a)) ∧
      ((X - C a) ^ 2 + C (2 : ZMod 3)) ^ 3 =
        A5.comp (X - C a) + Q2.comp (X - C a) := by
  have hcube : ((X - C a) ^ 2 + C (2 : ZMod 3)) ^ 3 = (X - C a) ^ 6 + 2 := by
    rw [add_pow_three]
    rw [show ((X - C a) ^ 2) ^ 3 = (X - C a) ^ 6 from by ring]
    rw [show (C (2 : ZMod 3) : (ZMod 3)[X]) ^ 3 = 2 from by
      rw [← Polynomial.C_pow, show (2 : ZMod 3) ^ 3 = 2 from by decide, Polynomial.C_ofNat]]
  refine ⟨monic_comp_X_sub_C A5_monic a, ?_, irreducible_comp_X_sub_C A5_irreducible a,
    monic_comp_X_sub_C Q2_monic a, ?_, irreducible_comp_X_sub_C Q2_irreducible a, ?_⟩
  · rw [natDegree_comp_X_sub_C]; exact A5_deg
  · rw [natDegree_comp_X_sub_C]; exact Q2_deg
  · rw [hcube,
      show (X - C a : (ZMod 3)[X]) ^ 6 = (X ^ 6 : (ZMod 3)[X]).comp (X - C a) from by
        rw [Polynomial.pow_comp, Polynomial.X_comp],
      ← Polynomial.add_comp, A5_add_Q2, Polynomial.add_comp,
      show ((2 : (ZMod 3)[X])).comp (X - C a) = 2 from by simp]

/-- **§7.1 选择规则（中心坐标）**：对每个 $b$，目标 $\big((T-a)^2+b\big)^3$ 有显式双不可约表示。 -/
theorem window_rule_center (a b : ZMod 3) :
    ∃ P Q : (ZMod 3)[X], P.Monic ∧ P.natDegree = 5 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 6 ∧ Irreducible Q ∧
      ((X - C a) ^ 2 + C b) ^ 3 = P + Q := by
  have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
  have hv : b.val < 3 := ZMod.val_lt b
  have h0 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · rw [hb, h0, Nat.cast_zero]
    exact ⟨_, _, rule_b0 a⟩
  · rw [hb, h1, Nat.cast_one]
    exact ⟨_, _, rule_b1 a⟩
  · rw [hb, h2, Nat.cast_ofNat]
    exact ⟨_, _, rule_b2 a⟩

/-- 平移恒等式（特征三）：$T^2+aT+c=(T-a)^2+(c-a^2)$。 -/
theorem translate_sq (a c : ZMod 3) :
    (X ^ 2 + C a * X + C c : (ZMod 3)[X]) = (X - C a) ^ 2 + C (c - a ^ 2) := by
  have expand : (X - C a : (ZMod 3)[X]) ^ 2 =
      X ^ 2 + (-2 : (ZMod 3)[X]) * (C a * X) + (C a) ^ 2 := by ring
  rw [expand, hneg2, one_mul, Polynomial.C_sub, Polynomial.C_pow]
  ring

/-- **§7.1 选择规则（$T$ 坐标，完全形态）**：每个首一二次目标 $H=T^2+aT+c$ 的立方
有显式双不可约表示，取法只通过 $b=c-a^2$ 依赖目标系数。 -/
theorem window_rule (a c : ZMod 3) :
    ∃ P Q : (ZMod 3)[X], P.Monic ∧ P.natDegree = 5 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 6 ∧ Irreducible Q ∧
      (X ^ 2 + C a * X + C c) ^ 3 = P + Q := by
  obtain ⟨P, Q, hP, hPd, hPi, hQ, hQd, hQi, hsum⟩ := window_rule_center a (c - a ^ 2)
  exact ⟨P, Q, hP, hPd, hPi, hQ, hQd, hQi, by rw [translate_sq]; exact hsum⟩

end FormalDerivativeParity
