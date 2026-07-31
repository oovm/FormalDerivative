import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 线性替换保不可约（`X ↦ X - a`）

18 号蓝图 §7.1 的选择规则要把模板从中心坐标 $x$ 搬回 $T$：$x=T-a$。
本模块证明：对任意域 $K$、$a\in K$，$p\mapsto p.\mathrm{comp}\,(X-C\,a)$ 保不可约性
（它是 $K[X]$ 的环自同构，逆为 $X\mapsto X+C\,a$）。

关键输入是 mathlib 的整除传送引理
`Polynomial.dvd_comp_X_sub_C_iff : p ∣ q.comp (X - C a) ↔ p.comp (X + C a) ∣ q`
（`AlgebraMap.lean`），以及 `degree_comp` 给出的单位性传送。
-/

namespace FormalDerivativeParity

open Polynomial

variable {K : Type*} [Field K]

/-- `(p.comp (X - C a)).comp (X + C a) = p`（互逆）。 -/
theorem comp_X_sub_C_comp_X_add_C (p : K[X]) (a : K) :
    (p.comp (X - C a)).comp (X + C a) = p := by
  rw [Polynomial.comp_assoc]
  have h : ((X - C a : K[X]).comp (X + C a)) = X := by
    simp
  rw [h, Polynomial.comp_X]

/-- `(p.comp (X + C a)).comp (X - C a) = p`（互逆）。 -/
theorem comp_X_add_C_comp_X_sub_C (p : K[X]) (a : K) :
    (p.comp (X + C a)).comp (X - C a) = p := by
  rw [Polynomial.comp_assoc]
  have h : ((X + C a : K[X]).comp (X - C a)) = X := by
    simp
  rw [h, Polynomial.comp_X]

/-- 单位性经 `X - C a` 替换不变。 -/
theorem isUnit_comp_X_sub_C_iff (p : K[X]) (a : K) :
    IsUnit (p.comp (X - C a)) ↔ IsUnit p := by
  rw [isUnit_iff_degree_eq_zero, isUnit_iff_degree_eq_zero]
  rw [Polynomial.degree_comp (by rw [degree_X_sub_C]; exact WithBot.coe_lt_coe.mpr (by norm_num)),
    degree_X_sub_C, mul_one]

/-- **线性替换保不可约**：$p$ 不可约 $\Rightarrow$ $p.\mathrm{comp}\,(X-C\,a)$ 不可约。 -/
theorem irreducible_comp_X_sub_C {p : K[X]} (hp : Irreducible p) (a : K) :
    Irreducible (p.comp (X - C a)) := by
  have hX : (X - C a : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hcomp0 : p.comp (X - C a) ≠ 0 := by
    rw [show (X - C a : K[X]) = X + C (-a) from by rw [Polynomial.C_neg, sub_eq_add_neg]]
    exact Polynomial.comp_X_add_C_ne_zero_iff.mpr hp.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    exact hp.1 ((isUnit_comp_X_sub_C_iff p a).mp hu)
  · intro f g hfg
    have hdvd : f ∣ p.comp (X - C a) := hfg ▸ dvd_mul_right f g
    rw [Polynomial.dvd_comp_X_sub_C_iff] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    rcases hp.isUnit_or_isUnit hk with hu | hu
    · left
      have hu' : IsUnit (f.comp (X - C (-a))) := by
        rwa [show (X - C (-a) : K[X]) = X + C a from by
          rw [Polynomial.C_neg, sub_neg_eq_add]]
      exact (isUnit_comp_X_sub_C_iff f (-a)).mp hu'
    · right
      have hf0 : f ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hfg
        exact hcomp0 hfg
      have hg : g = k.comp (X - C a) := by
        have hp1 : p.comp (X - C a) = (f.comp (X + C a)).comp (X - C a) * (k.comp (X - C a)) := by
          rw [hk]
          rw [Polynomial.mul_comp]
        have hfe : (f.comp (X + C a)).comp (X - C a) = f := comp_X_add_C_comp_X_sub_C f a
        rw [hfg] at hp1
        rw [hfe] at hp1
        exact mul_left_cancel₀ hf0 hp1
      rw [hg]
      exact (isUnit_comp_X_sub_C_iff k a).mpr hu

end FormalDerivativeParity
