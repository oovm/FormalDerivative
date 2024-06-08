import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.Algebra.Polynomial.FieldDivision

import FormalDerivativeParity.Grading.Graded

/-!
# 首一多项式的因子次数

固定域 `K`。首一多项式在乘法下构成交换幺半群；`K[X]` 是唯一分解整环，
`normalizedFactors` 给出按重数计的不可约因子多重集。

`omegaPoly f` 取这个多重集的基数，`MonicPoly` 上的 `monicGrading` 就是与正整数
侧相同的 `Ω` 接口。`Ω f = 1` 当且仅当 `f` 不可约；`lambda` 只读出因子个数的
奇偶，不能区分一个因子与三个因子。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 域上首一多项式的乘法幺半群。 -/
abbrev MonicPoly (K : Type*) [Semiring K] := { f : K[X] // f.Monic }

namespace MonicPoly

noncomputable instance instCommMonoid {K : Type*} [CommSemiring K] : CommMonoid (MonicPoly K) where
  mul f g := ⟨f.1 * g.1, f.2.mul g.2⟩
  one := ⟨1, monic_one⟩
  mul_assoc a b c := by
    apply Subtype.ext
    show a.1 * b.1 * c.1 = a.1 * (b.1 * c.1)
    exact _root_.mul_assoc a.1 b.1 c.1
  mul_comm a b := by
    apply Subtype.ext
    show a.1 * b.1 = b.1 * a.1
    exact _root_.mul_comm a.1 b.1
  one_mul a := by
    apply Subtype.ext
    show (1 : K[X]) * a.1 = a.1
    exact one_mul a.1
  mul_one a := by
    apply Subtype.ext
    show a.1 * (1 : K[X]) = a.1
    exact mul_one a.1

end MonicPoly

variable {K : Type*} [Field K] [DecidableEq K]

/-- 按重数计首一多项式不可约因子个数的 `Ω`。 -/
noncomputable def omegaPoly (f : K[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).card

/-- 多项式侧的 Liouville 符号。 -/
noncomputable def lambdaPoly (f : K[X]) : ℤ :=
  (-1 : ℤ) ^ omegaPoly f

@[simp]
theorem omegaPoly_zero : omegaPoly (0 : K[X]) = 0 := by
  simp [omegaPoly]

@[simp]
theorem omegaPoly_one : omegaPoly (1 : K[X]) = 0 := by
  simp [omegaPoly]

/-- `Ω` 在多项式乘法上加性。 -/
theorem omegaPoly_mul {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaPoly (a * b) = omegaPoly a + omegaPoly b := by
  unfold omegaPoly
  rw [UniqueFactorizationMonoid.normalizedFactors_mul ha hb, Multiset.card_add]

/-- `Ω` 等于规范化因子多重集的基数。 -/
theorem omegaPoly_eq_card_normalizedFactors (f : K[X]) :
    omegaPoly f = (UniqueFactorizationMonoid.normalizedFactors f).card := rfl

/-- 不可约多项式的次数为 `1`。 -/
theorem omegaPoly_irreducible {f : K[X]} (hf : Irreducible f) : omegaPoly f = 1 := by
  rw [omegaPoly, UniqueFactorizationMonoid.normalizedFactors_irreducible hf]
  simp

/-- `Ω f = 1` 当且仅当 `f` 不可约。 -/
theorem omegaPoly_eq_one_iff {f : K[X]} : omegaPoly f = 1 ↔ Irreducible f := by
  constructor
  · intro h
    have hcard : (UniqueFactorizationMonoid.normalizedFactors f).card = 1 := by
      rwa [← omegaPoly_eq_card_normalizedFactors]
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp hcard
    have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors f := by
      rw [hp]
      exact Multiset.mem_singleton_self p
    have hpirr : Irreducible p :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at h
    have hprod : Associated p f := by
      have := UniqueFactorizationMonoid.prod_normalizedFactors (a := f) hf0
      rwa [hp, Multiset.prod_singleton] at this
    exact hprod.irreducible hpirr
  · intro hf
    exact omegaPoly_irreducible hf

/-- 幂的 `Ω` 等于指数乘以底数的 `Ω`。 -/
theorem omegaPoly_pow {f : K[X]} (hf : f ≠ 0) (n : ℕ) :
    omegaPoly (f ^ n) = n * omegaPoly f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, omegaPoly_mul (pow_ne_zero n hf) hf, ih]
      ring

/-- 首一多项式的因子次数。 -/
noncomputable def monicGrade (f : MonicPoly K) : ℕ :=
  omegaPoly f.1

/-- 首一多项式乘法下的分级加性。 -/
theorem monicGrade_mul (f g : MonicPoly K) :
    monicGrade (f * g) = monicGrade f + monicGrade g := by
  unfold monicGrade
  rw [show (f * g).1 = f.1 * g.1 from rfl, omegaPoly_mul f.2.ne_zero g.2.ne_zero]

/-- 首一多项式上的因子分级。 -/
noncomputable def monicGrading : FactorGrading (MonicPoly K) where
  grade := monicGrade
  grade_one := by
    show omegaPoly ((1 : MonicPoly K).1) = 0
    rw [show (1 : MonicPoly K).1 = (1 : K[X]) from rfl]
    simp
  grade_mul := monicGrade_mul

/-- 素对象判定：次数 `1` 恰为不可约。 -/
theorem monicGrade_eq_one_iff {f : MonicPoly K} :
    monicGrade f = 1 ↔ Irreducible f.1 :=
  omegaPoly_eq_one_iff

end FormalDerivativeParity
