import FormalDerivativeParity.Grading.PolynomialOmega
import FormalDerivativeParity.Problems.PolynomialQuadratic
import FormalDerivativeParity.Problems.PolynomialExample
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# 函数域上的 Goldbach 变体命题

把整数 Goldbach 的“表面加法 + 乘法分级”搬到 `K[X]`：对固定首一 `G`，
配对是 `(f, G - f)`，素元是首一不可约多项式，目标仍是次数 `(1, 1)`。

* `PolyGoldbachBinary K n`：每个 `n` 次首一多项式可写成两个首一不可约多项式之和。
* `PolyGoldbachTernary K n`：每个 `n` 次首一多项式可写成三个首一不可约多项式之和。

经典结果（本包未形式化）：Effinger–Hayes 的三元结果有局部条件与低次例外；
Bender 的二元定理对奇特征、固定次数与充分大的域成立，指定两端次数为
`n-1,n`。此处的无次数窗口定义另有用途；小域固定次数窗口见
`PolynomialGoldbachLocal`。这里我们只形式化命题本身、
它与 `Ω` 分级 `(1,1)` 的接口，以及一个可手验的 `𝔽₅` 正例。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 二元多项式 Goldbach（给定次数 `n`）。 -/
def PolyGoldbachBinary (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ G : K[X], G.Monic → G.natDegree = n →
    ∃ a b : K[X], a.Monic ∧ b.Monic ∧ Irreducible a ∧ Irreducible b ∧ G = a + b

/-- 三元多项式 Goldbach（给定次数 `n`）。 -/
def PolyGoldbachTernary (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ G : K[X], G.Monic → G.natDegree = n →
    ∃ a b c : K[X], a.Monic ∧ b.Monic ∧ c.Monic ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ G = a + b + c

/-- 框架接口：配对落在 `(1, 1)` 次当且仅当两端都不可约。
这把表面关系 `f + (G - f) = G` 与乘法分级 `Ω` 对齐。 -/
theorem poly_pair_grade_one_iff {K : Type*} [Field K] [DecidableEq K]
    (G f : K[X]) :
    (omegaPoly f = 1 ∧ omegaPoly (G - f) = 1) ↔
      (Irreducible f ∧ Irreducible (G - f)) := by
  rw [omegaPoly_eq_one_iff, omegaPoly_eq_one_iff]

section DegreeBookkeeping

variable {K : Type*} [Ring K] [Nontrivial K]

/-- 同次首一多项式之和的首项系数是 `2`（当 `2 ≠ 0`）。
这决定多项式 Goldbach 的次数记账：两端同一次数时，和不再是首一。 -/
theorem leadingCoeff_add_of_monic_natDegree_eq {a b : K[X]} (h2 : (2 : K) ≠ 0)
    (ha : a.Monic) (hb : b.Monic) (h : a.natDegree = b.natDegree) :
    (a + b).leadingCoeff = 2 := by
  have hdeg : a.degree = b.degree := by
    rw [Polynomial.degree_eq_natDegree ha.ne_zero,
      Polynomial.degree_eq_natDegree hb.ne_zero, h]
  have hlc : a.leadingCoeff + b.leadingCoeff ≠ 0 := by
    rw [ha.leadingCoeff, hb.leadingCoeff, one_add_one_eq_two]
    exact h2
  rw [Polynomial.leadingCoeff_add_of_degree_eq hdeg hlc, ha.leadingCoeff,
    hb.leadingCoeff]
  norm_num

/-- 同次首一多项式之和不是首一（当 `2 ≠ 0`）。 -/
theorem not_monic_add_of_monic_same_natDegree {a b : K[X]} (h2 : (2 : K) ≠ 0)
    (ha : a.Monic) (hb : b.Monic) (h : a.natDegree = b.natDegree) :
    ¬ (a + b).Monic := by
  intro hmonic
  have hlc : (a + b).leadingCoeff = 2 :=
    leadingCoeff_add_of_monic_natDegree_eq h2 ha hb h
  have h1 : (a + b).leadingCoeff = 1 := hmonic
  have h21 : (2 : K) ≠ 1 := by
    intro h21
    have hh : (2 : K) = 1 + 1 := by norm_num
    rw [hh] at h21
    have h10 : (1 : K) = 0 := add_right_cancel (h21.trans (zero_add 1).symm)
    exact one_ne_zero h10
  exact h21 (hlc.symm.trans h1)

/-- 因此一个首一多项式不能写成两个同次首一多项式之和（`2 ≠ 0`）。
这说明二元多项式 Goldbach 必须让两端次数不同，不能都取 `deg G`。 -/
theorem no_monic_decomposition_same_degree (h2 : (2 : K) ≠ 0) {G a b : K[X]}
    (hG : G.Monic) (ha : a.Monic) (hb : b.Monic)
    (h : a.natDegree = b.natDegree) (hsum : G = a + b) : False := by
  rw [hsum] at hG
  exact not_monic_add_of_monic_same_natDegree h2 ha hb h hG

end DegreeBookkeeping

/-- `𝔽₅` 上的一个可手验正例：`X ^ 2 + X + 3 = (X ^ 2 + 2) + (X + 1)`，
右端两个因子都是首一不可约多项式。 -/
theorem polyGoldbach_instance_F5 :
    ∃ a b : F5[X], a.Monic ∧ b.Monic ∧ Irreducible a ∧ Irreducible b ∧
      (X ^ 2 + X + 3 : F5[X]) = a + b := by
  refine ⟨fIrr, linearPoly (-1), ?_, linearPoly_monic (-1), fIrr_irreducible,
    linearPoly_irreducible (-1), ?_⟩
  · simpa only [fIrr] using quadPoly_monic (K := F5) 0 2
  · unfold fIrr quadPoly linearPoly
    simp
    rw [show (Polynomial.C (2 : F5) : F5[X]) = 2 from rfl]
    ring

/-- 二次归约：若 `X ^ 2 + (b - 1) X + β` 不可约，则 `X ^ 2 + b X + c`
是一个首一不可约二次多项式与一个首一线性素元之和。
这把二次二分布局归结为“选取一个使判别式非平方的 `β`”。 -/
theorem polyGoldbachBinary_quadratic_reduction {K : Type*} [Field K] [DecidableEq K]
    (b c β : K) (hβ : Irreducible (quadPoly (b - 1) β)) :
    ∃ a b' : K[X], a.Monic ∧ b'.Monic ∧ Irreducible a ∧ Irreducible b' ∧
      quadPoly b c = a + b' := by
  refine ⟨quadPoly (b - 1) β, linearPoly (-(c - β)), quadPoly_monic _ _,
    linearPoly_monic _, hβ, linearPoly_irreducible _, ?_⟩
  unfold quadPoly linearPoly
  simp only [Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_0,
    map_neg, map_sub, map_add]
  ring_nf

/-- `𝔽₅` 上对每个一次项系数 `b`，都能选到 `β` 使 `(b - 1) ^ 2 - 4 β` 非平方，
于是 `X ^ 2 + (b - 1) X + β` 不可约。这是 `q = 5` 时二次二分可行的有限依据。 -/
theorem exists_nonsquare_disc_F5 (b : F5) :
    ∃ β : F5, ¬ IsSquare ((b - 1) ^ 2 - 4 * β) := by
  revert b
  decide

end FormalDerivativeParity
