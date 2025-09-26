import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Basic

import FormalDerivativeSchanuel.Pairing

/-!
# 常数域与代数元素的零导数

本文件把导子的核提升为 `Subfield K`，并证明 Ax 下界中“变化方向”的第一条：

* 若 `x` 在常数域 `C = ker D` 上代数，则 `D x = 0`；
* 因而 `D x ≠ 0` 推出 `x` 在 `C` 上超越。

证明用最小多项式的链式法则：
`D (p(x)) = p'(x) · D x`。特征零保证 `p` 可分，故 `p'(x) ≠ 0`。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative Polynomial

/-- 导子的核，作为子域；构造只用到环公理，对任意特征成立。

特征零情形这就是常数域；正特征情形它至少包含 `K^p`（见 `Positive.Obstruction`）。 -/
noncomputable def constantSubfield {K : Type*} [Field K] (D : K → K) (hD : IsDerivation D) :
    Subfield K where
  carrier := {c | D c = 0}
  zero_mem' := hD.map_zero
  one_mem' := hD.map_one
  add_mem' := by
    intro a b ha hb
    have ha' : D a = 0 := ha
    have hb' : D b = 0 := hb
    change D (a + b) = 0
    rw [hD.map_add, ha', hb', add_zero]
  neg_mem' := by
    intro a ha
    have ha' : D a = 0 := ha
    change D (-a) = 0
    rw [hD.map_neg, ha', neg_zero]
  mul_mem' := by
    intro a b ha hb
    have ha' : D a = 0 := ha
    have hb' : D b = 0 := hb
    change D (a * b) = 0
    rw [hD.map_mul, ha', hb', zero_mul, zero_add, mul_zero]
  inv_mem' := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0
      simp [hD.map_zero]
    · have h := hD.map_mul a a⁻¹
      rw [mul_inv_cancel₀ h0, hD.map_one, ha, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_left h0

/-- 常数子域的成员判定。 -/
@[simp]
theorem mem_constantSubfield {K : Type*} [Field K] {D : K → K} {hD : IsDerivation D} {c : K} :
    c ∈ constantSubfield D hD ↔ D c = 0 :=
  Iff.rfl

variable {K : Type*} [Field K] [CharZero K]

/-- 把裸导子包装成常数域上的 `Derivation`。 -/
noncomputable def derivationOf (D : K → K) (hD : IsDerivation D) :
    Derivation (constantSubfield D hD) K K where
  toLinearMap :=
    { toFun := D
      map_add' := hD.map_add
      map_smul' := by
        intro c x
        change D ((c : K) * x) = (c : K) * D x
        have hc : D (c : K) = 0 := c.2
        rw [hD.map_mul, hc, zero_mul, zero_add] }
  map_one_eq_zero' := hD.map_one
  leibniz' := by
    intro a b
    change D (a * b) = a * D b + b * D a
    rw [hD.map_mul]
    ring

/-- 常数域上代数的元素被导子杀死。 -/
theorem derivation_eq_zero_of_isAlgebraic {D : K → K} (hD : IsDerivation D)
    {x : K} (hx : IsAlgebraic (constantSubfield D hD) x) :
    D x = 0 := by
  let C := constantSubfield D hD
  let d : Derivation C K K := derivationOf D hD
  have hxint : IsIntegral C x := hx.isIntegral
  have hsep : (minpoly C x).Separable :=
    Irreducible.separable (minpoly.irreducible hxint)
  have hderiv : Polynomial.aeval x (Polynomial.derivative (minpoly C x)) ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval C x)
  have hchain := Derivation.comp_aeval_eq x d (minpoly C x)
  rw [minpoly.aeval C x, map_zero] at hchain
  have hmul : Polynomial.aeval x (Polynomial.derivative (minpoly C x)) * D x = 0 := by
    simpa [d, derivationOf] using hchain.symm
  exact (mul_eq_zero.mp hmul).resolve_left hderiv

/-- `D x ≠ 0` 的元素在常数域上超越。 -/
theorem transcendental_of_derivation_ne_zero {D : K → K} (hD : IsDerivation D)
    {x : K} (hx : D x ≠ 0) : Transcendental (constantSubfield D hD) x := by
  intro h
  exact hx (derivation_eq_zero_of_isAlgebraic hD h)

/-- 配对 `D x = D y / y` 且在变化方向上非平凡时，`x` 与 `y` 都在常数域上超越。 -/
theorem transcendental_of_pair {D : K → K} (hD : IsDerivation D) {x y : K}
    (_hy : y ≠ 0) (hpair : D x = D y / y) (hx : D x ≠ 0) :
    Transcendental (constantSubfield D hD) x ∧
      Transcendental (constantSubfield D hD) y := by
  constructor
  · exact transcendental_of_derivation_ne_zero hD hx
  · intro hyalg
    have hDy : D y = 0 := derivation_eq_zero_of_isAlgebraic hD hyalg
    have : D x = 0 := by rw [hpair, hDy, zero_div]
    exact hx this

/-- `r = 0` 分支：所有配对类为零时，所有坐标都在常数域中。 -/
theorem all_constant_of_pairingClass_eq_zero {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (Y : ι → realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ))
    (hclass : ∀ i, pairingClass D hD (Y i) = 0) :
    (∀ i, x i ∈ constantSubfield D hD) ∧
      (∀ i, ((Y i : Kˣ) : K) ∈ constantSubfield D hD) := by
  constructor
  · intro i
    have hmk : (QuotientAddGroup.mk (x i) : K ⧸ constantSubgroup D hD) = 0 := by
      rw [← pairingClass_eq_mk_of_pair (D := D) (hD := hD) (h := hpair i)]
      exact hclass i
    exact mk_eq_zero_iff.mp hmk
  · intro i
    have hDY : D ((Y i : Kˣ) : K) = 0 :=
      (pairingClass_eq_zero_iff D hD (Y i)).mp (hclass i)
    exact hDY

end FormalDerivativeSchanuel
