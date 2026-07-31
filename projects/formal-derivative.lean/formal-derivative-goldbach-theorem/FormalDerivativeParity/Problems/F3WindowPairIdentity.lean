/-
Copyright (c) 2026 Goldbach formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalDerivativeParity.Problems.F3WindowCharacter
import FormalDerivativeParity.Problems.MonicDegreeFintype
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Nilpotent
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 模 $T^r$ 的双不可约配对：特征正交恒等式

对固定次数 $d$ 的首一不可约式求和，定义
$$A_d(\chi)=\sum_{\deg P=d,\ P\ \mathrm{irr}}\chi(P\bmod T^r).$$
对 $F=T^n$，条件 $P+Q\equiv0\pmod{T^r}$ 可写成
$Q\equiv-1\cdot P\pmod{T^r}$。本模块证明其精确的特征展开：
$$\varphi(R_r)\,N_r=\sum_\chi\chi(-1)\,A_n(\chi)\,A_{n-1}(\chi^{-1}),$$
其中 $N_r$ 是满足该同余的有序对个数（作为复数计数）。

这只是代数恒等式；非平凡特征的相邻次数带符号抵消仍未证明。
-/

noncomputable section

namespace GoldbachWindow

open Polynomial

/-- $d$ 次首一多项式。 -/
abbrev MonicDegree (d : ℕ) :=
  {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = d}

/-- $d$ 次首一不可约多项式全体。 -/
def irredMonicDegreeFinset (d : ℕ) : Finset (MonicDegree d) := by
  classical
  exact Finset.univ.filter fun p => Irreducible p.1

/-- 多项式到窗口环的商映射。 -/
def windowMk (r : ℕ) : (ZMod 3)[X] →+* windowRing r :=
  AdjoinRoot.mk ((X : (ZMod 3)[X]) ^ r)

/-- 不可约式的特征和 $A_d(\chi)$。 -/
def irredCharSum (r d : ℕ) (χ : MulChar (windowRing r) ℂ) : ℂ :=
  ∑ p ∈ irredMonicDegreeFinset d, χ (windowMk r p.1)

/-- 配对条件：$P+Q\equiv0\pmod{T^r}$。 -/
def negPairMod (r : ℕ) (p q : (ZMod 3)[X]) : Prop :=
  windowMk r p + windowMk r q = 0

instance (r : ℕ) (p q : (ZMod 3)[X]) : Decidable (negPairMod r p q) := by
  classical
  exact inferInstanceAs (Decidable (windowMk r p + windowMk r q = 0))

/-- 满足 $Q\equiv-P$ 的不可约有序对数。 -/
def negPairCount (r m n : ℕ) : ℂ :=
  ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
    if negPairMod r p.1 q.1 then 1 else 0

/-- 不可约式的窗口像所对应的单位。 -/
def irredWindowUnit {r d : ℕ} (p : MonicDegree d) (hp : p ∈ irredMonicDegreeFinset d)
    (hd : 1 < d) : (windowRing r)ˣ := by
  classical
  exact (isUnit_mk_of_irreducible
    ((Finset.mem_filter.mp hp).2) (by rw [p.2.2]; exact hd)).unit

@[simp]
theorem irredWindowUnit_val {r d : ℕ} (p : MonicDegree d)
    (hp : p ∈ irredMonicDegreeFinset d) (hd : 1 < d) :
    ((irredWindowUnit p hp hd : (windowRing r)ˣ) : windowRing r) = windowMk r p.1 := by
  classical
  unfold irredWindowUnit
  exact (isUnit_mk_of_irreducible
    ((Finset.mem_filter.mp hp).2) (by rw [p.2.2]; exact hd)).unit_spec

local instance (r : ℕ) : Fintype (MulChar (windowRing r) ℂ) :=
  Fintype.ofFinite _

/-- 窗口环有足够的单位根（ℂ 代数闭）。 -/
instance (r : ℕ) : HasEnoughRootsOfUnity ℂ (Monoid.exponent (windowRing r)ˣ) :=
  inferInstance

/-- **$F=T^n$ 的特征正交恒等式**（$m,n>1$）。 -/
theorem negPairCount_eq_character_sum (r m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    (Fintype.card (windowRing r)ˣ : ℂ) * negPairCount r m n =
      ∑ χ : MulChar (windowRing r) ℂ,
        χ (-1) * irredCharSum r m χ * irredCharSum r n χ⁻¹ := by
  classical
  have hpoint : ∀ (p : MonicDegree m) (q : MonicDegree n)
      (hp : p ∈ irredMonicDegreeFinset m) (hq : q ∈ irredMonicDegreeFinset n),
      ∑ χ : MulChar (windowRing r) ℂ,
          χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1) =
        if negPairMod r p.1 q.1 then (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
    intro p q hp hq
    let U : (windowRing r)ˣ := irredWindowUnit p hp hm
    have hU : (U : windowRing r) = windowMk r p.1 := irredWindowUnit_val p hp hm
    have hqunit : IsUnit (windowMk r q.1) :=
      isUnit_mk_of_irreducible ((Finset.mem_filter.mp hq).2) (by rw [q.2.2]; exact hn)
    let V : (windowRing r)ˣ := hqunit.unit
    have hV : (V : windowRing r) = windowMk r q.1 := hqunit.unit_spec
    have hχinv : ∀ χ : MulChar (windowRing r) ℂ, χ⁻¹ (windowMk r q.1) =
        χ ((V⁻¹ : (windowRing r)ˣ) : windowRing r) := by
      intro χ
      rw [← hV, MulChar.inv_apply_eq_inv']
      simp
    have hχneg : ∀ χ : MulChar (windowRing r) ℂ, χ (-1) * χ (windowMk r p.1) =
        χ (-((U : windowRing r))) := by
      intro χ
      rw [← hU, ← map_mul χ]
      congr 1
      ring
    calc ∑ χ : MulChar (windowRing r) ℂ,
          χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1)
        = ∑ χ : MulChar (windowRing r) ℂ,
            χ (-((U : windowRing r))) * χ ((V⁻¹ : (windowRing r)ˣ) : windowRing r) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [hχinv, hχneg]
      _ = ∑ χ : MulChar (windowRing r) ℂ,
            χ ((V⁻¹ : (windowRing r)ˣ) : windowRing r) * χ (-((U : windowRing r))) := by
          apply Finset.sum_congr rfl
          intro χ _
          ring
      _ = if -((U : windowRing r)) = (V : windowRing r) then
            (Fintype.card (windowRing r)ˣ : ℂ) else 0 :=
          sum_mulChar_inv_unit_mul_eq V (-((U : windowRing r)))
      _ = if negPairMod r p.1 q.1 then (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
          congr 1
          simp only [negPairMod, ← hU, ← hV]
          apply propext
          constructor
          · intro h
            rw [← h]
            ring
          · intro h
            have hUeq : (U : windowRing r) = -((V : windowRing r)) :=
              eq_neg_of_add_eq_zero_left h
            rw [hUeq]
            ring
  calc (Fintype.card (windowRing r)ˣ : ℂ) * negPairCount r m n
      = ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
          if negPairMod r p.1 q.1 then (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
        simp only [negPairCount]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> ring
    _ = ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
          ∑ χ : MulChar (windowRing r) ℂ,
            χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        exact (hpoint p q hp hq).symm
    _ = ∑ χ : MulChar (windowRing r) ℂ,
          ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
            χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1) := by
        have hswap : ∀ p ∈ irredMonicDegreeFinset m,
            (∑ q ∈ irredMonicDegreeFinset n, ∑ χ : MulChar (windowRing r) ℂ,
              χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1)) =
            ∑ χ : MulChar (windowRing r) ℂ, ∑ q ∈ irredMonicDegreeFinset n,
              χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1) := by
          intro p _
          exact Finset.sum_comm
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    _ = ∑ χ : MulChar (windowRing r) ℂ,
          χ (-1) * irredCharSum r m χ * irredCharSum r n χ⁻¹ := by
        apply Finset.sum_congr rfl
        intro χ _
        simp only [irredCharSum]
        calc
          (∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
              χ (-1) * χ (windowMk r p.1) * χ⁻¹ (windowMk r q.1))
              = ∑ p ∈ irredMonicDegreeFinset m,
                  (χ (-1) * χ (windowMk r p.1)) *
                    ∑ q ∈ irredMonicDegreeFinset n, χ⁻¹ (windowMk r q.1) := by
                apply Finset.sum_congr rfl
                intro p _
                rw [← Finset.mul_sum]
          _ = (∑ p ∈ irredMonicDegreeFinset m,
                χ (-1) * χ (windowMk r p.1)) *
              ∑ q ∈ irredMonicDegreeFinset n, χ⁻¹ (windowMk r q.1) := by
                rw [Finset.sum_mul]
          _ = (χ (-1) * ∑ p ∈ irredMonicDegreeFinset m, χ (windowMk r p.1)) *
              ∑ q ∈ irredMonicDegreeFinset n, χ⁻¹ (windowMk r q.1) := by
                rw [← Finset.mul_sum]
          _ = χ (-1) * (∑ p ∈ irredMonicDegreeFinset m, χ (windowMk r p.1)) *
              ∑ q ∈ irredMonicDegreeFinset n, χ⁻¹ (windowMk r q.1) := by ring

/-- 平凡特征的不可约特征和就是该次数的不可约式计数。 -/
theorem irredCharSum_one (r d : ℕ) (hd : 1 < d) :
    irredCharSum r d (1 : MulChar (windowRing r) ℂ) =
      ((irredMonicDegreeFinset d).card : ℂ) := by
  classical
  unfold irredCharSum
  have hpoint : ∀ p ∈ irredMonicDegreeFinset d,
      (1 : MulChar (windowRing r) ℂ) (windowMk r p.1) = 1 := by
    intro p hp
    exact MulChar.one_apply (isUnit_mk_of_irreducible
      ((Finset.mem_filter.mp hp).2) (by rw [p.2.2]; exact hd))
  rw [Finset.sum_congr rfl hpoint, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- 平凡特征在 $-1$ 上取值 $1$。 -/
theorem char_one_neg_one (r : ℕ) :
    (1 : MulChar (windowRing r) ℂ) (-1) = 1 := by
  exact MulChar.one_apply isUnit_neg_one

/-- **平凡项 + 非平凡修正**的分解。 -/
theorem negPairCount_eq_main_and_nontrivial (r m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    (Fintype.card (windowRing r)ˣ : ℂ) * negPairCount r m n =
      (irredMonicDegreeFinset m).card * (irredMonicDegreeFinset n).card +
        ∑ χ ∈ (Finset.univ.erase (1 : MulChar (windowRing r) ℂ)),
          χ (-1) * irredCharSum r m χ * irredCharSum r n χ⁻¹ := by
  classical
  rw [negPairCount_eq_character_sum r m n hm hn,
    ← Finset.add_sum_erase Finset.univ
      (fun χ : MulChar (windowRing r) ℂ =>
        χ (-1) * irredCharSum r m χ * irredCharSum r n χ⁻¹)
      (Finset.mem_univ (1 : MulChar (windowRing r) ℂ))]
  rw [char_one_neg_one]
  have honeinv : (1 : MulChar (windowRing r) ℂ)⁻¹ = 1 := by
    exact inv_one
  rw [honeinv, irredCharSum_one r m hm, irredCharSum_one r n hn]
  ring

/-- 一般目标 $F$ 的窗口配对条件：$P+Q\equiv F\pmod{T^r}$。 -/
def targetPairMod (r : ℕ) (F p q : (ZMod 3)[X]) : Prop :=
  windowMk r p + windowMk r q = windowMk r F

instance (r : ℕ) (F p q : (ZMod 3)[X]) : Decidable (targetPairMod r F p q) := by
  classical
  exact inferInstanceAs (Decidable (windowMk r p + windowMk r q = windowMk r F))

/-- $T^r$ 在 $R_r$ 中为零。 -/
theorem windowMk_X_pow_self (r : ℕ) : windowMk r ((X : (ZMod 3)[X]) ^ r) = 0 := by
  apply (AdjoinRoot.mk_eq_mk (f := (X : (ZMod 3)[X]) ^ r)
    (g := (X : (ZMod 3)[X]) ^ r) (h := (0 : (ZMod 3)[X]))).mpr
  simp

/-- $r\le n$ 时 $T^n$ 在 $R_r$ 中为零。 -/
theorem windowMk_X_pow_eq_zero {r n : ℕ} (hrn : r ≤ n) :
    windowMk r ((X : (ZMod 3)[X]) ^ n) = 0 := by
  have hsplit : (X : (ZMod 3)[X]) ^ n =
      (X : (ZMod 3)[X]) ^ r * (X : (ZMod 3)[X]) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hrn]
  rw [hsplit, map_mul, windowMk_X_pow_self, zero_mul]

/-- **$F=T^n$ 的桥接**：$r\le n$ 时一般目标配对条件就是负配对条件。 -/
theorem targetPairMod_X_pow_iff {r n : ℕ} (hrn : r ≤ n)
    (p q : (ZMod 3)[X]) :
    targetPairMod r ((X : (ZMod 3)[X]) ^ n) p q ↔ negPairMod r p q := by
  rw [targetPairMod, windowMk_X_pow_eq_zero hrn]
  exact Iff.rfl

/-- 满足 $P+Q\equiv F\pmod{T^r}$ 的不可约有序对数。 -/
def targetPairCount (r : ℕ) (F : (ZMod 3)[X]) (m n : ℕ) : ℂ :=
  ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
    if targetPairMod r F p.1 q.1 then 1 else 0

/-- 目标平移后的单端特征和 $\sum_P\chi(F-P)$。 -/
def shiftedIrredCharSum (r d : ℕ) (F : (ZMod 3)[X])
    (χ : MulChar (windowRing r) ℂ) : ℂ :=
  ∑ p ∈ irredMonicDegreeFinset d, χ (windowMk r F - windowMk r p.1)

/-- **任意目标的单层特征展开**（$n>1$；$m>1$ 仅为统一账页）。

与 $F=0$ 的情形不同，$P$ 端是平移特征和，不能写成两个独立
$A_m(\chi),A_n(\chi)$ 的乘积。 -/
theorem targetPairCount_eq_character_sum (r m n : ℕ) (F : (ZMod 3)[X])
    (_hm : 1 < m) (hn : 1 < n) :
    (Fintype.card (windowRing r)ˣ : ℂ) * targetPairCount r F m n =
      ∑ χ : MulChar (windowRing r) ℂ,
        shiftedIrredCharSum r m F χ * irredCharSum r n χ⁻¹ := by
  classical
  have hpoint : ∀ (p : MonicDegree m) (q : MonicDegree n)
      (hq : q ∈ irredMonicDegreeFinset n),
      ∑ χ : MulChar (windowRing r) ℂ,
          χ⁻¹ (windowMk r q.1) *
            χ (windowMk r F - windowMk r p.1) =
        if targetPairMod r F p.1 q.1 then
          (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
    intro p q hq
    let V : (windowRing r)ˣ := irredWindowUnit q hq hn
    have hV : (V : windowRing r) = windowMk r q.1 := irredWindowUnit_val q hq hn
    have hχinv : ∀ χ : MulChar (windowRing r) ℂ,
        χ⁻¹ (windowMk r q.1) = χ ((V⁻¹ : (windowRing r)ˣ) : windowRing r) := by
      intro χ
      rw [← hV, MulChar.inv_apply_eq_inv']
      simp
    calc ∑ χ : MulChar (windowRing r) ℂ,
          χ⁻¹ (windowMk r q.1) * χ (windowMk r F - windowMk r p.1)
        = ∑ χ : MulChar (windowRing r) ℂ,
            χ ((V⁻¹ : (windowRing r)ˣ) : windowRing r) *
              χ (windowMk r F - windowMk r p.1) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [hχinv χ]
      _ = if windowMk r F - windowMk r p.1 = (V : windowRing r) then
            (Fintype.card (windowRing r)ˣ : ℂ) else 0 :=
          sum_mulChar_inv_unit_mul_eq V (windowMk r F - windowMk r p.1)
      _ = if targetPairMod r F p.1 q.1 then
            (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
          congr 1
          simp only [targetPairMod, ← hV]
          apply propext
          constructor
          · intro h
            rw [← h]
            ring
          · intro h
            rw [← h]
            ring
  calc (Fintype.card (windowRing r)ˣ : ℂ) * targetPairCount r F m n
      = ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
          if targetPairMod r F p.1 q.1 then
            (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
        simp only [targetPairCount]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> ring
    _ = ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
          ∑ χ : MulChar (windowRing r) ℂ,
            χ⁻¹ (windowMk r q.1) *
              χ (windowMk r F - windowMk r p.1) := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q hq
        exact (hpoint p q hq).symm
    _ = ∑ χ : MulChar (windowRing r) ℂ,
          ∑ p ∈ irredMonicDegreeFinset m, ∑ q ∈ irredMonicDegreeFinset n,
            χ⁻¹ (windowMk r q.1) *
              χ (windowMk r F - windowMk r p.1) := by
        have hswap : ∀ p ∈ irredMonicDegreeFinset m,
            (∑ q ∈ irredMonicDegreeFinset n, ∑ χ : MulChar (windowRing r) ℂ,
              χ⁻¹ (windowMk r q.1) *
                χ (windowMk r F - windowMk r p.1)) =
            ∑ χ : MulChar (windowRing r) ℂ,
              ∑ q ∈ irredMonicDegreeFinset n,
                χ⁻¹ (windowMk r q.1) *
                  χ (windowMk r F - windowMk r p.1) := by
          intro p _
          exact Finset.sum_comm
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    _ = ∑ χ : MulChar (windowRing r) ℂ,
          shiftedIrredCharSum r m F χ * irredCharSum r n χ⁻¹ := by
        apply Finset.sum_congr rfl
        intro χ _
        simp only [shiftedIrredCharSum, irredCharSum]
        calc
          (∑ p ∈ irredMonicDegreeFinset m,
              ∑ q ∈ irredMonicDegreeFinset n,
                χ⁻¹ (windowMk r q.1) *
                  χ (windowMk r F - windowMk r p.1))
              = ∑ p ∈ irredMonicDegreeFinset m,
                  χ (windowMk r F - windowMk r p.1) *
                    ∑ q ∈ irredMonicDegreeFinset n, χ⁻¹ (windowMk r q.1) := by
                apply Finset.sum_congr rfl
                intro p _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro q _
                ring
          _ = (∑ p ∈ irredMonicDegreeFinset m,
                χ (windowMk r F - windowMk r p.1)) *
              ∑ q ∈ irredMonicDegreeFinset n, χ⁻¹ (windowMk r q.1) := by
                rw [Finset.sum_mul]

/-- 一般目标的局部双特征系数
$$J_F(\chi,\psi)=\sum_{a\in R_r}\chi^{-1}(a)\psi(F-a).$$
非单位 $a$ 与 $F-a$ 的项由乘法特征自动置零。 -/
def targetJacobiSum (r : ℕ) (F : (ZMod 3)[X])
    (χ ψ : MulChar (windowRing r) ℂ) : ℂ :=
  ∑ a : windowRing r, χ⁻¹ a * ψ (windowMk r F - a)

/-- 把平移单端和展开为 $A_m(\chi)$ 与局部 Jacobi 和的双线性式。 -/
theorem card_units_mul_shiftedIrredCharSum (r m : ℕ) (F : (ZMod 3)[X])
    (ψ : MulChar (windowRing r) ℂ) (hm : 1 < m) :
    (Fintype.card (windowRing r)ˣ : ℂ) * shiftedIrredCharSum r m F ψ =
      ∑ χ : MulChar (windowRing r) ℂ,
        irredCharSum r m χ * targetJacobiSum r F χ ψ := by
  classical
  let φ : ℂ := Fintype.card (windowRing r)ˣ
  have hmain :
      (∑ χ : MulChar (windowRing r) ℂ,
        irredCharSum r m χ * targetJacobiSum r F χ ψ) =
      ∑ p ∈ irredMonicDegreeFinset m,
        φ * ψ (windowMk r F - windowMk r p.1) := by
    calc
      _ = ∑ χ : MulChar (windowRing r) ℂ, ∑ p ∈ irredMonicDegreeFinset m,
            ∑ a : windowRing r,
              (χ (windowMk r p.1) * χ⁻¹ a) *
                ψ (windowMk r F - a) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [irredCharSum, targetJacobiSum, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = ∑ p ∈ irredMonicDegreeFinset m, ∑ a : windowRing r,
            ∑ χ : MulChar (windowRing r) ℂ,
              (χ (windowMk r p.1) * χ⁻¹ a) *
                ψ (windowMk r F - a) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
      _ = ∑ p ∈ irredMonicDegreeFinset m, ∑ a : windowRing r,
            ψ (windowMk r F - a) *
              (if a = windowMk r p.1 then φ else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          let U : (windowRing r)ˣ := irredWindowUnit p hp hm
          have hU : (U : windowRing r) = windowMk r p.1 :=
            irredWindowUnit_val p hp hm
          apply Finset.sum_congr rfl
          intro a _
          calc
            (∑ χ : MulChar (windowRing r) ℂ,
                (χ (windowMk r p.1) * χ⁻¹ a) *
                  ψ (windowMk r F - a))
                = ψ (windowMk r F - a) *
                    ∑ χ : MulChar (windowRing r) ℂ,
                      χ (windowMk r p.1) * χ⁻¹ a := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro χ _
              ring
            _ = ψ (windowMk r F - a) *
                  (if a = (U : windowRing r) then φ else 0) := by
              rw [← hU]
              congr 1
              exact sum_mulChar_unit_apply_mul_inv_eq U a
            _ = ψ (windowMk r F - a) *
                  (if a = windowMk r p.1 then φ else 0) := by
              rw [hU]
      _ = ∑ p ∈ irredMonicDegreeFinset m,
            φ * ψ (windowMk r F - windowMk r p.1) := by
          apply Finset.sum_congr rfl
          intro p _
          calc
            (∑ a : windowRing r,
                ψ (windowMk r F - a) *
                  (if a = windowMk r p.1 then φ else 0))
                = ∑ a : windowRing r,
                    if a = windowMk r p.1 then
                      ψ (windowMk r F - windowMk r p.1) * φ else 0 := by
              apply Finset.sum_congr rfl
              intro a _
              split_ifs with ha
              · subst a
                ring
              · ring
            _ = ψ (windowMk r F - windowMk r p.1) * φ := by
              rw [Finset.sum_ite_eq' Finset.univ (windowMk r p.1)
                (fun _ => ψ (windowMk r F - windowMk r p.1) * φ)]
              simp
            _ = φ * ψ (windowMk r F - windowMk r p.1) := by ring
  rw [shiftedIrredCharSum, Finset.mul_sum]
  exact hmain.symm

/-- **任意目标的双特征展开**。这里 $\varphi=|R_r^\times|$，且
$$\varphi^2N_F=\sum_{\chi,\psi}A_m(\chi)A_n(\psi^{-1})J_F(\chi,\psi).$$ -/
theorem targetPairCount_eq_double_character_sum (r m n : ℕ)
    (F : (ZMod 3)[X]) (hm : 1 < m) (hn : 1 < n) :
    (Fintype.card (windowRing r)ˣ : ℂ) ^ 2 * targetPairCount r F m n =
      ∑ χ : MulChar (windowRing r) ℂ,
        ∑ ψ : MulChar (windowRing r) ℂ,
          irredCharSum r m χ * irredCharSum r n ψ⁻¹ *
            targetJacobiSum r F χ ψ := by
  classical
  let φ : ℂ := Fintype.card (windowRing r)ˣ
  have hpair := targetPairCount_eq_character_sum r m n F hm hn
  have hexp : ∀ ψ : MulChar (windowRing r) ℂ,
      φ * shiftedIrredCharSum r m F ψ =
        ∑ χ : MulChar (windowRing r) ℂ,
          irredCharSum r m χ * targetJacobiSum r F χ ψ :=
    fun ψ => card_units_mul_shiftedIrredCharSum r m F ψ hm
  calc
    φ ^ 2 * targetPairCount r F m n
        = φ * (∑ ψ : MulChar (windowRing r) ℂ,
            shiftedIrredCharSum r m F ψ * irredCharSum r n ψ⁻¹) := by
          rw [pow_two]
          calc
            φ * φ * targetPairCount r F m n =
                φ * (φ * targetPairCount r F m n) := by ring
            _ = φ * (∑ ψ : MulChar (windowRing r) ℂ,
                  shiftedIrredCharSum r m F ψ * irredCharSum r n ψ⁻¹) := by
                rw [hpair]
    _ = ∑ ψ : MulChar (windowRing r) ℂ,
          (∑ χ : MulChar (windowRing r) ℂ,
            irredCharSum r m χ * targetJacobiSum r F χ ψ) *
            irredCharSum r n ψ⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ψ _
          rw [← mul_assoc, hexp ψ]
    _ = ∑ ψ : MulChar (windowRing r) ℂ, ∑ χ : MulChar (windowRing r) ℂ,
          irredCharSum r m χ * irredCharSum r n ψ⁻¹ *
            targetJacobiSum r F χ ψ := by
          apply Finset.sum_congr rfl
          intro ψ _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro χ _
          ring
    _ = ∑ χ : MulChar (windowRing r) ℂ, ∑ ψ : MulChar (windowRing r) ℂ,
          irredCharSum r m χ * irredCharSum r n ψ⁻¹ *
            targetJacobiSum r F χ ψ := by
          exact Finset.sum_comm

/-- 零目标的 Jacobi 和退化为对角线：
$$J_0(\chi,\psi)=\begin{cases}\chi(-1)\varphi,&\psi=\chi,\\0,&\psi\ne\chi.\end{cases}$$
这正是 $F=T^n$（$r\le n$）能写成单个特征和的原因。 -/
theorem targetJacobiSum_zero (r : ℕ) (χ ψ : MulChar (windowRing r) ℂ) :
    targetJacobiSum r 0 χ ψ =
      if ψ = χ then χ (-1) * (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
  classical
  have hpoint : ∀ a : windowRing r,
      χ⁻¹ a * ψ ((windowMk r) 0 - a) =
        ψ (-1) * (χ⁻¹ * ψ) a := by
    intro a
    have ha : (windowMk r) 0 - a = (-1 : windowRing r) * a := by
      rw [map_zero, zero_sub]
      ring
    rw [ha, map_mul ψ, MulChar.mul_apply]
    ring
  calc
    targetJacobiSum r 0 χ ψ =
        ∑ a : windowRing r, ψ (-1) * (χ⁻¹ * ψ) a := by
      apply Finset.sum_congr rfl
      intro a _
      exact hpoint a
    _ = ψ (-1) * ∑ a : windowRing r, (χ⁻¹ * ψ) a := by
      rw [Finset.mul_sum]
    _ = ψ (-1) * (if χ⁻¹ * ψ = 1 then
          (Fintype.card (windowRing r)ˣ : ℂ) else 0) := by
      by_cases hη : χ⁻¹ * ψ = 1
      · rw [ite_eq_left hη]
        congr 1
        rw [hη, MulChar.sum_one_eq_card_units]
      · rw [ite_eq_right hη, MulChar.sum_eq_zero_of_ne_one hη, mul_zero]
    _ = if ψ = χ then χ (-1) * (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
      by_cases hψ : ψ = χ
      · subst ψ
        rw [MulChar.inv_mul, ite_eq_left rfl, ite_eq_left rfl]
      · have hη : χ⁻¹ * ψ ≠ 1 := by
          intro h
          apply hψ
          calc
            ψ = χ * (χ⁻¹ * ψ) := by group
            _ = χ := by rw [h, mul_one]
        rw [ite_eq_right hη, ite_eq_right hψ, mul_zero]

/-- 窗口同余等价于被 $X^r$ 整除。 -/
theorem targetPairMod_iff_X_pow_dvd (r : ℕ) (F p q : (ZMod 3)[X]) :
    targetPairMod r F p q ↔ (X : (ZMod 3)[X]) ^ r ∣ p + q - F := by
  rw [targetPairMod, ← sub_eq_zero, ← map_add, ← map_sub]
  exact AdjoinRoot.mk_eq_zero

/-- 窗口同余恰好匹配次数小于 $r$ 的全部系数。 -/
theorem targetPairMod_iff_coeff_eq (r : ℕ) (F p q : (ZMod 3)[X]) :
    targetPairMod r F p q ↔
      ∀ d < r, (p + q).coeff d = F.coeff d := by
  rw [targetPairMod_iff_X_pow_dvd, X_pow_dvd_iff]
  apply forall_congr'
  intro d
  apply imp_congr_right
  intro _hd
  rw [coeff_sub, sub_eq_zero]

/-- 两个首一 $n$ 次多项式之差与一个 $n-1$ 次多项式之和的次数小于 $n$。 -/
theorem natDegree_add_sub_lt_of_monic {n : ℕ} (hn : 0 < n)
    (F q : (ZMod 3)[X]) (hF : F.IsMonicOfDegree n)
    (hq : q.IsMonicOfDegree n) (p : (ZMod 3)[X]) (hp : p.natDegree < n) :
    (p + q - F).natDegree < n := by
  have hqF : (q - F).natDegree < n := hq.natDegree_sub_lt hn.ne' hF
  have heq : p + q - F = p + (q - F) := by ring
  rw [heq]
  exact (natDegree_add_le p (q - F)).trans_lt (max_lt hp hqF)

/-- **满窗口闭合**：$r=n$ 时，若 $F,Q$ 首一 $n$ 次、$P$ 首一 $n-1$ 次，
则 $P+Q\equiv F\pmod{X^n}$ 给出精确等式 $P+Q=F$。 -/
theorem eq_of_targetPairMod_self {n : ℕ} (hn : 0 < n)
    (F p q : (ZMod 3)[X]) (hF : F.IsMonicOfDegree n)
    (hpd : p.natDegree = n - 1)
    (hq : q.IsMonicOfDegree n) (hmod : targetPairMod n F p q) :
    p + q = F := by
  have hpn : p.natDegree < n := by
    rw [hpd]
    exact Nat.sub_lt hn (by norm_num)
  have hdvd : (X : (ZMod 3)[X]) ^ n ∣ p + q - F :=
    (targetPairMod_iff_X_pow_dvd n F p q).mp hmod
  have hdeg : (p + q - F).natDegree < ((X : (ZMod 3)[X]) ^ n).natDegree := by
    rw [natDegree_X_pow]
    exact natDegree_add_sub_lt_of_monic hn F q hF hq p hpn
  have hzero : p + q - F = 0 :=
    eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  exact sub_eq_zero.mp hzero

/-- 复计数非零时取出一对满足窗口同余的不可约式。 -/
theorem exists_targetPair_of_count_ne_zero {r m n : ℕ}
    {F : (ZMod 3)[X]} (hc : targetPairCount r F m n ≠ 0) :
    ∃ p ∈ irredMonicDegreeFinset m, ∃ q ∈ irredMonicDegreeFinset n,
      targetPairMod r F p.1 q.1 := by
  classical
  by_contra h
  push Not at h
  apply hc
  rw [targetPairCount]
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  rw [ite_eq_right (h p hp q hq)]

/-- 满窗口非零计数直接给出 $F$ 的精确 $(n-1,n)$ 双不可约表示。 -/
theorem exists_irredMonic_pair_eq_F_of_targetPairCount_ne_zero {n : ℕ}
    (hn : 0 < n) {F : (ZMod 3)[X]} (hF : F.Monic) (hFd : F.natDegree = n)
    (hc : targetPairCount n F (n - 1) n ≠ 0) :
    ∃ p q : (ZMod 3)[X],
      p.Monic ∧ p.natDegree = n - 1 ∧ Irreducible p ∧
      q.Monic ∧ q.natDegree = n ∧ Irreducible q ∧ p + q = F := by
  classical
  obtain ⟨p, hp, q, hq, hmod⟩ := exists_targetPair_of_count_ne_zero hc
  have hpirr : Irreducible p.1 := (Finset.mem_filter.mp hp).2
  have hqirr : Irreducible q.1 := (Finset.mem_filter.mp hq).2
  have hF' : F.IsMonicOfDegree n := ⟨hFd, hF⟩
  have hq' : q.1.IsMonicOfDegree n := ⟨q.2.2, q.2.1⟩
  have heq : p.1 + q.1 = F :=
    eq_of_targetPairMod_self hn F p.1 q.1 hF' p.2.2 hq' hmod
  exact ⟨p.1, q.1, p.2.1, p.2.2, hpirr, q.2.1, q.2.2, hqirr, heq⟩

/-- 目标 $F$ 的可逆相遇类：$a$ 与 $F-a$ 都是窗口单位。 -/
def windowGoodClass (r : ℕ) (F : (ZMod 3)[X]) (a : windowRing r) : Prop :=
  IsUnit a ∧ IsUnit (windowMk r F - a)

/-- 全部可逆相遇类。 -/
def windowGoodClasses (r : ℕ) (F : (ZMod 3)[X]) : Finset (windowRing r) := by
  classical
  exact Finset.univ.filter (windowGoodClass r F)

/-- 固定次数不可约式在窗口中的剩余类集合。 -/
def irredWindowClasses (r d : ℕ) : Finset (windowRing r) :=
  (irredMonicDegreeFinset d).image fun p => windowMk r p.1

/-- 在好类中，$P$ 端没有 $m$ 次不可约代表的类。 -/
def windowPMissing (r : ℕ) (F : (ZMod 3)[X]) (m : ℕ) : Finset (windowRing r) :=
  (windowGoodClasses r F).filter fun a => a ∉ irredWindowClasses r m

/-- 在好类中，$Q$ 端没有 $n$ 次不可约代表的类（按 $a$ 参数化）。 -/
def windowQMissing (r : ℕ) (F : (ZMod 3)[X]) (n : ℕ) : Finset (windowRing r) :=
  (windowGoodClasses r F).filter fun a =>
    windowMk r F - a ∉ irredWindowClasses r n

/-- **两端相遇的集合论判据**：若两端缺失类之和小于好类数，就有同一个
剩余类同时含有正确次数的不可约 $P,Q$。数值缺失界是独立的解析输入。 -/
theorem exists_targetPairMod_of_missing_card_lt (r m n : ℕ)
    (F : (ZMod 3)[X])
    (hcard : (windowPMissing r F m).card + (windowQMissing r F n).card <
      (windowGoodClasses r F).card) :
    ∃ p ∈ irredMonicDegreeFinset m, ∃ q ∈ irredMonicDegreeFinset n,
      targetPairMod r F p.1 q.1 := by
  classical
  have hnotcover : ¬ (windowGoodClasses r F ⊆
      windowPMissing r F m ∪ windowQMissing r F n) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (windowPMissing r F m) (windowQMissing r F n)
    omega
  rw [Finset.not_subset] at hnotcover
  obtain ⟨a, haGood, haNotUnion⟩ := hnotcover
  simp only [Finset.mem_union, not_or] at haNotUnion
  have haP : a ∈ irredWindowClasses r m := by
    by_contra h
    exact haNotUnion.1 (Finset.mem_filter.mpr ⟨haGood, h⟩)
  have haQ : windowMk r F - a ∈ irredWindowClasses r n := by
    by_contra h
    exact haNotUnion.2 (Finset.mem_filter.mpr ⟨haGood, h⟩)
  rw [irredWindowClasses, Finset.mem_image] at haP haQ
  obtain ⟨p, hp, hpa⟩ := haP
  obtain ⟨q, hq, hqa⟩ := haQ
  refine ⟨p, hp, q, hq, ?_⟩
  have hpa' : windowMk r p.1 = a := hpa
  have hqa' : windowMk r q.1 = windowMk r F - a := hqa
  rw [targetPairMod, hpa', hqa']
  ring

/-- 每个目标至少有 $3^k$ 个可逆相遇类（窗口模 $X^{k+1}$）。

构造是 $a=c+Xb$，其中 $c\notin\{0,F(0)\}$，$b$ 遍历次数小于 $k$
的多项式；不同的 $b$ 给出不同的窗口类。 -/
theorem card_windowGoodClasses_ge (F : (ZMod 3)[X]) (k : ℕ) :
    3 ^ k ≤ (windowGoodClasses (k + 1) F).card := by
  classical
  obtain ⟨c, hc0, hcF⟩ : ∃ c : ZMod 3, c ≠ 0 ∧ c ≠ F.coeff 0 := by
    by_cases h1 : F.coeff 0 = 1
    · refine ⟨2, by decide, ?_⟩
      rw [h1]
      decide
    · exact ⟨1, by decide, Ne.symm h1⟩
  let B := Polynomial.degreeLT (ZMod 3) k
  let g : B → windowRing (k + 1) := fun b =>
    windowMk (k + 1) (C c + X * (b : (ZMod 3)[X]))
  have hginj : Function.Injective g := by
    intro b₁ b₂ h
    have hdvd : (X : (ZMod 3)[X]) ^ (k + 1) ∣
        (C c + X * (b₁ : (ZMod 3)[X])) -
          (C c + X * (b₂ : (ZMod 3)[X])) :=
      AdjoinRoot.mk_eq_mk.mp h
    have hdiff : (C c + X * (b₁ : (ZMod 3)[X])) -
          (C c + X * (b₂ : (ZMod 3)[X])) =
        X * ((b₁ : (ZMod 3)[X]) - (b₂ : (ZMod 3)[X])) := by ring
    rw [hdiff, pow_succ, mul_comm (X ^ k) X,
      mul_dvd_mul_iff_left X_ne_zero] at hdvd
    by_contra hb
    have hk : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      have hb₁zero : (b₁ : (ZMod 3)[X]) = 0 := by
        by_contra hne
        have hlt := (natDegree_lt_iff_degree_lt hne).mpr
          (Polynomial.mem_degreeLT.mp b₁.2)
        rw [hk0] at hlt
        omega
      have hb₂zero : (b₂ : (ZMod 3)[X]) = 0 := by
        by_contra hne
        have hlt := (natDegree_lt_iff_degree_lt hne).mpr
          (Polynomial.mem_degreeLT.mp b₂.2)
        rw [hk0] at hlt
        omega
      exact hb (Subtype.ext (by rw [hb₁zero, hb₂zero]))
    have hbne : (b₁ : (ZMod 3)[X]) - (b₂ : (ZMod 3)[X]) ≠ 0 := by
      intro hzero
      apply hb
      apply Subtype.ext
      exact sub_eq_zero.mp hzero
    have hb₁deg : (b₁ : (ZMod 3)[X]).natDegree < k := by
      by_cases hb₁zero : (b₁ : (ZMod 3)[X]) = 0
      · rw [hb₁zero, natDegree_zero]
        exact hk
      · exact (natDegree_lt_iff_degree_lt hb₁zero).mpr
          (Polynomial.mem_degreeLT.mp b₁.2)
    have hb₂deg : (b₂ : (ZMod 3)[X]).natDegree < k := by
      by_cases hb₂zero : (b₂ : (ZMod 3)[X]) = 0
      · rw [hb₂zero, natDegree_zero]
        exact hk
      · exact (natDegree_lt_iff_degree_lt hb₂zero).mpr
          (Polynomial.mem_degreeLT.mp b₂.2)
    have hdeg : ((b₁ : (ZMod 3)[X]) - (b₂ : (ZMod 3)[X])).natDegree < k :=
      (natDegree_sub_le _ _).trans_lt (max_lt hb₁deg hb₂deg)
    exact (not_dvd_of_natDegree_lt hbne (by simpa using hdeg)) hdvd
  have hgsub : Finset.image g Finset.univ ⊆ windowGoodClasses (k + 1) F := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨b, _, haeq⟩ := ha
    rw [← haeq]
    have hgood : windowGoodClass (k + 1) F (g b) := by
      change IsUnit (g b) ∧ IsUnit (windowMk (k + 1) F - g b)
      have hp0 : (C c + X * (b : (ZMod 3)[X])).coeff 0 ≠ 0 := by
        simpa using hc0
      have hq0 : (F - (C c + X * (b : (ZMod 3)[X]))).coeff 0 ≠ 0 := by
        simpa using sub_ne_zero.mpr hcF.symm
      constructor
      · exact isUnit_mk_X_pow_of_constantCoeff_ne_zero hp0
      · have hunit := isUnit_mk_X_pow_of_constantCoeff_ne_zero
          (r := k + 1) hq0
        change IsUnit (windowMk (k + 1) F -
          windowMk (k + 1) (C c + X * (b : (ZMod 3)[X])))
        rw [← map_sub]
        exact hunit
    unfold windowGoodClasses
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩

  have hcardB : Fintype.card B = 3 ^ k := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) k).toEquiv,
      Fintype.card_pi_const, ZMod.card]
  calc
    3 ^ k = (Finset.univ : Finset B).card := by simp [hcardB]
    _ = (Finset.image g Finset.univ).card := by
      rw [Finset.card_image_of_injective _ hginj]
    _ ≤ (windowGoodClasses (k + 1) F).card := Finset.card_le_card hgsub

/-- 用 $3^k$ 的显式下界放宽相遇判据。 -/
theorem exists_targetPairMod_of_missing_card_add_lt_three_pow
    (r m n : ℕ) (F : (ZMod 3)[X]) (k : ℕ) (hr : r = k + 1)
    (hcard : (windowPMissing r F m).card + (windowQMissing r F n).card < 3 ^ k) :
    ∃ p ∈ irredMonicDegreeFinset m, ∃ q ∈ irredMonicDegreeFinset n,
      targetPairMod r F p.1 q.1 := by
  subst r
  apply exists_targetPairMod_of_missing_card_lt
  exact lt_of_lt_of_le hcard (card_windowGoodClasses_ge F k)

/-- 平凡字符项以外的单个 \((\chi,\psi)\) 项。 -/
def targetPairCharacterTerm (r m n : ℕ) (F : (ZMod 3)[X])
    (z : MulChar (windowRing r) ℂ × MulChar (windowRing r) ℂ) : ℂ :=
  irredCharSum r m z.1 * irredCharSum r n z.2⁻¹ *
    targetJacobiSum r F z.1 z.2

/-- 所有非平凡字符对 \((\chi,\psi)\ne(1,1)\) 的修正项。 -/
def targetNontrivialPairSum (r m n : ℕ) (F : (ZMod 3)[X]) : ℂ :=
  ∑ z ∈ (Finset.univ ×ˢ Finset.univ).erase
    (1, 1), targetPairCharacterTerm r m n F z

/-- 任意目标的平凡主项 \(I_mI_nG_F\)。 -/
def targetPairMainTerm (r m n : ℕ) (F : (ZMod 3)[X]) : ℂ :=
  ((irredMonicDegreeFinset m).card : ℂ) *
    ((irredMonicDegreeFinset n).card : ℂ) *
    (windowGoodClasses r F).card

/-- 平凡字符对的 Jacobi 和就是好类数 \(G_F\)。 -/
theorem targetJacobiSum_one_one (r : ℕ) (F : (ZMod 3)[X]) :
    targetJacobiSum r F 1 1 = (windowGoodClasses r F).card := by
  classical
  have hpoint : ∀ a : windowRing r,
      (1 : MulChar (windowRing r) ℂ)⁻¹ a *
          (1 : MulChar (windowRing r) ℂ) (windowMk r F - a) =
        if windowGoodClass r F a then 1 else 0 := by
    intro a
    by_cases ha : IsUnit a
    · by_cases hFa : IsUnit (windowMk r F - a)
      · rw [inv_one, MulChar.one_apply ha, MulChar.one_apply hFa]
        simp [windowGoodClass, ha, hFa]
      · rw [inv_one, MulChar.map_nonunit (1 : MulChar (windowRing r) ℂ) hFa,
          mul_zero]
        simp [windowGoodClass, ha, hFa]
    · rw [inv_one, MulChar.map_nonunit (1 : MulChar (windowRing r) ℂ) ha,
        zero_mul]
      simp [windowGoodClass, ha]
  calc
    targetJacobiSum r F 1 1 = ∑ a : windowRing r,
        if windowGoodClass r F a then (1 : ℂ) else 0 := by
      rw [targetJacobiSum]
      apply Finset.sum_congr rfl
      intro a _
      rw [hpoint a]
    _ = (windowGoodClasses r F).card := by
      rw [windowGoodClasses, Finset.sum_boole]

/-- **任意目标的主项加非平凡修正**。 -/
theorem targetPairCount_eq_main_add_nontrivial (r m n : ℕ)
    (F : (ZMod 3)[X]) (hm : 1 < m) (hn : 1 < n) :
    (Fintype.card (windowRing r)ˣ : ℂ) ^ 2 * targetPairCount r F m n =
      targetPairMainTerm r m n F + targetNontrivialPairSum r m n F := by
  classical
  let s : Finset (MulChar (windowRing r) ℂ × MulChar (windowRing r) ℂ) :=
    Finset.univ ×ˢ Finset.univ
  let f := targetPairCharacterTerm r m n F
  have hone : f (1, 1) = targetPairMainTerm r m n F := by
    simp only [f, targetPairCharacterTerm, inv_one]
    rw [irredCharSum_one r m hm, irredCharSum_one r n hn,
      targetJacobiSum_one_one]
    exact rfl
  have hmem : (1, 1) ∈ s := by simp [s]
  rw [targetPairCount_eq_double_character_sum r m n F hm hn]
  change (∑ χ ∈ Finset.univ, ∑ ψ ∈ Finset.univ, f (χ, ψ)) = _
  rw [← Finset.sum_product]
  change ∑ z ∈ s, f z = targetPairMainTerm r m n F + ∑ z ∈ s.erase (1, 1), f z
  rw [← hone, ← Finset.add_sum_erase s f hmem]

/-- 非平凡修正严格小于主项时，窗口配对计数非零。 -/
theorem targetPairCount_ne_zero_of_norm_nontrivial_lt_main
    (r m n : ℕ) (F : (ZMod 3)[X]) (hm : 1 < m) (hn : 1 < n)
    (hbound : ‖targetNontrivialPairSum r m n F‖ <
      ((irredMonicDegreeFinset m).card *
        (irredMonicDegreeFinset n).card *
        (windowGoodClasses r F).card : ℝ)) :
    targetPairCount r F m n ≠ 0 := by
  classical
  have hid := targetPairCount_eq_main_add_nontrivial r m n F hm hn
  intro hc
  rw [hc, mul_zero] at hid
  have hmain : targetPairMainTerm r m n F = -targetNontrivialPairSum r m n F :=
    eq_neg_of_add_eq_zero_left hid.symm
  have hnorm : ‖targetPairMainTerm r m n F‖ =
      ‖targetNontrivialPairSum r m n F‖ := by
    rw [hmain, norm_neg]
  have hmainNorm : ‖targetPairMainTerm r m n F‖ =
      ((irredMonicDegreeFinset m).card *
        (irredMonicDegreeFinset n).card *
        (windowGoodClasses r F).card : ℝ) := by
    unfold targetPairMainTerm
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast]
  rw [hmainNorm] at hnorm
  exact (lt_irrefl _ (hnorm ▸ hbound))

/-- **任意目标的条件性终点闭合**：只要满窗口非平凡修正小于主项，
就得到精确的 $(n-1,n)$ 双不可约表示。 -/
theorem exists_irredMonic_pair_eq_F_of_norm_nontrivial_lt_main
    {n : ℕ} (hn : 2 < n) {F : (ZMod 3)[X]}
    (hF : F.Monic) (hFd : F.natDegree = n)
    (hbound : ‖targetNontrivialPairSum n (n - 1) n F‖ <
      ((irredMonicDegreeFinset (n - 1)).card *
        (irredMonicDegreeFinset n).card *
        (windowGoodClasses n F).card : ℝ)) :
    ∃ p q : (ZMod 3)[X],
      p.Monic ∧ p.natDegree = n - 1 ∧ Irreducible p ∧
      q.Monic ∧ q.natDegree = n ∧ Irreducible q ∧ p + q = F := by
  have hnpos : 0 < n := by omega
  have hmlt : 1 < n - 1 := by omega
  have hnlt : 1 < n := by omega
  have hc : targetPairCount n F (n - 1) n ≠ 0 :=
    targetPairCount_ne_zero_of_norm_nontrivial_lt_main
      n (n - 1) n F hmlt hnlt hbound
  exact exists_irredMonic_pair_eq_F_of_targetPairCount_ne_zero
    hnpos hF hFd hc

/-- 剩余类 $a$ 中该次数的不可约代表数（复计数）。 -/
def irredClassCount (r d : ℕ) (a : windowRing r) : ℂ :=
  ∑ p ∈ irredMonicDegreeFinset d,
    if windowMk r p.1 = a then 1 else 0

/-- 缺失类集合上的 Fourier 和 $\sum_{a\in M}\chi^{-1}(a)$。 -/
def missingClassCharSum (r : ℕ) (M : Finset (windowRing r))
    (χ : MulChar (windowRing r) ℂ) : ℂ :=
  ∑ a ∈ M, χ⁻¹ a

/-- 缺失类上的正交性总和为零，并分离平凡字符项。 -/
theorem irredCard_mul_missingCard_add_nontrivial (r d : ℕ)
    (M : Finset (windowRing r)) (hd : 1 < d)
    (hMunit : ∀ a ∈ M, IsUnit a)
    (hMmissing : ∀ a ∈ M, a ∉ irredWindowClasses r d) :
    ((irredMonicDegreeFinset d).card * M.card : ℂ) +
      ∑ χ ∈ (Finset.univ.erase (1 : MulChar (windowRing r) ℂ)),
        irredCharSum r d χ * missingClassCharSum r M χ = 0 := by
  classical
  let φ : ℂ := Fintype.card (windowRing r)ˣ
  have hzero : ∀ a ∈ M, irredClassCount r d a = 0 := by
    intro a ha
    rw [irredClassCount]
    apply Finset.sum_eq_zero
    intro p hp
    have hne : windowMk r p.1 ≠ a := by
      intro hpa
      apply hMmissing a ha
      rw [irredWindowClasses, Finset.mem_image]
      exact ⟨p, hp, hpa⟩
    rw [ite_eq_right hne]
  have hpoint : ∀ a ∈ M, ∀ p ∈ irredMonicDegreeFinset d,
      ∑ χ : MulChar (windowRing r) ℂ,
        χ (windowMk r p.1) * χ⁻¹ a =
      if windowMk r p.1 = a then φ else 0 := by
    intro a ha p hp
    let U : (windowRing r)ˣ := irredWindowUnit p hp hd
    have hU : (U : windowRing r) = windowMk r p.1 :=
      irredWindowUnit_val p hp hd
    rw [← hU]
    simpa [eq_comm, φ] using sum_mulChar_unit_apply_mul_inv_eq U a
  have horth :
      ∑ χ : MulChar (windowRing r) ℂ,
        irredCharSum r d χ * missingClassCharSum r M χ = 0 := by
    calc
      _ = ∑ χ : MulChar (windowRing r) ℂ,
            ∑ p ∈ irredMonicDegreeFinset d, ∑ a ∈ M,
              χ (windowMk r p.1) * χ⁻¹ a := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [irredCharSum, missingClassCharSum, Finset.sum_mul_sum]
      _ = ∑ p ∈ irredMonicDegreeFinset d, ∑ a ∈ M,
            ∑ χ : MulChar (windowRing r) ℂ,
              χ (windowMk r p.1) * χ⁻¹ a := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
      _ = ∑ p ∈ irredMonicDegreeFinset d, ∑ a ∈ M,
            if windowMk r p.1 = a then φ else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro a ha
          exact hpoint a ha p hp
      _ = φ * ∑ a ∈ M, irredClassCount r d a := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [irredClassCount, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          split_ifs <;> ring
      _ = 0 := by
          rw [Finset.sum_eq_zero hzero, mul_zero]
  have hone : irredCharSum r d (1 : MulChar (windowRing r) ℂ) *
      missingClassCharSum r M 1 = ((irredMonicDegreeFinset d).card * M.card : ℂ) := by
    rw [irredCharSum_one r d hd]
    have hS : missingClassCharSum r M 1 = (M.card : ℂ) := by
      rw [missingClassCharSum]
      calc
        ∑ a ∈ M, (1 : MulChar (windowRing r) ℂ)⁻¹ a =
            ∑ a ∈ M, (1 : MulChar (windowRing r) ℂ) a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [inv_one]
        _ = ∑ a ∈ M, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact MulChar.one_apply (hMunit a ha)
        _ = (M.card : ℂ) := by simp
    rw [hS]
  rw [← Finset.add_sum_erase Finset.univ
    (fun χ => irredCharSum r d χ * missingClassCharSum r M χ)
    (Finset.mem_univ (1 : MulChar (windowRing r) ℂ)), hone] at horth
  exact horth

/-- 缺失类 Fourier 系数的平方和恒等式。 -/
theorem missingClassCharSum_normSq_sum (r : ℕ)
    (M : Finset (windowRing r)) (hMunit : ∀ a ∈ M, IsUnit a) :
    ∑ χ : MulChar (windowRing r) ℂ,
        Complex.normSq (missingClassCharSum r M χ) =
      (Fintype.card (windowRing r)ˣ * M.card : ℝ) := by
  classical
  have hpoint : ∀ a ∈ M, ∀ b ∈ M,
      ∑ χ : MulChar (windowRing r) ℂ,
        χ a * χ⁻¹ b =
      if a = b then (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
    intro a ha b hb
    let U : (windowRing r)ˣ := (hMunit a ha).unit
    have hU : (U : windowRing r) = a := (hMunit a ha).unit_spec
    rw [← hU]
    simpa [eq_comm] using sum_mulChar_unit_apply_mul_inv_eq U b
  have hcomplex :
      ∑ χ : MulChar (windowRing r) ℂ,
          (star (missingClassCharSum r M χ) * missingClassCharSum r M χ) =
        (Fintype.card (windowRing r)ˣ * M.card : ℂ) := by
    calc
      _ = ∑ χ : MulChar (windowRing r) ℂ,
            ∑ a ∈ M, ∑ b ∈ M, χ a * χ⁻¹ b := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [missingClassCharSum, star_sum]
          simp_rw [MulChar.star_apply', inv_inv]
          rw [Finset.sum_mul_sum]
      _ = ∑ a ∈ M, ∑ b ∈ M, ∑ χ : MulChar (windowRing r) ℂ,
            χ a * χ⁻¹ b := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
      _ = ∑ a ∈ M, ∑ b ∈ M,
            if a = b then (Fintype.card (windowRing r)ˣ : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hpoint a ha b hb
      _ = ∑ a ∈ M, (Fintype.card (windowRing r)ˣ : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_ite_eq M a (fun _ =>
            (Fintype.card (windowRing r)ˣ : ℂ))]
          simp [ha]
      _ = (Fintype.card (windowRing r)ˣ * M.card : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hrepoint : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
    intro z
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_sum] at hre
  have hleft : ∑ χ : MulChar (windowRing r) ℂ,
      (star (missingClassCharSum r M χ) * missingClassCharSum r M χ).re =
      ∑ χ : MulChar (windowRing r) ℂ,
        Complex.normSq (missingClassCharSum r M χ) := by
    apply Finset.sum_congr rfl
    intro χ _
    exact hrepoint (missingClassCharSum r M χ)
  rw [hleft] at hre
  exact hre.trans (by norm_cast)

/-- 由非平凡特征和的统一上界控制缺失类数的二阶矩形式。

这里保留最显式的常数：$s$ 是非平凡字符集，$\varphi=|R_r^\times|$，
$I_d$ 是该次数不可约式总数。结论为
$$I_d^2|M|\le |s|\,\varphi\,B^2.$$ -/
theorem irredCard_sq_mul_missingCard_le_of_char_bound
    (r d : ℕ) (M : Finset (windowRing r)) (hd : 1 < d)
    (hMunit : ∀ a ∈ M, IsUnit a)
    (hMmissing : ∀ a ∈ M, a ∉ irredWindowClasses r d)
    (B : ℝ) (hB : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r d χ‖ ≤ B) :
    ((irredMonicDegreeFinset d).card : ℝ) ^ 2 * (M.card : ℝ) ≤
      ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
        (Fintype.card (windowRing r)ˣ : ℝ) * B ^ 2 := by
  classical
  let s := Finset.univ.erase (1 : MulChar (windowRing r) ℂ)
  let A : MulChar (windowRing r) ℂ → ℂ := irredCharSum r d
  let S : MulChar (windowRing r) ℂ → ℂ := missingClassCharSum r M
  let I : ℝ := (irredMonicDegreeFinset d).card
  let μ : ℝ := (M.card : ℝ)
  let φ : ℝ := (Fintype.card (windowRing r)ˣ : ℝ)
  have hid := irredCard_mul_missingCard_add_nontrivial r d M hd hMunit hMmissing
  have hre := congrArg Complex.re hid
  rw [Complex.add_re, Complex.re_sum] at hre
  have hmainre : ((irredMonicDegreeFinset d).card : ℂ) * (M.card : ℂ) =
      (((irredMonicDegreeFinset d).card * M.card : ℕ) : ℂ) := by
    norm_cast
  rw [hmainre] at hre
  norm_cast at hre
  have hzero : I * μ + ∑ χ ∈ s, (A χ * S χ).re = 0 := by
    have hI : I = (irredMonicDegreeFinset d).card := rfl
    have hμ : μ = (M.card : ℝ) := rfl
    have hs : s = Finset.univ.erase (1 : MulChar (windowRing r) ℂ) := rfl
    have hA : A = irredCharSum r d := rfl
    have hS : S = missingClassCharSum r M := rfl
    rw [hI, hμ, hs]
    simp_rw [hA, hS]
    exact_mod_cast hre
  have hsum : I * μ = ∑ χ ∈ s, -(A χ * S χ).re := by
    calc
      I * μ = -∑ χ ∈ s, (A χ * S χ).re := eq_neg_of_add_eq_zero_left hzero
      _ = ∑ χ ∈ s, -(A χ * S χ).re := by rw [Finset.sum_neg_distrib]
  have hleabs : ∀ χ ∈ s, -(A χ * S χ).re ≤ ‖A χ‖ * ‖S χ‖ := by
    intro χ _
    have h₁ : -(A χ * S χ).re ≤ |(A χ * S χ).re| := neg_le_abs _
    have h₂ : |(A χ * S χ).re| ≤ ‖A χ * S χ‖ := Complex.abs_re_le_norm _
    rw [Complex.norm_mul] at h₂
    exact h₁.trans h₂
  have hC : I * μ ≤ ∑ χ ∈ s, ‖A χ‖ * ‖S χ‖ := by
    rw [hsum]
    exact Finset.sum_le_sum hleabs
  have hInonneg : 0 ≤ I := by positivity
  have hμnonneg : 0 ≤ μ := by positivity
  have hCnonneg : 0 ≤ ∑ χ ∈ s, ‖A χ‖ * ‖S χ‖ := by
    apply Finset.sum_nonneg
    intro χ _
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : (I * μ) ^ 2 ≤
      (∑ χ ∈ s, ‖A χ‖ ^ 2) * ∑ χ ∈ s, ‖S χ‖ ^ 2 := by
    have hself : (I * μ) ^ 2 ≤ (∑ χ ∈ s, ‖A χ‖ * ‖S χ‖) ^ 2 := by
      simpa only [pow_two] using
        mul_self_le_mul_self (mul_nonneg hInonneg hμnonneg) hC
    exact hself.trans
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun χ => ‖A χ‖) (fun χ => ‖S χ‖))
  have hAsq : ∀ χ ∈ s, ‖A χ‖ ^ 2 ≤ B ^ 2 := by
    intro χ hχ
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hB χ (Finset.mem_erase.mp hχ).1) 2
  have hA : (∑ χ ∈ s, ‖A χ‖ ^ 2) ≤ (s.card : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _χ ∈ s, B ^ 2 := Finset.sum_le_sum hAsq
      _ = (s.card : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
  have hSall : ∑ χ : MulChar (windowRing r) ℂ, ‖S χ‖ ^ 2 = φ * μ := by
    have hparse := missingClassCharSum_normSq_sum r M hMunit
    simpa only [S, Complex.normSq_eq_norm_sq, φ, μ, Nat.cast_mul] using hparse
  have hS : (∑ χ ∈ s, ‖S χ‖ ^ 2) ≤ φ * μ := by
    calc
      _ ≤ ∑ χ : MulChar (windowRing r) ℂ, ‖S χ‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        intro χ _ _
        exact sq_nonneg _
      _ = φ * μ := hSall
  have hprod : (∑ χ ∈ s, ‖A χ‖ ^ 2) * (∑ χ ∈ s, ‖S χ‖ ^ 2) ≤
      ((s.card : ℝ) * B ^ 2) * (φ * μ) := by
    exact mul_le_mul hA hS (Finset.sum_nonneg fun χ _ => sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg B))
  have hraw : (I ^ 2 * μ) * μ ≤ ((s.card : ℝ) * φ * B ^ 2) * μ := by
    have := hsq.trans hprod
    nlinarith only [this]
  have hfinal : I ^ 2 * μ ≤ (s.card : ℝ) * φ * B ^ 2 := by
    by_cases hμ0 : μ = 0
    · rw [hμ0, mul_zero]
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sq_nonneg B)
    · have hμpos : 0 < μ := lt_of_le_of_ne hμnonneg (Ne.symm hμ0)
      nlinarith only [hraw, hμpos, sq_nonneg μ]
  have hI : I = (irredMonicDegreeFinset d).card := rfl
  have hμ : μ = (M.card : ℝ) := rfl
  have hs : s = Finset.univ.erase (1 : MulChar (windowRing r) ℂ) := rfl
  have hφ : φ = (Fintype.card (windowRing r)ˣ : ℝ) := rfl
  simpa only [hI, hμ, hs, hφ] using hfinal

/-- 给定单特征和上界 $B$ 后，缺失类数的显式预算 $|s|\varphi B^2/I_d^2$。 -/
def missingCharBudget (r d : ℕ) (B : ℝ) : ℝ :=
  ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
    (Fintype.card (windowRing r)ˣ : ℝ) * B ^ 2 /
      ((irredMonicDegreeFinset d).card : ℝ) ^ 2

/-- 缺失类数不超过其 Fourier 预算。 -/
theorem missingCard_le_missingCharBudget
    (r d : ℕ) (M : Finset (windowRing r)) (hd : 1 < d)
    (hMunit : ∀ a ∈ M, IsUnit a)
    (hMmissing : ∀ a ∈ M, a ∉ irredWindowClasses r d)
    (B : ℝ) (hB : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r d χ‖ ≤ B)
    (hI : 0 < ((irredMonicDegreeFinset d).card : ℝ)) :
    (M.card : ℝ) ≤ missingCharBudget r d B := by
  have hmain := irredCard_sq_mul_missingCard_le_of_char_bound
    r d M hd hMunit hMmissing B hB
  rw [missingCharBudget]
  rw [le_div_iff₀ (sq_pos_of_pos hI)]
  nlinarith only [hmain]

/-- $P$ 端缺失类的单位与缺失条件。 -/
theorem windowPMissing_unit_and_missing (r m : ℕ) (F : (ZMod 3)[X]) :
    (∀ a ∈ windowPMissing r F m, IsUnit a) ∧
    (∀ a ∈ windowPMissing r F m, a ∉ irredWindowClasses r m) := by
  classical
  constructor
  · intro a ha
    have haGood : a ∈ windowGoodClasses r F := (Finset.mem_filter.mp ha).1
    have hgood : windowGoodClass r F a := by
      exact (Finset.mem_filter.mp haGood).2
    exact hgood.1
  · intro a ha
    exact (Finset.mem_filter.mp ha).2

/-- $a\mapsto F-a$ 是对合，因而单射。 -/
theorem targetReflect_injective (r : ℕ) (F : (ZMod 3)[X]) :
    Function.Injective (fun a : windowRing r => windowMk r F - a) := by
  intro a b h
  have h' : windowMk r F - a = windowMk r F - b := h
  calc
    a = windowMk r F - (windowMk r F - a) := by ring
    _ = windowMk r F - (windowMk r F - b) := by rw [h']
    _ = b := by ring

/-- $Q$ 端缺失类在 $b=F-a$ 坐标下的像。 -/
def windowQMissingClasses (r : ℕ) (F : (ZMod 3)[X]) (n : ℕ) :
    Finset (windowRing r) :=
  (windowQMissing r F n).image (fun a => windowMk r F - a)

theorem card_windowQMissingClasses (r n : ℕ) (F : (ZMod 3)[X]) :
    (windowQMissingClasses r F n).card = (windowQMissing r F n).card :=
  Finset.card_image_of_injective _ (targetReflect_injective r F)

/-- $Q$ 端缺失像的单位与缺失条件。 -/
theorem windowQMissingClasses_unit_and_missing (r n : ℕ) (F : (ZMod 3)[X]) :
    (∀ b ∈ windowQMissingClasses r F n, IsUnit b) ∧
    (∀ b ∈ windowQMissingClasses r F n, b ∉ irredWindowClasses r n) := by
  classical
  constructor
  · intro b hb
    rw [windowQMissingClasses, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have haGood : a ∈ windowGoodClasses r F := (Finset.mem_filter.mp ha).1
    exact (Finset.mem_filter.mp haGood).2.2
  · intro b hb
    rw [windowQMissingClasses, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact (Finset.mem_filter.mp ha).2

/-- 用较小的正计数下界 $L_d$ 放大 Fourier 预算。 -/
theorem missingCharBudget_le_of_count_lower_bound
    (r d : ℕ) (B L : ℝ) (hL : 0 < L)
    (hLd : L ≤ ((irredMonicDegreeFinset d).card : ℝ)) :
    missingCharBudget r d B ≤
      ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
        (Fintype.card (windowRing r)ˣ : ℝ) * B ^ 2 / L ^ 2 := by
  have hLsq : L ^ 2 ≤ ((irredMonicDegreeFinset d).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ hL.le hLd 2
  have hnum : 0 ≤ ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
      (Fintype.card (windowRing r)ˣ : ℝ) * B ^ 2 := by positivity
  exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos hL) hLsq

/-- 每个正次数都有首一不可约多项式。 -/
theorem exists_monic_irreducible_natDegree (d : ℕ) (hd : 0 < d) :
    ∃ p : (ZMod 3)[X], p.Monic ∧ p.natDegree = d ∧ Irreducible p := by
  have : NeZero d := ⟨by omega⟩
  let E := FiniteField.Extension (ZMod 3) 3 d
  let _ : Algebra (ZMod 3) E := FiniteField.instAlgebraExtension (ZMod 3) 3 d
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 3) E
  have hint : IsIntegral (ZMod 3) α := IsIntegral.of_finite (ZMod 3) α
  have hprim := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 3) α).mp hα
  have hfin : Module.finrank (ZMod 3) E = d :=
    FiniteField.finrank_extension (ZMod 3) 3 d
  have hdeg : (minpoly (ZMod 3) α).natDegree = d := hprim.trans hfin
  exact ⟨minpoly (ZMod 3) α, minpoly.monic hint, hdeg, minpoly.irreducible hint⟩

/-- 窗口有限集中的不可约式计数恒等于既有 `irredCount d`。 -/
theorem card_irredMonicDegreeFinset_eq_irredCount (d : ℕ) :
    (irredMonicDegreeFinset d).card = FormalDerivativeParity.irredCount d := by
  rfl

/-- 每个正次数的窗口不可约式计数严格为正。 -/
theorem card_irredMonicDegreeFinset_pos (d : ℕ) (hd : 0 < d) :
    0 < (irredMonicDegreeFinset d).card := by
  classical
  obtain ⟨p, hmonic, hdeg, hirr⟩ := exists_monic_irreducible_natDegree d hd
  let P : MonicDegree d := ⟨p, hmonic, hdeg⟩
  have hP : P ∈ irredMonicDegreeFinset d := Finset.mem_filter.mpr
    ⟨Finset.mem_univ P, hirr⟩
  exact Finset.card_pos.mpr ⟨P, hP⟩

/-- **第一步的条件性相遇定理**：若两端的单特征和预算之和小于 $3^k$，
则同一个窗口类给出正确次数的双不可约配对。

尚未证明的解析输入只有：非平凡 $A_d(\chi)$ 的上界 $B_d$，
以及把 $I_d$ 的渐近下界代入预算后的数值验证。 -/
theorem exists_targetPairMod_of_char_bounds
    (r m n : ℕ) (F : (ZMod 3)[X]) (k : ℕ) (hr : r = k + 1)
    (hm : 1 < m) (hn : 1 < n) (Bm Bn : ℝ)
    (hBm : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r m χ‖ ≤ Bm)
    (hBn : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r n χ‖ ≤ Bn)
    (hsum : missingCharBudget r m Bm + missingCharBudget r n Bn < (3 ^ k : ℝ)) :
    ∃ p ∈ irredMonicDegreeFinset m, ∃ q ∈ irredMonicDegreeFinset n,
      targetPairMod r F p.1 q.1 := by
  classical
  have hIm : 0 < ((irredMonicDegreeFinset m).card : ℝ) := by
    exact_mod_cast card_irredMonicDegreeFinset_pos m (by omega)
  have hIn : 0 < ((irredMonicDegreeFinset n).card : ℝ) := by
    exact_mod_cast card_irredMonicDegreeFinset_pos n (by omega)
  obtain ⟨hPunit, hPmissing⟩ := windowPMissing_unit_and_missing r m F
  have hP := missingCard_le_missingCharBudget r m (windowPMissing r F m)
    hm hPunit hPmissing Bm hBm hIm
  obtain ⟨hQunit, hQmissing⟩ := windowQMissingClasses_unit_and_missing r n F
  have hQ := missingCard_le_missingCharBudget r n (windowQMissingClasses r F n)
    hn hQunit hQmissing Bn hBn hIn
  rw [card_windowQMissingClasses] at hQ
  have hcards : (windowPMissing r F m).card + (windowQMissing r F n).card < 3 ^ k := by
    have hreal : ((windowPMissing r F m).card : ℝ) +
        ((windowQMissing r F n).card : ℝ) < (3 ^ k : ℝ) := by
      exact (add_le_add hP hQ).trans_lt hsum
    exact_mod_cast hreal
  exact exists_targetPairMod_of_missing_card_add_lt_three_pow
    r m n F k hr hcards

/-- 以任意显式预算上界 $U_m,U_n$ 表述的相遇定理。 -/
theorem exists_targetPairMod_of_budget_upper_bounds
    (r m n : ℕ) (F : (ZMod 3)[X]) (k : ℕ) (hr : r = k + 1)
    (hm : 1 < m) (hn : 1 < n) (Bm Bn Um Un : ℝ)
    (hBm : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r m χ‖ ≤ Bm)
    (hBn : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r n χ‖ ≤ Bn)
    (hUm : missingCharBudget r m Bm ≤ Um)
    (hUn : missingCharBudget r n Bn ≤ Un)
    (hsum : Um + Un < (3 ^ k : ℝ)) :
    ∃ p ∈ irredMonicDegreeFinset m, ∃ q ∈ irredMonicDegreeFinset n,
      targetPairMod r F p.1 q.1 := by
  apply exists_targetPairMod_of_char_bounds r m n F k hr hm hn Bm Bn hBm hBn
  exact (add_le_add hUm hUn).trans_lt hsum

end GoldbachWindow
