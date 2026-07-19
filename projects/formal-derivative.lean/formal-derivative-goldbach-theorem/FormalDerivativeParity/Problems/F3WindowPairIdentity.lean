/-
Copyright (c) 2026 Goldbach formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalDerivativeParity.Problems.F3WindowCharacter
import FormalDerivativeParity.Problems.MonicDegreeFintype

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
  simpa using dvd_refl ((X : (ZMod 3)[X]) ^ r)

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

end GoldbachWindow
