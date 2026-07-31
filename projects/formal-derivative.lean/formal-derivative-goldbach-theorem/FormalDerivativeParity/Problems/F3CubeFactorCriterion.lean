import FormalDerivativeParity.Problems.F3HitSieve
import FormalDerivativeParity.Problems.F3TraceNormCount
import FormalDerivativeParity.Problems.F3WindowRuleParts
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

set_option linter.style.haveILetI false

/-!
# 立方族命中的半次因子判据（block17）

`cubeHit` 要求低次端 $P_\beta=H^3-\minpoly\beta$ 不可约。本模块把
“可约”精确改写为“存在次数不超过 $\deg P_\beta/2$ 的不可约因子”，
从而把后续筛法按因子次数 $d\le(n-1)/2$ 分层，而不必把大因子尾项
误当成已经控制。

主要结果：

* `exists_irreducible_dvd_natDegree_le_half`：任意次数 $m>0$ 的可约多项式
  有不可约因子 $g$ 满足 $1\le\deg g\le m/2$；
* `irreducible_iff_no_small_irreducible_factor`：首一、次数 $m\ge2$ 时，
  不可约当且仅当没有上述小不可约因子；
* `cubeHit_iff_no_small_factor`：在 $n=3^k$ 的合法高次端上，
  `cubeHit` 等价于存在迹 $1$ 的 $\beta$，使 $P_\beta$ 没有次数
  $\le(3h-1)/2$ 的不可约因子。

这只是结构归约，**不**声称小因子计数已经足以给出正性；
$d>(n-1)/2$ 的因子不可能出现两个，但单个大因子仍使 $P_\beta$ 可约，
这正是筛法的大因子尾项。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

attribute [local instance] Classical.propDecidable

/-- 可约且次数为正的多项式有次数不超过一半的不可约因子。 -/
theorem exists_irreducible_dvd_natDegree_le_half {K : Type*} [Field K]
    {f : K[X]} (hfdeg : 0 < f.natDegree) (hred : ¬Irreducible f) :
    ∃ g : K[X], Irreducible g ∧ g ∣ f ∧ 0 < g.natDegree ∧
      g.natDegree ≤ f.natDegree / 2 := by
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hfdeg
    exact lt_irrefl 0 hfdeg
  obtain ⟨g, hgirr, hgdvd⟩ := exists_irreducible_of_natDegree_pos hfdeg
  obtain ⟨q, hq⟩ := hgdvd
  have hfg : f = g * q := hq
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfg
    exact hf0 hfg
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfg
    exact hf0 hfg
  have hgpos : 0 < g.natDegree := by
    by_contra h
    have hgdeg : g.natDegree = 0 := Nat.eq_zero_of_not_pos h
    exact hgirr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hg0, hgdeg]
      rfl))
  have hqpos : 0 < q.natDegree := by
    by_contra h
    have hqdeg : q.natDegree = 0 := Nat.eq_zero_of_not_pos h
    have hqunit : IsUnit q := isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hq0, hqdeg]
      rfl)
    have hirr : Irreducible f := by
      rw [hfg]
      exact (irreducible_mul_isUnit hqunit).mpr hgirr
    exact hred hirr
  have hdeg : f.natDegree = g.natDegree + q.natDegree := by
    rw [hfg, natDegree_mul hg0 hq0]
  by_cases hsmall : g.natDegree ≤ f.natDegree / 2
  · exact ⟨g, hgirr, ⟨q, hq⟩, hgpos, hsmall⟩
  · obtain ⟨h, hirrh, hhdvd⟩ := exists_irreducible_of_natDegree_pos hqpos
    have hq_dvd_f : q ∣ f := ⟨g, by rw [hfg, mul_comm]⟩
    have hh_dvd_f : h ∣ f := dvd_trans hhdvd hq_dvd_f
    have hdeg_hq : h.natDegree ≤ q.natDegree := natDegree_le_of_dvd hhdvd hq0
    have hhpos : 0 < h.natDegree := by
      obtain ⟨r, hr⟩ := hhdvd
      have hh0 : h ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hr
        exact hq0 hr
      by_contra hz
      have hdeg0 : h.natDegree = 0 := Nat.eq_zero_of_not_pos hz
      exact hirrh.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hh0, hdeg0]
        rfl))
    refine ⟨h, hirrh, hh_dvd_f, hhpos, ?_⟩
    rw [hdeg] at hsmall ⊢
    omega

/-- 首一、次数至少 $2$ 的多项式不可约当且仅当没有半次以下的不可约因子。 -/
theorem irreducible_iff_no_small_irreducible_factor {K : Type*} [Field K]
    {f : K[X]} (hfmonic : f.Monic) (hfdeg : 2 ≤ f.natDegree) :
    Irreducible f ↔
      ¬∃ g : K[X], Irreducible g ∧ g ∣ f ∧ 0 < g.natDegree ∧
        g.natDegree ≤ f.natDegree / 2 := by
  constructor
  · intro hirr ⟨g, hgirr, hgdvd, hgpos, hgle⟩
    obtain ⟨q, hq⟩ := hgdvd
    have hf0 : f ≠ 0 := hfmonic.ne_zero
    have hg0 : g ≠ 0 := by
      intro h
      rw [h, zero_mul] at hq
      exact hf0 hq
    have hq0 : q ≠ 0 := by
      intro h
      rw [h, mul_zero] at hq
      exact hf0 hq
    have hgunit_or_qunit := (irreducible_iff.mp hirr).2 hq
    rcases hgunit_or_qunit with hgu | hqu
    · exact hgirr.not_isUnit hgu
    · have hqdeg0 : q.natDegree = 0 := by
        have hd := isUnit_iff_degree_eq_zero.mp hqu
        have hd' : q.natDegree = 0 := by
          by_contra hn0
          have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero hn0
          rw [degree_eq_natDegree hq0] at hd
          exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) hd
        exact hd'
      have hdeg : f.natDegree = g.natDegree + q.natDegree := by
        rw [hq, natDegree_mul hg0 hq0]
      have hgle' : g.natDegree ≤ g.natDegree / 2 := by
        rw [hdeg, hqdeg0, add_zero] at hgle
        exact hgle
      omega
  · intro hno
    by_contra hred
    exact hno (exists_irreducible_dvd_natDegree_le_half
      (lt_of_lt_of_le (by norm_num) hfdeg) hred)

/-- 目标层低次端的次数公式：$n=3h$ 时 $\deg(H^3-Q)=n-1$。 -/
lemma cubeLowEnd_natDegree {n h : ℕ} (hn : n = 3 * h)
    {H Q : (ZMod 3)[X]} (hH : H.Monic) (hHdeg : H.natDegree = h)
    (hQ : Q.Monic) (hQdeg : Q.natDegree = n) (hh : 0 < h)
    (hQnext : Q.nextCoeff = -1) :
    (H ^ 3 - Q).Monic ∧ (H ^ 3 - Q).natDegree = n - 1 := by
  subst n
  exact P_monic_degree_sub_one H Q h hH hHdeg hh hQ hQdeg hQnext

/-- 单个目标的命中与半次因子形式等价。 -/
theorem cubeHitAt_iff_no_small_factor {n k h : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k) (hnh : n = 3 * h)
    (H : (ZMod 3)[X]) (hH : H.Monic) (hHdeg : H.natDegree = h) :
    (∃ β ∈ traceOneSet n, Irreducible (H ^ 3 - minpoly (ZMod 3) β)) ↔
      ∃ β ∈ traceOneSet n,
        ¬∃ g : (ZMod 3)[X], Irreducible g ∧
          g ∣ (H ^ 3 - minpoly (ZMod 3) β) ∧ 0 < g.natDegree ∧
          g.natDegree ≤ (n - 1) / 2 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hh : 0 < h := by
    rw [hnh] at hn0
    omega
  constructor
  · rintro ⟨β, hβmem, hirr⟩
    have hβtr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 :=
      mem_traceOneSet β |>.mp hβmem
    obtain ⟨hQmon, hQirr, hQdeg⟩ :=
      minpoly_monic_irreducible_of_trace_one hk hn β hβtr
    have hQnext : (minpoly (ZMod 3) β).nextCoeff = -1 :=
      minpoly_nextCoeff_of_trace_one hk hn β hβtr
    obtain ⟨hPmon, hPdeg⟩ :=
      cubeLowEnd_natDegree hnh hH hHdeg hQmon hQdeg hh hQnext
    refine ⟨β, hβmem, ?_⟩
    have hPdeg2 : 2 ≤ (H ^ 3 - minpoly (ZMod 3) β).natDegree := by
      rw [hPdeg]
      omega
    have hsmall := (irreducible_iff_no_small_irreducible_factor hPmon hPdeg2).mp hirr
    intro hex
    apply hsmall
    obtain ⟨g, hgirr, hgdvd, hgpos, hgle⟩ := hex
    refine ⟨g, hgirr, hgdvd, hgpos, ?_⟩
    rw [hPdeg]
    exact hgle
  · rintro ⟨β, hβmem, hno⟩
    have hβtr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 :=
      mem_traceOneSet β |>.mp hβmem
    obtain ⟨hQmon, hQirr, hQdeg⟩ :=
      minpoly_monic_irreducible_of_trace_one hk hn β hβtr
    have hQnext : (minpoly (ZMod 3) β).nextCoeff = -1 :=
      minpoly_nextCoeff_of_trace_one hk hn β hβtr
    obtain ⟨hPmon, hPdeg⟩ :=
      cubeLowEnd_natDegree hnh hH hHdeg hQmon hQdeg hh hQnext
    have hPdeg2 : 2 ≤ (H ^ 3 - minpoly (ZMod 3) β).natDegree := by
      rw [hPdeg]
      omega
    have hno' : ¬∃ g : (ZMod 3)[X], Irreducible g ∧
        g ∣ (H ^ 3 - minpoly (ZMod 3) β) ∧ 0 < g.natDegree ∧
        g.natDegree ≤ (H ^ 3 - minpoly (ZMod 3) β).natDegree / 2 := by
      rw [hPdeg]
      exact hno
    exact ⟨β, hβmem,
      (irreducible_iff_no_small_irreducible_factor hPmon hPdeg2).mpr hno'⟩

/-- **`cubeHit` 的半次因子形式**：每个首一 $n/3$ 次目标 $H$ 都有
迹 $1$ 的 $\beta$，使 $H^3-\minpoly\beta$ 没有次数 $\le(n-1)/2$
的不可约因子。 -/
theorem cubeHit_iff_no_small_factor {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    cubeHit n ↔
      ∀ H : (ZMod 3)[X], H.Monic → H.natDegree = n / 3 →
        ∃ β ∈ traceOneSet n,
          ¬∃ g : (ZMod 3)[X], Irreducible g ∧
            g ∣ (H ^ 3 - minpoly (ZMod 3) β) ∧ 0 < g.natDegree ∧
            g.natDegree ≤ (n - 1) / 2 := by
  have hdvd : 3 ∣ n := by
    rw [hn]
    refine ⟨3 ^ (k - 1), ?_⟩
    have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk', pow_succ]
    exact (mul_comm _ _).symm
  have hnh : n = 3 * (n / 3) := (Nat.mul_div_cancel' hdvd).symm
  constructor
  · intro hhit H hH hHdeg
    exact (cubeHitAt_iff_no_small_factor hk hn hnh H hH hHdeg).mp
      (hhit H hH hHdeg)
  · intro hno H hH hHdeg
    exact (cubeHitAt_iff_no_small_factor hk hn hnh H hH hHdeg).mpr
      (hno H hH hHdeg)

/-- 合法高次端在底域点 $a$ 的取值等于 $a-\beta$ 的范数（$n$ 奇）。 -/
theorem minpoly_eval_eq_norm_sub {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1)
    (a : ZMod 3) :
    (minpoly (ZMod 3) β).eval a = Algebra.norm (ZMod 3)
      (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hfr : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  have h3card : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hsum : ∑ i ∈ Finset.range n, 3 ^ i = (3 ^ n - 1) / 2 :=
    sum_pow_three' n
  have hnorm := FiniteField.algebraMap_norm_eq_pow_sum (K := ZMod 3)
    (L := FiniteField.Extension (ZMod 3) 3 n)
    (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β)
  rw [hfr, h3card, hsum] at hnorm
  apply (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)).injective
  rw [hnorm]
  have hroots := map_minpoly_eq_prod_orbit hk hn β htr
  have heval : algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
      ((minpoly (ZMod 3) β).eval a) =
      ∏ i ∈ Finset.range n,
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β ^ 3 ^ i) := by
    rw [← Polynomial.eval₂_at_apply, ← eval_map, hroots]
    simp [eval_prod, eval_sub, eval_X, eval_C, eval_pow]
  rw [heval]
  have hnpow : (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β) ^
      ((3 ^ n - 1) / 2) =
      ∏ i ∈ Finset.range n,
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β) ^ 3 ^ i := by
    rw [← hsum, Finset.prod_pow_eq_pow_sum]
  rw [hnpow]
  have hfix : ∀ i : ℕ,
      algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a ^ 3 ^ i =
        algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a := by
    intro i
    induction i with
    | zero =>
        rw [show (3 : ℕ) ^ 0 = 1 from rfl, pow_one]
    | succ i ih =>
        calc algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a ^ 3 ^ (i + 1)
            = (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a ^ 3 ^ i) ^ 3 := by
              rw [pow_succ, pow_mul]
          _ = algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a ^ 3 := by rw [ih]
          _ = algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a := by
              rw [← map_pow, zmod3_cube_self]
  haveI : CharP (FiniteField.Extension (ZMod 3) 3 n) 3 :=
    (Algebra.charP_iff (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) 3).mp
      (ZMod.charP 3)
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_pow_char_pow, hfix]

/-- 低次端在 $a$ 处有根 iff $N(a-\beta)=H(a)^3$。 -/
theorem cubeLowEnd_isRoot_iff_norm {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1)
    (H : (ZMod 3)[X]) (a : ZMod 3) :
    (H ^ 3 - minpoly (ZMod 3) β).IsRoot a ↔
      Algebra.norm (ZMod 3)
          (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β) =
        H.eval a ^ 3 := by
  rw [IsRoot.def, eval_sub, eval_pow]
  rw [minpoly_eval_eq_norm_sub hk hn β htr a]
  exact sub_eq_zero.trans eq_comm

/-- 低次端被一次式 $X-a$ 整除 iff 同一范数方程成立。 -/
theorem cubeLowEnd_X_sub_C_dvd_iff_norm {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1)
    (H : (ZMod 3)[X]) (a : ZMod 3) :
    X - C a ∣ H ^ 3 - minpoly (ZMod 3) β ↔
      Algebra.norm (ZMod 3)
          (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β) =
        H.eval a ^ 3 := by
  rw [dvd_iff_isRoot, cubeLowEnd_isRoot_iff_norm hk hn β htr H a]

/-- **一次因子候选数**：固定 $a\in\mathbb F_3$，迹 $1$ 的合法高次端中
使 $X-a\mid H^3-Q_\beta$ 的 $\beta$ 恰组成块16的迹-范数纤维，
$c=H(a)^3$。 -/
theorem card_linearFactorFiber {n k : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (a : ZMod 3) :
    ((traceOneSet n).filter fun β => X - C a ∣ H ^ 3 - minpoly (ZMod 3) β).card =
      (traceNormFiberSet n 1 (H.eval a ^ 3)
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a)).card := by
  have htrace : traceOneSet n = traceFiberSet n 1 := by
    apply Finset.ext
    intro β
    simp [traceOneSet, traceFiberSet]
  rw [htrace, traceNormFiberSet]
  congr 1
  apply Finset.filter_congr
  intro β hβ
  have hβone : β ∈ traceOneSet n := by rw [htrace]; exact hβ
  have hβtr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 :=
    mem_traceOneSet β |>.mp hβone
  exact cubeLowEnd_X_sub_C_dvd_iff_norm hk hn β hβtr H a

/-- 三个底域一次因子坏集。 -/
def linearBadSet {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (H : (ZMod 3)[X]) (a : ZMod 3) :
    Finset (FiniteField.Extension (ZMod 3) 3 n) :=
  (traceOneSet n).filter fun β => X - C a ∣ H ^ 3 - minpoly (ZMod 3) β

/-- 底域元素的绝对迹为 $n\cdot a$。 -/
lemma trace_algebraMap_self {n : ℕ} [NeZero n] (a : ZMod 3) :
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a) =
      (n : ZMod 3) * a := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hfr : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  rw [Algebra.trace_algebraMap, hfr]
  simp [nsmul_eq_mul]

/-- $3\mid n$ 时底域元素的迹为零。 -/
lemma trace_algebraMap_eq_zero_of_three_dvd {n : ℕ} [NeZero n]
    (h3 : 3 ∣ n) (a : ZMod 3) :
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a) = 0 := by
  have hn0 : (n : ZMod 3) = 0 := by
    rw [show n = 3 * (n / 3) from (Nat.mul_div_cancel' h3).symm, Nat.cast_mul]
    have h3z : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
    rw [h3z, zero_mul]
  rw [trace_algebraMap_self, hn0, zero_mul]

/-- $3\mid n$ 时迹 $1$ 的 $\beta$ 不等于任何底域元素。 -/
theorem ne_algebraMap_of_trace_one {n : ℕ} [NeZero n] (h3 : 3 ∣ n)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1)
    (a : ZMod 3) : β ≠ algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a := by
  intro h
  rw [h, trace_algebraMap_eq_zero_of_three_dvd h3 a] at htr
  exact zero_ne_one htr

/-- $n=3^k$ 时 $3\mid n$。 -/
lemma three_dvd_of_eq_three_pow {n k : ℕ} (hk : 0 < k) (hn : n = 3 ^ k) :
    3 ∣ n := by
  rw [hn]
  refine ⟨3 ^ (k - 1), ?_⟩
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk', pow_succ]
  exact (mul_comm _ _).symm

/-- $H(a)=0$ 时没有任何迹 $1$ 的高次端使 $X-a$ 整除 $P_\beta$：
否则 $N(a-\beta)=0$，推出 $\beta=a$，与 $\operatorname{Tr}\beta=1$ 矛盾。 -/
theorem card_linearBadSet_eq_zero_of_eval_zero {n k : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (a : ZMod 3) (ha : H.eval a = 0) :
    (linearBadSet (n := n) H a).card = 0 := by
  classical
  have h3 := three_dvd_of_eq_three_pow hk hn
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem ?_
  intro β hβ
  have hβone : β ∈ traceOneSet n := (Finset.mem_filter.mp hβ).1
  have hdvd : X - C a ∣ H ^ 3 - minpoly (ZMod 3) β := (Finset.mem_filter.mp hβ).2
  have hβtr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 :=
    mem_traceOneSet β |>.mp hβone
  have hnorm := (cubeLowEnd_X_sub_C_dvd_iff_norm hk hn β hβtr H a).mp hdvd
  rw [ha, zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at hnorm
  have hzero : algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a - β = 0 :=
    Algebra.norm_eq_zero_iff.mp hnorm
  have hβa : β = algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a := by
    rw [sub_eq_zero] at hzero
    exact hzero.symm
  exact ne_algebraMap_of_trace_one h3 β hβtr a hβa

/-- $H(a)\ne0$ 时，一次因子候选数的显式闭式（$n$ 奇）。 -/
theorem card_linearBadSet_closed_of_eval_ne_zero {n k : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (hnpos : 0 < n) (hodd : Odd n)
    (H : (ZMod 3)[X]) (a : ZMod 3) (ha : H.eval a ≠ 0) :
    2 * ((linearBadSet (n := n) H a).card : ℂ) =
      (3 ^ (n - 1) : ℂ) + eta (H.eval a) * ((gaussSum (n := n)) / 3) *
        (psi (1 - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
            (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a)) -
         psi (2 - 2 * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
            (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a))) := by
  classical
  let u := algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) a
  have hc0 := zmod3_eq_zero_one_two (H.eval a)
  have hc : H.eval a = 1 ∨ H.eval a = 2 := by
    rcases hc0 with h | h | h
    · exact absurd h ha
    · exact Or.inl h
    · exact Or.inr h
  have hcube : H.eval a ^ 3 = H.eval a := zmod3_cube_self (H.eval a)
  have hcard := card_linearFactorFiber hk hn H a
  rw [show linearBadSet (n := n) H a =
      (traceOneSet n).filter fun β => X - C a ∣ H ^ 3 - minpoly (ZMod 3) β from rfl,
    hcard]
  have hclosed := card_traceNormFiber_closed hnpos hodd 1 (H.eval a ^ 3)
    (by rw [hcube]; exact hc) u
  have hnotmem : u ∉ traceFiberSet n 1 := by
    intro hu
    have htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) u = 1 := by
      simpa [traceFiberSet] using (Finset.mem_filter.mp hu).2
    rw [trace_algebraMap_eq_zero_of_three_dvd (three_dvd_of_eq_three_pow hk hn) a] at htr
    exact zero_ne_one htr
  rw [if_neg hnotmem] at hclosed
  simp only [sub_zero, mul_one] at hclosed
  simpa [u] using hclosed

/-- 坏集交集的直接描述：$X-a$ 与 $X-b$ 同时整除 $P_\beta$。 -/
theorem mem_linearBadSet_inter {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (H : (ZMod 3)[X]) (a b : ZMod 3)
    (β : FiniteField.Extension (ZMod 3) 3 n) :
    β ∈ linearBadSet (n := n) H a ∩ linearBadSet H b ↔
      β ∈ traceOneSet n ∧
        X - C a ∣ H ^ 3 - minpoly (ZMod 3) β ∧
        X - C b ∣ H ^ 3 - minpoly (ZMod 3) β := by
  simp only [linearBadSet, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨htr, ha⟩, _, hb⟩
    exact ⟨htr, ha, hb⟩
  · rintro ⟨htr, ha, hb⟩
    exact ⟨⟨htr, ha⟩, htr, hb⟩

/-- 三个线性坏集的并集基数的容斥恒等式（复数形式，便于接特征和）。 -/
theorem card_linearBadUnion_inclusionExclusion {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (H : (ZMod 3)[X]) (a b c : ZMod 3) :
    ((linearBadSet (n := n) H a ∪ linearBadSet (n := n) H b ∪
        linearBadSet (n := n) H c).card : ℂ) =
      (linearBadSet (n := n) H a).card + (linearBadSet (n := n) H b).card +
        (linearBadSet (n := n) H c).card -
      ((linearBadSet (n := n) H a ∩ linearBadSet (n := n) H b).card : ℂ) -
      ((linearBadSet (n := n) H a ∩ linearBadSet (n := n) H c).card : ℂ) -
      ((linearBadSet (n := n) H b ∩ linearBadSet (n := n) H c).card : ℂ) +
      ((linearBadSet (n := n) H a ∩ linearBadSet (n := n) H b ∩
        linearBadSet (n := n) H c).card : ℂ) := by
  classical
  let A := linearBadSet (n := n) H a
  let B := linearBadSet (n := n) H b
  let C := linearBadSet (n := n) H c
  have h12 := Finset.card_union_add_card_inter A B
  have h123 := Finset.card_union_add_card_inter (A ∪ B) C
  have h13 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have htrib : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have h12c := congrArg (fun k : ℕ => (k : ℂ)) h12
  have h123c := congrArg (fun k : ℕ => (k : ℂ)) h123
  have h13c := congrArg (fun k : ℕ => (k : ℂ)) h13
  push_cast at h12c h123c h13c
  rw [hdist] at h123c
  rw [htrib] at h13c
  change ((A ∪ B ∪ C).card : ℂ) = _
  simp only [A, B, C]
  linear_combination h123c + h12c - h13c

end FormalDerivativeParity
