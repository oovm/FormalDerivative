import FormalDerivativeParity.Problems.F3HitSieve
import FormalDerivativeParity.Problems.F3TraceNormCount
import Mathlib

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

end FormalDerivativeParity
