import FormalDerivativeRiemann.EulerBridge
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option maxHeartbeats 2000000

/-!
# Euler 桥第二层：有限双计数与 `B_j` 的二阶递推

`EulerBridge` 把 `chi5M` 提升为显式完全乘法函数。本文件完成该桥的**有限**部分：

* `monicFinset n`：首一 `n` 次多项式；`sum_monicFinset_eq_charCoeff5` 表明其上的
  特征和就是 `L_{χ,5}` 的第 `n` 个系数。
* 逐多项式的次数恒等式 `sum_degrees_eq_deg`：
  `Σ_{P^m ∣ f, m≥1} deg P = deg f`，用 `normalizedFactors` 的重数乘次数求和实现，
  不重证唯一分解。
* 逐素幂的纤维重排 `fiber_sum`：`P^m ∣ f` 的 `f` 与 `g = f / P^m` 一一对应，
  不要求 `P ∤ g`。
* **双计数恒等式** `double_counting`：
  `n·A_n = Σ_{j=1}^n B_j·A_{n-j}`，其中
  `B_j = Σ_{d∣j} d·Σ_{deg P = d} χ(P)^{j/d}`。
* **`B` 的递推** `BZ5_recurrence`：`B_1 = 2`、`B_2 = 6`、
  `B_{j+2} = -2B_{j+1} - 5B_j`（`j ≥ 1`）。

这是点计数递推的代数半边；把实际仿射点数接到 `B_j` 的有限域范数分组在
`F5Exact` 中完成。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial UniqueFactorizationMonoid
open scoped BigOperators

/-! ## 整数化的三点特征与首一多项式枚举 -/

/-- 整数化的三点特征：`χ(P) = η(P(0))η(P(1))η(P(2))`。 -/
def chi5Z (P : (ZMod 5)[X]) : ℤ :=
  eta5Z (P.eval 0) * eta5Z (P.eval 1) * eta5Z (P.eval 2)

theorem chi5M_eq_chi5Z (P : (ZMod 5)[X]) : chi5M P = (chi5Z P : ℂ) := by
  rw [chi5M_eq_eval]
  unfold chi5Z
  push_cast
  ring

/-- 首一 `n` 次多项式的有限集。 -/
noncomputable def monicFinset (n : ℕ) : Finset (ZMod 5)[X] :=
  Finset.univ.image (monicOfG n)

theorem mem_monicFinset {n : ℕ} {f : (ZMod 5)[X]} :
    f ∈ monicFinset n ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨a, -, rfl⟩
    exact ⟨monic_monicOfG n a, natDegree_monicOfG n a⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i => f.coeff i, Finset.mem_univ _, ?_⟩
    exact (eq_monicOfG f n hm hd).symm

theorem monic_eq_one_of_natDegree_zero {f : (ZMod 5)[X]} (hm : f.Monic)
    (hd : f.natDegree = 0) : f = 1 := by
  have h := eq_C_of_natDegree_eq_zero hd
  have hc : f.coeff 0 = 1 := by
    have := hm
    rw [Monic, leadingCoeff, hd] at this
    exact this
  rw [h, hc, map_one]

theorem chi5M_one : chi5M (1 : (ZMod 5)[X]) = 1 := by
  rw [chi5M_eq_chi5Z]
  have : chi5Z (1 : (ZMod 5)[X]) = 1 := by
    simp [chi5Z, eta5Z]
  rw [this]
  norm_num

/-- `monicFinset n` 上的特征和就是 `L` 的第 `n` 个系数。 -/
theorem sum_monicFinset_eq_charCoeff5 (n : ℕ) :
    (∑ f ∈ monicFinset n, chi5M f) = charCoeff5 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : monicFinset 0 = {1} := by
      ext f
      rw [mem_monicFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hd⟩
        exact monic_eq_one_of_natDegree_zero hm hd
      · rintro rfl
        exact ⟨monic_one, natDegree_one⟩
    rw [h0, Finset.sum_singleton, chi5M_one, charCoeff5_zero]
  · rw [charCoeff5, if_neg (by omega : n ≠ 0), monicFinset,
      Finset.sum_image (fun a _ b _ h => monicOfG_injective n h)]

/-! ## 首一不可约多项式集合 -/

/-- `d` 次首一不可约多项式。 -/
noncomputable def irrMonicFinset (d : ℕ) : Finset (ZMod 5)[X] := by
  classical
  exact (monicFinset d).filter Irreducible

theorem mem_irrMonicFinset {d : ℕ} {P : (ZMod 5)[X]} :
    P ∈ irrMonicFinset d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  classical
  rw [irrMonicFinset, Finset.mem_filter, mem_monicFinset]
  tauto

/-- 次数不超过 `n` 的首一不可约多项式。 -/
noncomputable def irrMonicFinsetLE (n : ℕ) : Finset (ZMod 5)[X] :=
  (Finset.range (n + 1)).biUnion fun d => irrMonicFinset d

theorem mem_irrMonicFinsetLE {n : ℕ} {P : (ZMod 5)[X]} :
    P ∈ irrMonicFinsetLE n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n := by
  rw [irrMonicFinsetLE, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hPd⟩
    rw [mem_irrMonicFinset] at hPd
    rw [Finset.mem_range] at hd
    exact ⟨hPd.1, hPd.2.1, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨P.natDegree, by rw [Finset.mem_range]; omega,
      by rw [mem_irrMonicFinset]; exact ⟨hm, hi, rfl⟩⟩

/-! ## 素幂对 -/

/-- 次数不超过 `n` 的首一不可约 `P` 与满足 `m·deg P ≤ n` 的 `m ≥ 1` 配对。 -/
noncomputable def allPairs (n : ℕ) : Finset ((ZMod 5)[X] × ℕ) :=
  ((irrMonicFinsetLE n) ×ˢ Finset.Icc 1 n).filter (fun p => p.2 * p.1.natDegree ≤ n)

theorem mem_allPairs {n : ℕ} {p : (ZMod 5)[X] × ℕ} :
    p ∈ allPairs n ↔ p.1.Monic ∧ Irreducible p.1 ∧ p.1.natDegree ≤ n ∧
      1 ≤ p.2 ∧ p.2 ≤ n ∧ p.2 * p.1.natDegree ≤ n := by
  rw [allPairs, Finset.mem_filter, Finset.mem_product, mem_irrMonicFinsetLE,
    Finset.mem_Icc]
  tauto

/-! ## 重数与次数 -/

/-- 素幂层的次数权重。 -/
noncomputable def ppWeight (f P : (ZMod 5)[X]) (m : ℕ) : ℂ := by
  classical
  exact if P ^ m ∣ f then (P.natDegree : ℂ) else 0

theorem pow_dvd_iff_le_count {P f : (ZMod 5)[X]} (hP : P.Monic) (hi : Irreducible P)
    (hf : f ≠ 0) (m : ℕ) :
    P ^ m ∣ f ↔ m ≤ (normalizedFactors f).count P := by
  rw [pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hi hf,
    Monic.normalize_eq_self hP]
  exact ENat.coe_le_coe

theorem count_mul_natDegree_le {P f : (ZMod 5)[X]} (hP : P.Monic) (hi : Irreducible P)
    (hf : f ≠ 0) :
    (normalizedFactors f).count P * P.natDegree ≤ f.natDegree := by
  have hdvd : P ^ ((normalizedFactors f).count P) ∣ f :=
    (pow_dvd_iff_le_count hP hi hf (P := P) (m := (normalizedFactors f).count P)).mpr le_rfl
  have hle := natDegree_le_of_dvd hdvd hf
  rwa [natDegree_pow] at hle

/-- 固定 `P` 时素幂层的次数和等于重数乘次数。 -/
theorem inner_sum_eq_count (n : ℕ) {f P : (ZMod 5)[X]} (hfm : f.Monic)
    (hfn : f.natDegree = n) (hP : P.Monic) (hi : Irreducible P) :
    (∑ m ∈ Finset.Icc 1 n,
        (if m * P.natDegree ≤ n then ppWeight f P m else 0))
      = ((normalizedFactors f).count P : ℂ) * P.natDegree := by
  classical
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hd : 0 < P.natDegree := hi.natDegree_pos
  have hc_le : (normalizedFactors f).count P * P.natDegree ≤ n := by
    rw [← hfn]
    exact count_mul_natDegree_le hP hi hf0
  have hstep : ∀ m ∈ Finset.Icc 1 n,
      (if m * P.natDegree ≤ n then ppWeight f P m else 0)
        = (if m ≤ (normalizedFactors f).count P then (P.natDegree : ℂ) else 0) := by
    intro m _
    by_cases hmc : m ≤ (normalizedFactors f).count P
    · have hmd : m * P.natDegree ≤ n :=
        (Nat.mul_le_mul_right _ hmc).trans hc_le
      have hdvd : P ^ m ∣ f := (pow_dvd_iff_le_count hP hi hf0 m).mpr hmc
      rw [if_pos hmd, if_pos hmc]
      exact if_pos hdvd
    · have hndvd : ¬ (P ^ m ∣ f) := by
        rw [pow_dvd_iff_le_count hP hi hf0 m]
        omega
      by_cases hmd : m * P.natDegree ≤ n
      · rw [if_pos hmd, if_neg hmc]
        exact if_neg hndvd
      · rw [if_neg hmd, if_neg hmc]
  rw [Finset.sum_congr rfl hstep]
  have hset : (Finset.Icc 1 n).filter (fun m => m ≤ (normalizedFactors f).count P)
      = Finset.Icc 1 ((normalizedFactors f).count P) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hcn : (normalizedFactors f).count P ≤ n :=
        (Nat.le_mul_of_pos_right _ hd).trans hc_le
      exact ⟨⟨h1, by omega⟩, h2⟩
  rw [← Finset.sum_filter, hset, Finset.sum_const, Nat.card_Icc]
  have hcc : ((normalizedFactors f).count P + 1 - 1) = (normalizedFactors f).count P := by omega
  rw [hcc, nsmul_eq_mul]

/-! ## 逐多项式的次数恒等式 -/

theorem sum_count_natDegree (s : Multiset (ZMod 5)[X]) :
    (∑ P ∈ s.toFinset, (Multiset.count P s : ℂ) * (P.natDegree : ℂ))
      = (((s.map Polynomial.natDegree).sum : ℕ) : ℂ) := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    by_cases ha : a ∈ s
    · have hts : (a ::ₘ s).toFinset = s.toFinset := by
        rw [Multiset.toFinset_cons, Finset.insert_eq_self, Multiset.mem_toFinset]
        exact ha
      have hcount : ∀ P ∈ s.toFinset,
          (Multiset.count P (a ::ₘ s) : ℂ) * (P.natDegree : ℂ)
            = (Multiset.count P s : ℂ) * (P.natDegree : ℂ)
              + (if P = a then (a.natDegree : ℂ) else 0) := by
        intro P _
        rw [Multiset.count_cons]
        split_ifs with h
        · subst h
          push_cast
          ring
        · push_cast
          ring
      rw [hts, Finset.sum_congr rfl hcount, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Multiset.mem_toFinset.mpr ha), ih]
      rw [Multiset.map_cons, Multiset.sum_cons]
      push_cast
      ring
    · have hts : (a ::ₘ s).toFinset = insert a s.toFinset := Multiset.toFinset_cons _ _
      have hne : ∀ P ∈ s.toFinset, P ≠ a := by
        intro P hP h
        subst h
        exact ha (Multiset.mem_toFinset.mp hP)
      have hcount : ∀ P ∈ s.toFinset,
          (Multiset.count P (a ::ₘ s) : ℂ) * (P.natDegree : ℂ)
            = (Multiset.count P s : ℂ) * (P.natDegree : ℂ) := by
        intro P hP
        rw [Multiset.count_cons]
        simp [hne P hP]
      rw [hts, Finset.sum_insert (by simpa [Multiset.mem_toFinset] using ha),
        Finset.sum_congr rfl hcount, ih, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha]
      rw [Multiset.map_cons, Multiset.sum_cons]
      push_cast
      ring

theorem sum_degrees_eq_deg (n : ℕ) {f : (ZMod 5)[X]} (hf : f ∈ monicFinset n) :
    (∑ p ∈ allPairs n, ppWeight f p.1 p.2) = n := by
  classical
  obtain ⟨hfm, hfn⟩ := mem_monicFinset.mp hf
  have hf0 : f ≠ 0 := hfm.ne_zero
  rw [allPairs, Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ P ∈ irrMonicFinsetLE n,
      (∑ m ∈ Finset.Icc 1 n, (if m * P.natDegree ≤ n then ppWeight f P m else 0))
        = ((normalizedFactors f).count P : ℂ) * P.natDegree := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLE.mp hP
    exact inner_sum_eq_count n hfm hfn hPm hPi
  rw [Finset.sum_congr rfl hinner]
  have hsub : (normalizedFactors f).toFinset ⊆ irrMonicFinsetLE n := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have h := (Polynomial.mem_normalizedFactors_iff hf0).mp hP
    rw [mem_irrMonicFinsetLE]
    exact ⟨h.2.1, h.1, by rw [← hfn]; exact natDegree_le_of_dvd h.2.2 hf0⟩
  have hzero : ∀ P ∈ irrMonicFinsetLE n, P ∉ (normalizedFactors f).toFinset →
      ((normalizedFactors f).count P : ℂ) * P.natDegree = 0 := by
    intro P _ hP
    have hz : Multiset.count P (normalizedFactors f) = 0 :=
      Multiset.count_eq_zero.mpr (fun hmem => hP (Multiset.mem_toFinset.mpr hmem))
    rw [hz]
    simp
  rw [← Finset.sum_subset hsub hzero, sum_count_natDegree, sum_natDegree_normalizedFactors,
    hfn]

/-! ## 单个素幂的纤维重排 -/

/-- 被 `P ^ m` 整除的首一 `n` 次多项式。 -/
noncomputable def monicFinsetDiv (n : ℕ) (P : (ZMod 5)[X]) (m : ℕ) : Finset (ZMod 5)[X] := by
  classical
  exact (monicFinset n).filter (fun f => P ^ m ∣ f)

theorem chi5M_pow (P : (ZMod 5)[X]) (m : ℕ) : chi5M (P ^ m) = chi5M P ^ m := by
  induction m with
  | zero => simp [chi5M_one]
  | succ k ih => rw [pow_succ, chi5M_mul, ih, pow_succ]

theorem mem_monicFinsetDiv {n : ℕ} {P f : (ZMod 5)[X]} {m : ℕ} :
    f ∈ monicFinsetDiv n P m ↔ f.Monic ∧ f.natDegree = n ∧ P ^ m ∣ f := by
  classical
  rw [monicFinsetDiv, Finset.mem_filter, mem_monicFinset]
  tauto

theorem fiber_sum (n : ℕ) {P : (ZMod 5)[X]} (hP : P.Monic) (hi : Irreducible P) {m : ℕ}
    (hm : 1 ≤ m) (hmd : m * P.natDegree ≤ n) :
    (∑ f ∈ monicFinsetDiv n P m, chi5M f)
      = chi5M P ^ m * charCoeff5 (n - m * P.natDegree) := by
  classical
  have hQ : P ^ m ≠ 0 := (hP.pow m).ne_zero
  have hset : monicFinsetDiv n P m =
      (monicFinset (n - m * P.natDegree)).image (fun g => P ^ m * g) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfm, hfn, hdvd⟩ := mem_monicFinsetDiv.mp hf
      obtain ⟨g, hg⟩ := hdvd
      have hgm : g.Monic := Monic.of_mul_monic_left (hP.pow m) (hg ▸ hfm)
      have hgk : g.natDegree = n - m * P.natDegree := by
        have hmul := (hP.pow m).natDegree_mul hgm
        rw [← hg, hfn, natDegree_pow] at hmul
        omega
      exact Finset.mem_image.mpr ⟨g, mem_monicFinset.mpr ⟨hgm, hgk⟩, hg.symm⟩
    · intro hf
      obtain ⟨g, hg, hfg⟩ := Finset.mem_image.mp hf
      obtain ⟨hgm, hgk⟩ := mem_monicFinset.mp hg
      rw [← hfg]
      refine mem_monicFinsetDiv.mpr ⟨(hP.pow m).mul hgm, ?_, dvd_mul_right _ _⟩
      rw [Monic.natDegree_mul (hP.pow m) hgm, natDegree_pow, hgk]
      omega
  rw [hset, Finset.sum_image]
  · rw [Finset.sum_congr rfl (fun g _ => by rw [chi5M_mul, chi5M_pow]),
      ← Finset.mul_sum, sum_monicFinset_eq_charCoeff5]
  · intro g _ g' _ h
    exact mul_left_cancel₀ hQ h

/-! ## 双计数恒等式 -/

/-- Euler 桥的右端：`B_j = Σ_{d|j} d · Σ_{deg P = d} χ(P)^{j/d}`。 -/
noncomputable def B5 (j : ℕ) : ℂ :=
  ∑ d ∈ j.divisors, (d : ℂ) * ∑ P ∈ irrMonicFinset d, chi5M P ^ (j / d)

/-- **有限双计数**：`n·A_n = Σ_{j=1}^n B_j·A_{n-j}`。 -/
theorem double_counting (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) * charCoeff5 n = ∑ j ∈ Finset.Icc 1 n, B5 j * charCoeff5 (n - j) := by
  classical
  have hstep1 : (n : ℂ) * charCoeff5 n
      = ∑ f ∈ monicFinset n, ∑ p ∈ allPairs n, ppWeight f p.1 p.2 * chi5M f := by
    rw [← sum_monicFinset_eq_charCoeff5 n, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro f hf
    rw [← sum_degrees_eq_deg n hf, Finset.sum_mul]
  have hstep2 : (∑ f ∈ monicFinset n, ∑ p ∈ allPairs n, ppWeight f p.1 p.2 * chi5M f)
      = ∑ p ∈ allPairs n, ∑ f ∈ monicFinset n, ppWeight f p.1 p.2 * chi5M f :=
    Finset.sum_comm
  have hstep3 : ∀ p ∈ allPairs n,
      (∑ f ∈ monicFinset n, ppWeight f p.1 p.2 * chi5M f)
        = (p.1.natDegree : ℂ) * chi5M p.1 ^ p.2 *
            charCoeff5 (n - p.2 * p.1.natDegree) := by
    intro p hp
    obtain ⟨hPm, hPi, hPd, hm1, hmn, hmd⟩ := mem_allPairs.mp hp
    have hpp : ∀ f, ppWeight f p.1 p.2 * chi5M f
        = (if p.1 ^ p.2 ∣ f then (p.1.natDegree : ℂ) * chi5M f else 0) := by
      intro f
      unfold ppWeight
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun f _ => hpp f), ← Finset.sum_filter, ← monicFinsetDiv,
      ← Finset.mul_sum, fiber_sum n hPm hPi hm1 hmd]
    ring
  have hgroup : (∑ p ∈ allPairs n,
        (p.1.natDegree : ℂ) * chi5M p.1 ^ p.2 *
          charCoeff5 (n - p.2 * p.1.natDegree))
      = ∑ j ∈ Finset.Icc 1 n, ∑ p ∈ allPairs n,
          (if p.2 * p.1.natDegree = j then
            (p.1.natDegree : ℂ) * chi5M p.1 ^ p.2 * charCoeff5 (n - j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨-, hPi, hPd, hm1, hmn, hmd⟩ := mem_allPairs.mp hp
    have hdpos : 0 < p.1.natDegree := hPi.natDegree_pos
    have hpos : 0 < p.2 * p.1.natDegree := Nat.mul_pos (by omega) hdpos
    have hmem : p.2 * p.1.natDegree ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨hpos, hmd⟩
    rw [Finset.sum_ite_eq, if_pos hmem]
  have hfiber : ∀ j ∈ Finset.Icc 1 n,
      (∑ p ∈ allPairs n, (if p.2 * p.1.natDegree = j then
        (p.1.natDegree : ℂ) * chi5M p.1 ^ p.2 else 0)) = B5 j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hjn⟩ := hj
    have hsimp : ∀ (P : (ZMod 5)[X]) (m : ℕ),
        (if m * P.natDegree ≤ n then
          (if m * P.natDegree = j then (P.natDegree : ℂ) * chi5M P ^ m else 0) else 0)
          = (if m * P.natDegree = j then (P.natDegree : ℂ) * chi5M P ^ m else 0) := by
      intro P m
      by_cases h : m * P.natDegree = j
      · have hle : m * P.natDegree ≤ n := by omega
        rw [if_pos hle, if_pos h]
      · by_cases h2 : m * P.natDegree ≤ n <;> simp [h, h2]
    rw [allPairs, Finset.sum_filter, Finset.sum_product,
      Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun m _ => hsimp P m))]
    have hm_sum : ∀ P : (ZMod 5)[X], P.Monic → Irreducible P →
        (∑ m ∈ Finset.Icc 1 n,
            (if m * P.natDegree = j then (P.natDegree : ℂ) * chi5M P ^ m else 0))
          = (if P.natDegree ∣ j then (P.natDegree : ℂ) * chi5M P ^ (j / P.natDegree) else 0) := by
      intro P hPm hPi
      have hdpos : 0 < P.natDegree := hPi.natDegree_pos
      by_cases hdj : P.natDegree ∣ j
      · have hm0 : j / P.natDegree * P.natDegree = j := Nat.div_mul_cancel hdj
        rw [if_pos hdj, Finset.sum_eq_single (j / P.natDegree)]
        · rw [if_pos hm0]
        · intro m hm hmne
          rw [if_neg]
          intro h
          exact hmne (Nat.eq_of_mul_eq_mul_right hdpos (by rw [h, hm0]))
        · intro hnot
          exfalso
          apply hnot
          have hle : P.natDegree ≤ j := Nat.le_of_dvd hj1 hdj
          rw [Finset.mem_Icc]
          constructor
          · exact Nat.div_pos hle hdpos
          · exact (Nat.div_le_self j _).trans hjn
      · rw [if_neg hdj]
        refine Finset.sum_eq_zero ?_
        intro m _
        rw [if_neg]
        intro h
        exact hdj ⟨m, by rw [mul_comm, ← h]⟩
    rw [Finset.sum_congr rfl (fun P hP => by
      obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLE.mp hP
      exact hm_sum P hPm hPi)]
    have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun d => irrMonicFinset d) := by
      intro a _ b _ hab
      exact Finset.disjoint_left.mpr (fun P hPa hPb => by
        rw [mem_irrMonicFinset] at hPa hPb
        exact hab (hPa.2.2.symm.trans hPb.2.2))
    rw [irrMonicFinsetLE, Finset.sum_biUnion hdisj, B5]
    have hinner : ∀ d ∈ Finset.range (n + 1),
        (∑ P ∈ irrMonicFinset d,
            (if P.natDegree ∣ j then (P.natDegree : ℂ) * chi5M P ^ (j / P.natDegree) else 0))
          = (if d ∣ j then (d : ℂ) * ∑ P ∈ irrMonicFinset d, chi5M P ^ (j / d) else 0) := by
      intro d _
      by_cases hdj : d ∣ j
      · rw [if_pos hdj, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro P hP
        rw [mem_irrMonicFinset] at hP
        rw [hP.2.2, if_pos hdj]
      · rw [if_neg hdj]
        refine Finset.sum_eq_zero ?_
        intro P hP
        rw [mem_irrMonicFinset] at hP
        rw [hP.2.2, if_neg hdj]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilter : (Finset.range (n + 1)).filter (fun d => d ∣ j) = j.divisors := by
      ext d
      rw [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨hdn, hdj⟩
        exact ⟨hdj, by omega⟩
      · rintro ⟨hdj, -⟩
        have hle : d ≤ j := Nat.le_of_dvd hj1 hdj
        exact ⟨by omega, hdj⟩
    rw [hfilter]
  rw [hstep1, hstep2, Finset.sum_congr rfl hstep3, hgroup]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [← hfiber j hj, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  by_cases h : p.2 * p.1.natDegree = j <;> simp [h]

/-! ## 整数化与递推 -/

/-- 整数化的 `B_j`。 -/
noncomputable def BZ5 (j : ℕ) : ℤ :=
  ∑ d ∈ j.divisors, (d : ℤ) * ∑ P ∈ irrMonicFinset d, chi5Z P ^ (j / d)

theorem B5_eq_BZ5 (j : ℕ) : B5 j = (BZ5 j : ℂ) := by
  rw [B5, BZ5]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro d _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro P _
  rw [chi5M_eq_chi5Z]

/-- `B_1 = 2`。 -/
theorem B5_one : B5 1 = 2 := by
  have h := double_counting 1 le_rfl
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self] at h
  simp only [charCoeff5_zero, charCoeff5_one, mul_one, one_mul] at h
  norm_num at h
  exact h.symm

/-- `B_2 = 6`。 -/
theorem B5_two : B5 2 = 6 := by
  have h := double_counting 2 (by norm_num)
  have h2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [h2, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at h
  norm_num [charCoeff5_zero, charCoeff5_one, charCoeff5_two] at h
  rw [show B5 1 * 2 = 4 from by rw [B5_one]; norm_num] at h
  linear_combination -h

/-- 双计数右端的展开：`n ≥ 3` 时只剩三项。 -/
theorem sum_expand (n : ℕ) (hn : 3 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, B5 j * charCoeff5 (n - j))
      = B5 n + 2 * B5 (n - 1) + 5 * B5 (n - 2) := by
  have hsub : ({n - 2, n - 1, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    omega
  have hzero : ∀ j ∈ Finset.Icc 1 n, j ∉ ({n - 2, n - 1, n} : Finset ℕ) →
      B5 j * charCoeff5 (n - j) = 0 := by
    intro j hj hnot
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [charCoeff5_ge_three (n - j) (by omega), mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  have h1 : n - 2 ∉ ({n - 1, n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have h2 : n - 1 ∉ ({n} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [show ({n - 2, n - 1, n} : Finset ℕ) = insert (n - 2) (insert (n - 1) {n}) from rfl,
    Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  rw [show n - (n - 2) = 2 from by omega, show n - (n - 1) = 1 from by omega,
    show n - n = 0 from by omega, charCoeff5_zero, charCoeff5_one, charCoeff5_two]
  ring

/-- `B` 的二阶递推。 -/
theorem B5_recurrence (n : ℕ) (hn : 3 ≤ n) :
    B5 n = -2 * B5 (n - 1) - 5 * B5 (n - 2) := by
  have h := double_counting n (by omega)
  rw [charCoeff5_ge_three n hn, mul_zero, sum_expand n hn] at h
  have h' : B5 n + 2 * B5 (n - 1) + 5 * B5 (n - 2) = 0 := h.symm
  rw [show B5 n = B5 n + 2 * B5 (n - 1) + 5 * B5 (n - 2) -
      (2 * B5 (n - 1) + 5 * B5 (n - 2)) from by ring, h']
  ring

/-- 整数化后的初值。 -/
theorem BZ5_one : BZ5 1 = 2 := by
  have h : (BZ5 1 : ℂ) = 2 := by rw [← B5_eq_BZ5, B5_one]
  exact_mod_cast h

theorem BZ5_two : BZ5 2 = 6 := by
  have h : (BZ5 2 : ℂ) = 6 := by rw [← B5_eq_BZ5, B5_two]
  exact_mod_cast h

/-- 整数化后的二阶递推。 -/
theorem BZ5_recurrence (n : ℕ) (hn : 3 ≤ n) :
    BZ5 n = -2 * BZ5 (n - 1) - 5 * BZ5 (n - 2) := by
  have h : (BZ5 n : ℂ) = ((-2 * BZ5 (n - 1) - 5 * BZ5 (n - 2) : ℤ) : ℂ) := by
    push_cast
    rw [← B5_eq_BZ5, ← B5_eq_BZ5, ← B5_eq_BZ5, B5_recurrence n hn]
  exact_mod_cast h

end FormalDerivativeRiemann
