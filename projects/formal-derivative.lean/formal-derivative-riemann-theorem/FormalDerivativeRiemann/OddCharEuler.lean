import FormalDerivativeRiemann.OddCharNormReading
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.GaloisField

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般基域上的 Euler 双计数与导数识别

本文件把 `EulerCounting`（绑定 `𝔽₅`）与 `F5Exact` 的识别段推广到任意有限域 `k`：

* `splits_X_pow_card_sub_X_map`、`card_minpoly_fiber_gen`：纤维计数一般版；
* `monicFinsetQ` … `double_countingQ`：对任意完全乘法 `χ : k[X] → ℂ` 的有限双计数
  `n·A_n = Σ_{j=1}^n B_j·A_{n-j}`；
* `sum_quadraticChar_M_eq_BQ`、`Sq_eq_BQ`：**导数识别**
  `S_q(K) = Σ_x η_K(M(x)) = B_j`，其中 `χ` 取三点特征 `chiQ k`。

于是 `B_j` 既是 `uL'/L` 的系数，又是实际素幂点数偏差。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial UniqueFactorizationMonoid
open scoped BigOperators

/-! ## 纤维计数一般版 -/

section Fiber

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [Algebra k K]

/-- `X ^ #K - X` 在 `K` 上分裂（借素域的分裂性）。 -/
theorem splits_X_pow_card_sub_X_map :
    Splits (map (algebraMap k K) ((X : k[X]) ^ Fintype.card K - X)) := by
  haveI hchar : CharP K (ringChar K) := ringChar.charP K
  obtain ⟨n, hp, -⟩ := FiniteField.card K (ringChar K)
  haveI hfact : Fact (Nat.Prime (ringChar K)) := ⟨hp⟩
  haveI halg : Algebra (ZMod (ringChar K)) K :=
    ZMod.algebra' (R := K) (m := ringChar K) (n := ringChar K) dvd_rfl
  have h := FiniteField.splits_X_pow_card_sub_X (p := ringChar K) (K := K)
  have e1 : map (algebraMap k K) ((X : k[X]) ^ Fintype.card K - X)
      = (X : K[X]) ^ Fintype.card K - X := by simp
  have e2 : map (algebraMap (ZMod (ringChar K)) K)
      ((X : (ZMod (ringChar K))[X]) ^ Fintype.card K - X)
      = (X : K[X]) ^ Fintype.card K - X := by simp
  rw [e1, ← e2]
  exact h

/-- 每个 `d` 次首一不可约 `P`（`d ∣ n`）在 `K` 中恰有 `d` 个根。 -/
theorem card_minpoly_fiber_gen (n : ℕ) (hcard : Fintype.card K = Fintype.card k ^ n)
    {P : k[X]} (hP : P.Monic) (hPi : Irreducible P) :
    (univ.filter (fun x : K => minpoly k x = P)).card
      = if P.natDegree ∣ n then P.natDegree else 0 := by
  classical
  by_cases hdj : P.natDegree ∣ n
  · rw [if_pos hdj]
    have hsep : P.Separable := PerfectField.separable_of_irreducible hPi
    have hdvd : P ∣ (X : k[X]) ^ Fintype.card K - X := by
      have h1 : Nat.card k ^ n = Fintype.card K := by rw [Nat.card_eq_fintype_card, hcard]
      have h2 : P ∣ (X : k[X]) ^ (Nat.card k ^ n) - X :=
        hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdj
      rwa [h1] at h2
    have hnd : ((X : K[X]) ^ Fintype.card K - X) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero (R := K) Fintype.one_lt_card
    have hsplit : (P.map (algebraMap k K)).Splits := by
      refine (splits_X_pow_card_sub_X_map (k := k) (K := K)).of_dvd ?_ ?_
      · have e : map (algebraMap k K) ((X : k[X]) ^ Fintype.card K - X)
            = (X : K[X]) ^ Fintype.card K - X := by simp
        rw [e]; exact hnd
      · have h := map_dvd (algebraMap k K) hdvd
        simpa [map_sub, map_pow] using h
    have hset : (univ.filter (fun x : K => minpoly k x = P)) = (P.rootSet K).toFinset := by
      ext x
      rw [Finset.mem_filter, Set.mem_toFinset, Polynomial.mem_rootSet]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨hP.ne_zero, by
          rw [← minpoly.eq_iff_aeval_eq_zero hPi hP]
          exact h.symm⟩
      · rintro ⟨-, haeval⟩
        exact ((minpoly.eq_iff_aeval_eq_zero hPi hP).mpr haeval).symm
    rw [hset, Set.toFinset_card]
    exact card_rootSet_eq_natDegree hsep hsplit
  · rw [if_neg hdj]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)
    intro x hx
    rw [Finset.mem_filter] at hx
    have h := minpoly_natDegree_dvd_gen n hcard x
    rw [hx.2] at h
    exact hdj h

end Fiber

/-! ## 任意完全乘法特征的双计数 -/

section Euler

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 首一 `n` 次多项式。 -/
noncomputable def monicFinsetQ (n : ℕ) : Finset k[X] :=
  Finset.univ.image (monicOfG n)

theorem mem_monicFinsetQ {n : ℕ} {f : k[X]} :
    f ∈ monicFinsetQ (k := k) n ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨a, -, rfl⟩
    exact ⟨monic_monicOfG n a, natDegree_monicOfG n a⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i => f.coeff i, Finset.mem_univ _, ?_⟩
    exact (eq_monicOfG f n hm hd).symm

/-- `A_n = Σ_{deg f = n, f 首一} χ(f)`。 -/
noncomputable def AQ (χ : k[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ monicFinsetQ (k := k) n, χ f

/-- `d` 次首一不可约多项式。 -/
noncomputable def irrMonicFinsetQ (d : ℕ) : Finset k[X] := by
  classical
  exact (monicFinsetQ (k := k) d).filter Irreducible

theorem mem_irrMonicFinsetQ {d : ℕ} {P : k[X]} :
    P ∈ irrMonicFinsetQ (k := k) d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  classical
  rw [irrMonicFinsetQ, Finset.mem_filter, mem_monicFinsetQ]
  tauto

/-- 次数不超过 `n` 的首一不可约多项式。 -/
noncomputable def irrMonicFinsetLEQ (n : ℕ) : Finset k[X] :=
  (Finset.range (n + 1)).biUnion fun d => irrMonicFinsetQ (k := k) d

theorem mem_irrMonicFinsetLEQ {n : ℕ} {P : k[X]} :
    P ∈ irrMonicFinsetLEQ (k := k) n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n := by
  rw [irrMonicFinsetLEQ, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hPd⟩
    rw [mem_irrMonicFinsetQ] at hPd
    rw [Finset.mem_range] at hd
    exact ⟨hPd.1, hPd.2.1, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨P.natDegree, by rw [Finset.mem_range]; omega,
      by rw [mem_irrMonicFinsetQ]; exact ⟨hm, hi, rfl⟩⟩

/-- 次数不超过 `n` 的首一不可约 `P` 与满足 `m·deg P ≤ n` 的 `m ≥ 1` 配对。 -/
noncomputable def allPairsQ (n : ℕ) : Finset (k[X] × ℕ) :=
  ((irrMonicFinsetLEQ (k := k) n) ×ˢ Finset.Icc 1 n).filter
    (fun p => p.2 * p.1.natDegree ≤ n)

theorem mem_allPairsQ {n : ℕ} {p : k[X] × ℕ} :
    p ∈ allPairsQ (k := k) n ↔ p.1.Monic ∧ Irreducible p.1 ∧ p.1.natDegree ≤ n ∧
      1 ≤ p.2 ∧ p.2 ≤ n ∧ p.2 * p.1.natDegree ≤ n := by
  rw [allPairsQ, Finset.mem_filter, Finset.mem_product, mem_irrMonicFinsetLEQ,
    Finset.mem_Icc]
  tauto

/-- 素幂层的次数权重。 -/
noncomputable def ppWeightQ (f P : k[X]) (m : ℕ) : ℂ := by
  classical
  exact if P ^ m ∣ f then (P.natDegree : ℂ) else 0

theorem pow_dvd_iff_le_countQ {P f : k[X]} (hP : P.Monic)
    (hi : Irreducible P) (hf : f ≠ 0) (m : ℕ) :
    P ^ m ∣ f ↔ m ≤ (normalizedFactors f).count P := by
  rw [pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hi hf,
    Monic.normalize_eq_self hP]
  exact ENat.coe_le_coe

theorem count_mul_natDegree_leQ {P f : k[X]} (hP : P.Monic)
    (hi : Irreducible P) (hf : f ≠ 0) :
    (normalizedFactors f).count P * P.natDegree ≤ f.natDegree := by
  have hdvd : P ^ ((normalizedFactors f).count P) ∣ f :=
    (pow_dvd_iff_le_countQ hP hi hf (m := (normalizedFactors f).count P)).mpr le_rfl
  have hle := natDegree_le_of_dvd hdvd hf
  rwa [natDegree_pow] at hle

/-- 固定 `P` 时素幂层的次数和等于重数乘次数。 -/
theorem inner_sum_eq_countQ (n : ℕ) {f P : k[X]} (hfm : f.Monic)
    (hfn : f.natDegree = n) (hP : P.Monic) (hi : Irreducible P) :
    (∑ m ∈ Finset.Icc 1 n,
        (if m * P.natDegree ≤ n then ppWeightQ f P m else 0))
      = ((normalizedFactors f).count P : ℂ) * P.natDegree := by
  classical
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hd : 0 < P.natDegree := hi.natDegree_pos
  have hc_le : (normalizedFactors f).count P * P.natDegree ≤ n := by
    rw [← hfn]
    exact count_mul_natDegree_leQ hP hi hf0
  have hstep : ∀ m ∈ Finset.Icc 1 n,
      (if m * P.natDegree ≤ n then ppWeightQ f P m else 0)
        = (if m ≤ (normalizedFactors f).count P then (P.natDegree : ℂ) else 0) := by
    intro m _
    by_cases hmc : m ≤ (normalizedFactors f).count P
    · have hmd : m * P.natDegree ≤ n :=
        (Nat.mul_le_mul_right _ hmc).trans hc_le
      have hdvd : P ^ m ∣ f := (pow_dvd_iff_le_countQ hP hi hf0 m).mpr hmc
      rw [if_pos hmd, if_pos hmc]
      exact if_pos hdvd
    · have hndvd : ¬ (P ^ m ∣ f) := by
        rw [pow_dvd_iff_le_countQ hP hi hf0 m]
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

theorem sum_count_natDegreeQ (s : Multiset k[X]) :
    (∑ P ∈ s.toFinset, (Multiset.count P s : ℂ) * (P.natDegree : ℂ))
      = (((s.map Polynomial.natDegree).sum : ℕ) : ℂ) := by
  classical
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

theorem sum_degrees_eq_degQ (n : ℕ) {f : k[X]} (hf : f ∈ monicFinsetQ (k := k) n) :
    (∑ p ∈ allPairsQ (k := k) n, ppWeightQ f p.1 p.2) = n := by
  classical
  obtain ⟨hfm, hfn⟩ := mem_monicFinsetQ.mp hf
  have hf0 : f ≠ 0 := hfm.ne_zero
  rw [allPairsQ, Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ P ∈ irrMonicFinsetLEQ (k := k) n,
      (∑ m ∈ Finset.Icc 1 n, (if m * P.natDegree ≤ n then ppWeightQ f P m else 0))
        = ((normalizedFactors f).count P : ℂ) * P.natDegree := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLEQ.mp hP
    exact inner_sum_eq_countQ n hfm hfn hPm hPi
  rw [Finset.sum_congr rfl hinner]
  have hsub : (normalizedFactors f).toFinset ⊆ irrMonicFinsetLEQ (k := k) n := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have h := (Polynomial.mem_normalizedFactors_iff hf0).mp hP
    rw [mem_irrMonicFinsetLEQ]
    exact ⟨h.2.1, h.1, by rw [← hfn]; exact natDegree_le_of_dvd h.2.2 hf0⟩
  have hzero : ∀ P ∈ irrMonicFinsetLEQ (k := k) n, P ∉ (normalizedFactors f).toFinset →
      ((normalizedFactors f).count P : ℂ) * P.natDegree = 0 := by
    intro P _ hP
    have hz : Multiset.count P (normalizedFactors f) = 0 :=
      Multiset.count_eq_zero.mpr (fun hmem => hP (Multiset.mem_toFinset.mpr hmem))
    rw [hz]
    simp
  rw [← Finset.sum_subset hsub hzero, sum_count_natDegreeQ, sum_natDegree_normalizedFactors,
    hfn]

/-- 被 `P ^ m` 整除的首一 `n` 次多项式。 -/
noncomputable def monicFinsetDivQ (n : ℕ) (P : k[X]) (m : ℕ) : Finset k[X] := by
  classical
  exact (monicFinsetQ (k := k) n).filter (fun f => P ^ m ∣ f)

theorem chi_pow {χ : k[X] → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) (P : k[X]) (m : ℕ) :
    χ (P ^ m) = χ P ^ m := by
  induction m with
  | zero => simpa using hχ1
  | succ j ih => rw [pow_succ, hχmul, ih, pow_succ]

theorem mem_monicFinsetDivQ {n : ℕ} {P f : k[X]} {m : ℕ} :
    f ∈ monicFinsetDivQ (k := k) n P m ↔ f.Monic ∧ f.natDegree = n ∧ P ^ m ∣ f := by
  classical
  rw [monicFinsetDivQ, Finset.mem_filter, mem_monicFinsetQ]
  tauto

theorem fiber_sumQ {χ : k[X] → ℂ}
    (hχ1 : χ 1 = 1) (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q)
    (n : ℕ) {P : k[X]} (hP : P.Monic) (hi : Irreducible P) {m : ℕ}
    (hm : 1 ≤ m) (hmd : m * P.natDegree ≤ n) :
    (∑ f ∈ monicFinsetDivQ (k := k) n P m, χ f)
      = χ P ^ m * AQ χ (n - m * P.natDegree) := by
  classical
  have hQ : P ^ m ≠ 0 := (hP.pow m).ne_zero
  have hset : monicFinsetDivQ (k := k) n P m =
      (monicFinsetQ (k := k) (n - m * P.natDegree)).image (fun g => P ^ m * g) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfm, hfn, hdvd⟩ := mem_monicFinsetDivQ.mp hf
      obtain ⟨g, hg⟩ := hdvd
      have hgm : g.Monic := Monic.of_mul_monic_left (hP.pow m) (hg ▸ hfm)
      have hgk : g.natDegree = n - m * P.natDegree := by
        have hmul := (hP.pow m).natDegree_mul hgm
        rw [← hg, hfn, natDegree_pow] at hmul
        omega
      exact Finset.mem_image.mpr ⟨g, mem_monicFinsetQ.mpr ⟨hgm, hgk⟩, hg.symm⟩
    · intro hf
      obtain ⟨g, hg, hfg⟩ := Finset.mem_image.mp hf
      obtain ⟨hgm, hgk⟩ := mem_monicFinsetQ.mp hg
      rw [← hfg]
      refine mem_monicFinsetDivQ.mpr ⟨(hP.pow m).mul hgm, ?_, dvd_mul_right _ _⟩
      rw [Monic.natDegree_mul (hP.pow m) hgm, natDegree_pow, hgk]
      omega
  rw [hset, Finset.sum_image]
  · rw [Finset.sum_congr rfl (fun g _ => by rw [hχmul, chi_pow hχ1 hχmul]),
      ← Finset.mul_sum]
    rfl
  · intro g _ g' _ h
    exact mul_left_cancel₀ hQ h

/-- Euler 桥右端：`B_j = Σ_{d|j} d · Σ_{deg P = d} χ(P)^{j/d}`。 -/
noncomputable def BQ (χ : k[X] → ℂ) (j : ℕ) : ℂ :=
  ∑ d ∈ j.divisors, (d : ℂ) * ∑ P ∈ irrMonicFinsetQ (k := k) d, χ P ^ (j / d)

/-- **有限双计数**：`n·A_n = Σ_{j=1}^n B_j·A_{n-j}`。 -/
theorem double_countingQ {χ : k[X] → ℂ}
    (hχ1 : χ 1 = 1) (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q)
    (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) * AQ χ n = ∑ j ∈ Finset.Icc 1 n, BQ χ j * AQ χ (n - j) := by
  classical
  have hstep1 : (n : ℂ) * AQ χ n
      = ∑ f ∈ monicFinsetQ (k := k) n,
          ∑ p ∈ allPairsQ (k := k) n, ppWeightQ f p.1 p.2 * χ f := by
    rw [AQ, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro f hf
    rw [← sum_degrees_eq_degQ n hf, Finset.sum_mul]
  have hstep2 : (∑ f ∈ monicFinsetQ (k := k) n,
        ∑ p ∈ allPairsQ (k := k) n, ppWeightQ f p.1 p.2 * χ f)
      = ∑ p ∈ allPairsQ (k := k) n,
          ∑ f ∈ monicFinsetQ (k := k) n, ppWeightQ f p.1 p.2 * χ f :=
    Finset.sum_comm
  have hstep3 : ∀ p ∈ allPairsQ (k := k) n,
      (∑ f ∈ monicFinsetQ (k := k) n, ppWeightQ f p.1 p.2 * χ f)
        = (p.1.natDegree : ℂ) * χ p.1 ^ p.2 * AQ χ (n - p.2 * p.1.natDegree) := by
    intro p hp
    obtain ⟨hPm, hPi, hPd, hm1, hmn, hmd⟩ := mem_allPairsQ.mp hp
    have hpp : ∀ f, ppWeightQ f p.1 p.2 * χ f
        = (if p.1 ^ p.2 ∣ f then (p.1.natDegree : ℂ) * χ f else 0) := by
      intro f
      unfold ppWeightQ
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun f _ => hpp f), ← Finset.sum_filter, ← monicFinsetDivQ,
      ← Finset.mul_sum, fiber_sumQ hχ1 hχmul n hPm hPi hm1 hmd]
    ring
  have hgroup : (∑ p ∈ allPairsQ (k := k) n,
        (p.1.natDegree : ℂ) * χ p.1 ^ p.2 * AQ χ (n - p.2 * p.1.natDegree))
      = ∑ j ∈ Finset.Icc 1 n, ∑ p ∈ allPairsQ (k := k) n,
          (if p.2 * p.1.natDegree = j then
            (p.1.natDegree : ℂ) * χ p.1 ^ p.2 * AQ χ (n - j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨-, hPi, hPd, hm1, hmn, hmd⟩ := mem_allPairsQ.mp hp
    have hdpos : 0 < p.1.natDegree := hPi.natDegree_pos
    have hpos : 0 < p.2 * p.1.natDegree := Nat.mul_pos (by omega) hdpos
    have hmem : p.2 * p.1.natDegree ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨hpos, hmd⟩
    rw [Finset.sum_ite_eq, if_pos hmem]
  have hfiber : ∀ j ∈ Finset.Icc 1 n,
      (∑ p ∈ allPairsQ (k := k) n, (if p.2 * p.1.natDegree = j then
        (p.1.natDegree : ℂ) * χ p.1 ^ p.2 else 0)) = BQ χ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hjn⟩ := hj
    have hsimp : ∀ (P : k[X]) (m : ℕ),
        (if m * P.natDegree ≤ n then
          (if m * P.natDegree = j then (P.natDegree : ℂ) * χ P ^ m else 0) else 0)
          = (if m * P.natDegree = j then (P.natDegree : ℂ) * χ P ^ m else 0) := by
      intro P m
      by_cases h : m * P.natDegree = j
      · have hle : m * P.natDegree ≤ n := by omega
        rw [if_pos hle, if_pos h]
      · by_cases h2 : m * P.natDegree ≤ n <;> simp [h, h2]
    rw [allPairsQ, Finset.sum_filter, Finset.sum_product,
      Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun m _ => hsimp P m))]
    have hm_sum : ∀ P : k[X], P.Monic → Irreducible P →
        (∑ m ∈ Finset.Icc 1 n,
            (if m * P.natDegree = j then (P.natDegree : ℂ) * χ P ^ m else 0))
          = (if P.natDegree ∣ j then (P.natDegree : ℂ) * χ P ^ (j / P.natDegree) else 0) := by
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
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [if_neg]
        rintro h
        exact hdj ⟨m, by rw [← h, mul_comm]⟩
    rw [Finset.sum_congr rfl (fun P hP =>
      hm_sum P (mem_irrMonicFinsetLEQ.mp hP).1 (mem_irrMonicFinsetLEQ.mp hP).2.1)]
    rw [irrMonicFinsetLEQ, Finset.sum_biUnion, BQ]
    · have hinner : ∀ d ∈ Finset.range (n + 1),
          (∑ P ∈ irrMonicFinsetQ (k := k) d,
              (if P.natDegree ∣ j then (P.natDegree : ℂ) * χ P ^ (j / P.natDegree) else 0))
            = (if d ∣ j then (d : ℂ) * ∑ P ∈ irrMonicFinsetQ (k := k) d,
              χ P ^ (j / d) else 0) := by
        intro d _
        by_cases hdj : d ∣ j
        · rw [if_pos hdj, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro P hP
          rw [mem_irrMonicFinsetQ] at hP
          rw [hP.2.2, if_pos hdj]
        · rw [if_neg hdj]
          refine Finset.sum_eq_zero ?_
          intro P hP
          rw [mem_irrMonicFinsetQ] at hP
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
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr (fun P hPa hPb => by
        rw [mem_irrMonicFinsetQ] at hPa hPb
        exact hab (hPa.2.2.symm.trans hPb.2.2))
  rw [hstep1, hstep2, Finset.sum_congr rfl hstep3, hgroup]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h1 : (∑ p ∈ allPairsQ (k := k) n, (if p.2 * p.1.natDegree = j then
        (p.1.natDegree : ℂ) * χ p.1 ^ p.2 * AQ χ (n - j) else 0))
      = (∑ p ∈ allPairsQ (k := k) n, (if p.2 * p.1.natDegree = j then
        (p.1.natDegree : ℂ) * χ p.1 ^ p.2 else 0)) * AQ χ (n - j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.2 * p.1.natDegree = j <;> simp [h]
  rw [h1, hfiber j hj]

end Euler

/-! ## 导数识别 -/

section Identify

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- 由点数条件读出扩域次数。 -/
theorem finrank_eq_of_card_pow {j : ℕ} (hcard : Fintype.card K = Fintype.card k ^ j) :
    Module.finrank k K = j := by
  have h := Module.natCard_eq_pow_finrank (K := k) (V := K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [hcard] at h
  exact Nat.pow_right_injective Fintype.one_lt_card h.symm

/-- 复值三点特征。 -/
noncomputable def chiQC (k : Type*) [Field k] [Fintype k] [DecidableEq k] (P : k[X]) : ℂ :=
  (chiQ k P : ℂ)

theorem chiQC_one {k : Type*} [Field k] [Fintype k] [DecidableEq k] :
    chiQC k (1 : k[X]) = 1 := by
  unfold chiQC chiQ
  simp

theorem chiQC_mul {k : Type*} [Field k] [Fintype k] [DecidableEq k] (P Q : k[X]) :
    chiQC k (P * Q) = chiQC k P * chiQC k Q := by
  unfold chiQC
  rw [chiQ_mul]
  push_cast
  ring

/-- 把 `irrMonicFinsetLEQ` 上的和化成 `B_j`。 -/
theorem sum_irrMonicFinsetLEQ_BQ {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (χ : k[X] → ℂ) (j : ℕ) (hj : 1 ≤ j) :
    (∑ P ∈ irrMonicFinsetLEQ (k := k) j,
        (if P.natDegree ∣ j then (P.natDegree : ℂ) * χ P ^ (j / P.natDegree) else 0))
      = BQ χ j := by
  classical
  have hdisj : (↑(Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
      (fun d => irrMonicFinsetQ (k := k) d) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr (fun P hPa hPb => by
      rw [mem_irrMonicFinsetQ] at hPa hPb
      exact hab (hPa.2.2.symm.trans hPb.2.2))
  rw [irrMonicFinsetLEQ, Finset.sum_biUnion hdisj, BQ]
  have hinner : ∀ d ∈ Finset.range (j + 1),
      (∑ P ∈ irrMonicFinsetQ (k := k) d,
          (if P.natDegree ∣ j then (P.natDegree : ℂ) * χ P ^ (j / P.natDegree) else 0))
        = (if d ∣ j then (d : ℂ) * ∑ P ∈ irrMonicFinsetQ (k := k) d, χ P ^ (j / d) else 0) := by
    intro d _
    by_cases hdj : d ∣ j
    · rw [if_pos hdj, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro P hP
      rw [mem_irrMonicFinsetQ] at hP
      rw [hP.2.2, if_pos hdj]
    · rw [if_neg hdj]
      refine Finset.sum_eq_zero ?_
      intro P hP
      rw [mem_irrMonicFinsetQ] at hP
      rw [hP.2.2, if_neg hdj]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilter : (Finset.range (j + 1)).filter (fun d => d ∣ j) = j.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨hdn, hdj⟩
      exact ⟨hdj, by omega⟩
    · rintro ⟨hdj, -⟩
      have hle : d ≤ j := Nat.le_of_dvd hj hdj
      exact ⟨by omega, hdj⟩
  rw [hfilter]

/-- **点贡献按极小多项式分组**：`Σ_x η_K(M(x)) = B_j`。 -/
theorem sum_quadraticChar_M_eq_BQ (j : ℕ) (hj : 1 ≤ j) (hk : ringChar k ≠ 2)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((∑ x : K, quadraticChar K (x * (x - 1) * (x - 2)) : ℤ) : ℂ)
      = BQ (chiQC k) j := by
  classical
  have hfin : Module.finrank k K = j := finrank_eq_of_card_pow hcard
  push_cast
  have hstep : ∀ x : K, (quadraticChar K (x * (x - 1) * (x - 2)) : ℂ)
      = ∑ P ∈ irrMonicFinsetLEQ (k := k) j,
          (if minpoly k x = P then chiQC k P ^ (j / P.natDegree) else 0) := by
    intro x
    have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have hmem : minpoly k x ∈ irrMonicFinsetLEQ (k := k) j := by
      rw [mem_irrMonicFinsetLEQ]
      exact ⟨minpoly.monic hx, minpoly.irreducible hx,
        Nat.le_of_dvd (by omega) (minpoly_natDegree_dvd_gen j hcard x)⟩
    rw [quadraticChar_M_eq_chiQ hk j hj hcard hfin x]
    push_cast
    rw [Finset.sum_eq_single (minpoly k x)]
    · rw [if_pos rfl]
      rfl
    · intro P _ hP
      rw [if_neg (fun h => hP h.symm)]
    · exact fun hnot => absurd hmem hnot
  rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
  have hinner : ∀ P ∈ irrMonicFinsetLEQ (k := k) j,
      (∑ x : K, (if minpoly k x = P then chiQC k P ^ (j / P.natDegree) else 0))
        = (if P.natDegree ∣ j then (P.natDegree : ℂ) * chiQC k P ^ (j / P.natDegree)
            else 0) := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLEQ.mp hP
    have hcard' := card_minpoly_fiber_gen j hcard hPm hPi
    rw [← Finset.sum_filter, Finset.sum_const, hcard', nsmul_eq_mul]
    by_cases hdj : P.natDegree ∣ j
    · rw [if_pos hdj, if_pos hdj]
    · rw [if_neg hdj, if_neg hdj, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_irrMonicFinsetLEQ_BQ (chiQC k) j hj

/-- `Σ_x η_K(M(x)) = S_q(K)`（平移 `x ↦ x+1` 即 `y² = t³ - t`）。 -/
theorem sum_M_eq_Sq (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (∑ x : K, quadraticChar K (x * (x - 1) * (x - 2))) = Sq K := by
  unfold Sq
  rw [← Equiv.sum_comp (Equiv.addRight (1 : K))
    (fun x : K => quadraticChar K (x * (x - 1) * (x - 2)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  show quadraticChar K ((t + 1) * ((t + 1) - 1) * ((t + 1) - 2)) = quadraticChar K (t ^ 3 - t)
  congr 1
  ring

/-- **导数识别**：素幂点数的偏差就是 Euler 对数导数的第 `j` 个系数。 -/
theorem Sq_eq_BQ (j : ℕ) (hj : 1 ≤ j) (hk : ringChar k ≠ 2)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((Sq K : ℤ) : ℂ) = BQ (chiQC k) j := by
  rw [← sum_M_eq_Sq K]
  exact sum_quadraticChar_M_eq_BQ j hj hk hcard

/-- 平面上 `y² = f(x)` 的仿射点数等于 `q + Σ_x η(f(x))`。 -/
theorem card_pts_eq (hk : ringChar K ≠ 2) (f : K → K) :
    ((univ.filter (fun p : K × K => p.2 ^ 2 = f p.1)).card : ℤ)
      = Fintype.card K + ∑ x : K, quadraticChar K (f x) := by
  classical
  have hcard : ∀ x : K, ((univ.filter (fun y : K => y ^ 2 = f x)).card : ℤ)
      = quadraticChar K (f x) + 1 := by
    intro x
    simpa [Set.toFinset_ofPred] using quadraticChar_card_sqrts hk (f x)
  have hsplit : (univ.filter (fun p : K × K => p.2 ^ 2 = f p.1)).card
      = ∑ x : K, (univ.filter (fun y : K => y ^ 2 = f x)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ =>
      (Finset.card_filter (s := (univ : Finset K)) (p := fun y : K => y ^ 2 = f x)).symm
  rw [hsplit, Nat.cast_sum]
  simp_rw [hcard]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
/-- 仿射点数形式：`N_aff(q^j) - q^j = B_j`。 -/
theorem Naff_M_sub_card_eq_BQ (j : ℕ) (hj : 1 ≤ j) (hk : ringChar k ≠ 2)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((((univ.filter (fun p : K × K => p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - 2))).card : ℤ)
        - Fintype.card K : ℤ) : ℂ) = BQ (chiQC k) j := by
  classical
  have hkK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
  have h2 : ((univ.filter (fun p : K × K => p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - 2))).card : ℤ)
        - Fintype.card K = ∑ x : K, quadraticChar K (x * (x - 1) * (x - 2)) := by
    rw [card_pts_eq (K := K) hkK (fun x : K => x * (x - 1) * (x - 2))]
    ring
  rw [h2]
  exact sum_quadraticChar_M_eq_BQ j hj hk hcard

end Identify

/-! ## 回归检查 -/

/-- `𝔽₅` 上 `S_5 = 2`（与 `Naff5_one` 的点数一致）。 -/
theorem Sq_five : Sq (ZMod 5) = 2 := by
  unfold Sq
  decide

/-- `𝔽₃` 上 `S_3 = 0`（`q ≡ 3 (mod 4)` 分支）。 -/
theorem Sq_three : Sq (ZMod 3) = 0 := by
  unfold Sq
  decide
