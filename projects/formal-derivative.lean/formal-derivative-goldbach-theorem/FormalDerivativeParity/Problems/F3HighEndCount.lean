import FormalDerivativeParity.Problems.F3TraceHighEnd
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# 固定三元域高次端候选集的量化

承接 `F3TraceHighEnd`。本模块把蓝图 §2 的量化声明逐步机器化，避免域扩张实例摩擦：

* `trace_surjective_zmod3`：迹 $\operatorname{Tr}_{\mathbb F_{3^n}/\mathbb F_3}$ 满射（有限域可分）；
* `exists_trace_one`：每个 $n>0$ 都有 $\beta$ 使 $\operatorname{Tr}(\beta)=1$——合法高次端非空；
* `card_trace_one` / `card_traceOneSet`：迹 $1$ 纤维基数 $3^{n-1}$；
* `map_minpoly_eq_prod_orbit`：$n=3^k$ 时迹 $1$ 元素的极小多项式在 $\mathbb F_{3^n}$ 上
  完全分裂为 $3$-Frobenius 轨道（根互异、恰 $n$ 个）；
* `card_highEndSet`：**高次端计数**——合法高次端集合（迹 $1$ 元素的极小多项式全体）
  基数为 $3^{n-1}/n$，因为 $\beta\mapsto\minpoly\beta$ 在迹 $1$ 集上恰好 $n$-对-$1$；
* `mem_highEndSet_iff`：**候选集刻画**——该集合恰为次首项 $-1$ 的首一不可约 $n$ 次式全体；
* `cubeGoldbachTarget` / `cubeHit` / `cubeGoldbach_of_hit` / `cubeHit_iff_polyForm`：
  形式目标与开放核心「命中」的命名命题及归约链。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial
open scoped IntermediateField

/-- 迹满射：有限域扩张可分，`Algebra.trace_surjective` 适用。 -/
theorem trace_surjective_zmod3 {n : ℕ} (hn : 0 < n) :
    Function.Surjective (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  classical
  exact Algebra.trace_surjective (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)

/-- **合法高次端非空**：每个 $n>0$ 存在 $\beta\in\mathbb F_{3^n}$ 使 $\operatorname{Tr}(\beta)=1$。 -/
theorem exists_trace_one {n : ℕ} (hn : 0 < n) :
    ∃ β : FiniteField.Extension (ZMod 3) 3 n,
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  classical
  obtain ⟨β, hβ⟩ := trace_surjective_zmod3 hn 1
  exact ⟨β, hβ⟩

/-- **迹为 1 的纤维基数 $3^{n-1}$**：纤维与核平移等价，秩零化度给 $\#\ker=3^n/3$。 -/
theorem card_trace_one {n : ℕ} (hn : 0 < n) :
    Nat.card {β : FiniteField.Extension (ZMod 3) 3 n //
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1} = 3 ^ (n - 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨β₀, hb₀⟩ := exists_trace_one hn
  have hcard : Nat.card {β : FiniteField.Extension (ZMod 3) 3 n //
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1} =
      Nat.card (LinearMap.ker (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) := by
    refine Nat.card_congr ⟨fun β => ⟨β - β₀, by
        rw [LinearMap.mem_ker, LinearMap.map_sub, β.prop, hb₀, sub_self]⟩,
      fun γ => ⟨β₀ + γ, by
        have hγ : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ = 0 :=
          LinearMap.mem_ker.mp γ.prop
        rw [LinearMap.map_add, hb₀, hγ, add_zero]⟩,
      fun β => by ext; simp only [Subtype.coe_mk]; rw [add_comm, sub_add_cancel],
      fun γ => by ext; simp only [Subtype.coe_mk]; rw [add_sub_cancel_left]⟩
  have hfr : Module.finrank (ZMod 3)
      (LinearMap.ker (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))
    have hrange : Module.finrank (ZMod 3)
        (LinearMap.range (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) = 1 := by
      rw [LinearMap.range_eq_top.mpr (trace_surjective_zmod3 hn), finrank_top, Module.finrank_self]
    have hL : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
      have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
      simpa using this
    rw [hrange, hL] at hrn
    omega
  have h3 : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 3), h3, hfr]

/-- 迹为 $1$ 的元素全体。 -/
def traceOneSet (n : ℕ) [NeZero n] : Finset (FiniteField.Extension (ZMod 3) 3 n) :=
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  Finset.univ.filter fun β =>
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1

/-- 合法高次端集合：迹为 $1$ 元素的极小多项式全体。 -/
def highEndSet (n : ℕ) [NeZero n] : Finset ((ZMod 3)[X]) :=
  (traceOneSet n).image (minpoly (ZMod 3))

theorem mem_traceOneSet {n : ℕ} [NeZero n]
    (β : FiniteField.Extension (ZMod 3) 3 n) :
    β ∈ traceOneSet n ↔
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 := by
  simp [traceOneSet]

/-- 迹 $1$ 集基数 $3^{n-1}$（`card_trace_one` 的 Finset 版）。 -/
theorem card_traceOneSet {n : ℕ} [NeZero n] (hn : 0 < n) :
    (traceOneSet n).card = 3 ^ (n - 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  classical
  have h1 : (traceOneSet n).card =
      Fintype.card {β : FiniteField.Extension (ZMod 3) 3 n // β ∈ traceOneSet n} :=
    (Fintype.card_coe _).symm
  have h2 : Fintype.card {β : FiniteField.Extension (ZMod 3) 3 n // β ∈ traceOneSet n} =
      Fintype.card {β : FiniteField.Extension (ZMod 3) 3 n //
        Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1} :=
    Fintype.card_congr ⟨fun β => ⟨β, by simpa [traceOneSet] using β.2⟩,
      fun β => ⟨β, by simpa [traceOneSet] using β.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [h1, h2, ← Nat.card_eq_fintype_card, card_trace_one hn]

/-- $\mathbb F_3$ 上代入的三次方恒等式：$\operatorname{aeval}(\beta^3,f)=(\operatorname{aeval}(\beta,f))^3$。 -/
private theorem aeval_cube {n : ℕ} [NeZero n]
    (β : FiniteField.Extension (ZMod 3) 3 n) (f : (ZMod 3)[X]) :
    aeval (β ^ 3) f = (aeval β f) ^ 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (FiniteField.Extension (ZMod 3) 3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n)).injective 3
  have h3 : ∀ a : ZMod 3, a ^ 3 = a := fun a => by
    have h : a ^ Fintype.card (ZMod 3) = a := FiniteField.pow_card a
    rw [ZMod.card] at h
    exact h
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [_root_.sum_pow_char]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_pow, ← map_pow, h3, ← pow_mul, ← pow_mul, Nat.mul_comm 3 e]

/-- 极小多项式在 $3$-Frobenius 下不变。 -/
private theorem minpoly_frobenius_three {n : ℕ} [NeZero n]
    (β : FiniteField.Extension (ZMod 3) 3 n) :
    minpoly (ZMod 3) (β ^ 3) = minpoly (ZMod 3) β := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hint : IsIntegral (ZMod 3) β := IsIntegral.of_finite (ZMod 3) β
  refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) ?_
    (minpoly.monic hint)).symm
  rw [aeval_cube, minpoly.aeval, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]

/-- 极小多项式在 $3^i$-Frobenius 下不变。 -/
private theorem minpoly_frobenius_pow {n : ℕ} [NeZero n]
    (β : FiniteField.Extension (ZMod 3) 3 n) (i : ℕ) :
    minpoly (ZMod 3) (β ^ 3 ^ i) = minpoly (ZMod 3) β := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, minpoly_frobenius_three, ih]

/-- 绝对迹在 $3$-Frobenius 下不变。 -/
theorem trace_frobenius_three {n : ℕ} (hn : 0 < n)
    (β : FiniteField.Extension (ZMod 3) 3 n) :
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (β ^ 3) =
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  haveI : CharP (FiniteField.Extension (ZMod 3) 3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n)).injective 3
  have h3 : ∀ a : ZMod 3, a ^ 3 = a := fun a => by
    have h : a ^ Fintype.card (ZMod 3) = a := FiniteField.pow_card a
    rw [ZMod.card] at h
    exact h
  refine (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)).injective ?_
  have hshift : (∑ i ∈ Finset.range n, (β ^ 3) ^ (3 ^ i)) =
      (∑ i ∈ Finset.range n, β ^ (3 ^ i)) ^ 3 := by
    rw [_root_.sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 (3 ^ i)]
  rw [← trace_eq_sum_frobenius_pow hn (β ^ 3), ← trace_eq_sum_frobenius_pow hn β,
    hshift, trace_eq_sum_frobenius_pow hn β, ← map_pow, h3]

/-- 迹 $1$ 的 Frobenius 轨道互不相同（精确次数 $n=3^k$）。 -/
private theorem pow_frobenius_ne {n k : ℕ} [NeZero n] (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    β ^ 3 ^ i ≠ β ^ 3 ^ j := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  have h3card : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hdeg : (minpoly (ZMod 3) β).natDegree = n := degree_eq_of_trace_one hk hn β htr
  have hQ : Irreducible (minpoly (ZMod 3) β) :=
    minpoly.irreducible (IsIntegral.of_finite (ZMod 3) β)
  have hlt : ∀ a b : ℕ, a < b → b < n → β ^ 3 ^ a ≠ β ^ 3 ^ b := by
    intro a b hab hb h
    have hfix : (β ^ 3 ^ a) ^ 3 ^ (b - a) = β ^ 3 ^ a := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
      exact h.symm
    have haeval : aeval (β ^ 3 ^ a) ((X : (ZMod 3)[X]) ^ (3 ^ (b - a)) - X) = 0 := by
      have key : aeval (β ^ 3 ^ a) ((X : (ZMod 3)[X]) ^ (3 ^ (b - a)) - X) =
          (β ^ 3 ^ a) ^ 3 ^ (b - a) - β ^ 3 ^ a := by simp
      rw [key, hfix, sub_self]
    have hmin : minpoly (ZMod 3) (β ^ 3 ^ a) ∣ (X : (ZMod 3)[X]) ^ (3 ^ (b - a)) - X :=
      minpoly.dvd (x := β ^ 3 ^ a) _ haeval
    rw [minpoly_frobenius_pow β a] at hmin
    have hiff := hQ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := b - a)
    rw [h3card, hdeg] at hiff
    refine absurd (hiff.mpr hmin) (Nat.not_dvd_of_pos_of_lt ?_ ?_) <;> omega
  rcases Nat.lt_or_gt_of_ne hij with hij' | hij'
  · exact hlt i j hij' hj
  · exact fun h => hlt j i hij' hi h.symm

/-- 轨道中每个元素都是 $Q.\text{map}$ 的根：$Q = \minpoly\beta_0$。 -/
private theorem aeval_frobenius_pow_minpoly {n : ℕ} [NeZero n]
    (β : FiniteField.Extension (ZMod 3) 3 n) (i : ℕ) :
    aeval (β ^ 3 ^ i) (minpoly (ZMod 3) β) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, pow_mul, aeval_cube, ih, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]

/-- **极小多项式在 $\mathbb F_{3^n}$ 上完全分裂为 Frobenius 轨道**：
$n=3^k$、$\operatorname{Tr}(\beta_0)=1$ 时
$(\minpoly\beta_0).\text{map} = \prod_{i<n}(X - \beta_0^{3^i})$。 -/
theorem map_minpoly_eq_prod_orbit {n k : ℕ} [NeZero n] (hk : 0 < k) (hn : n = 3 ^ k)
    (β₀ : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β₀ = 1) :
    (minpoly (ZMod 3) β₀).map (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) =
      ∏ i ∈ Finset.range n, (X - C (β₀ ^ 3 ^ i)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  have hn0 : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have hdeg : (minpoly (ZMod 3) β₀).natDegree = n := degree_eq_of_trace_one hk hn β₀ htr
  have hdistinct : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
      β₀ ^ 3 ^ i ≠ β₀ ^ 3 ^ j := by
    intro i hi j hj hij
    exact pow_frobenius_ne hk hn β₀ htr (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) hij
  have hmonic : Monic ((minpoly (ZMod 3) β₀).map (algebraMap (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n))) :=
    (minpoly.monic (IsIntegral.of_finite (ZMod 3) β₀)).map _
  have hnd : ((minpoly (ZMod 3) β₀).map (algebraMap (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n))).natDegree = n := by
    rw [(minpoly.monic (IsIntegral.of_finite (ZMod 3) β₀)).natDegree_map
      (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)), hdeg]
  have hdvd : (∏ i ∈ Finset.range n, (X - C (β₀ ^ 3 ^ i))) ∣
      (minpoly (ZMod 3) β₀).map (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      exact isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero_of_ne (hdistinct i hi j hj hij)).isUnit
    · intro i hi
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact aeval_frobenius_pow_minpoly β₀ i
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hmonic hdvd ?_
  rw [hnd, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

section
open scoped Classical

/-- 迹 $1$ 集上 $\minpoly$ 纤维恰为 Frobenius 轨道。 -/
private theorem fiber_eq_orbit {n k : ℕ} [NeZero n] (hk : 0 < k) (hn : n = 3 ^ k)
    (β₀ : FiniteField.Extension (ZMod 3) 3 n) (hβ₀ : β₀ ∈ traceOneSet n) :
    (traceOneSet n).filter (fun γ => minpoly (ZMod 3) γ = minpoly (ZMod 3) β₀) =
      (Finset.range n).image (fun i => β₀ ^ 3 ^ i) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  have hn0 : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β₀ = 1 := by
    simpa [traceOneSet] using hβ₀
  have htrp : ∀ i : ℕ,
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (β₀ ^ 3 ^ i) = 1 := by
    intro i
    induction i with
    | zero => simpa using htr
    | succ i ih => rw [pow_succ, pow_mul, trace_frobenius_three hn0, ih]
  classical
  apply Finset.ext
  intro γ
  constructor
  · intro h
    rw [Finset.mem_filter] at h
    obtain ⟨htrγ, hmin⟩ := h
    have hγ : aeval γ (minpoly (ZMod 3) β₀) = 0 := by
      rw [← hmin, minpoly.aeval]
    have hγL : ((minpoly (ZMod 3) β₀).map
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))).eval γ = 0 := by
      rw [Polynomial.eval_map_algebraMap, hγ]
    rw [map_minpoly_eq_prod_orbit hk hn β₀ htr] at hγL
    rw [Polynomial.eval_prod] at hγL
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hγL
    have hz : (0 : FiniteField.Extension (ZMod 3) 3 n) ∈
        (Finset.range n).val.map fun i => γ - β₀ ^ 3 ^ i := by
      rwa [Finset.prod_eq_multiset_prod, Multiset.prod_eq_zero_iff] at hγL
    obtain ⟨i, hi, h⟩ := Multiset.mem_map.mp hz
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (Finset.mem_range.mp hi), (sub_eq_zero.mp h).symm⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_filter]
    exact ⟨by rw [mem_traceOneSet]; exact htrp i, minpoly_frobenius_pow β₀ i⟩

/-- Frobenius 轨道基数为 $n$。 -/
private theorem orbit_card {n k : ℕ} [NeZero n] (hk : 0 < k) (hn : n = 3 ^ k)
    (β₀ : FiniteField.Extension (ZMod 3) 3 n) (hβ₀ : β₀ ∈ traceOneSet n) :
    ((Finset.range n).image fun i => β₀ ^ 3 ^ i).card = n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β₀ = 1 := by
    simpa [traceOneSet] using hβ₀
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_range]
  · intro i hi j hj hij
    by_contra hne
    exact absurd hij (pow_frobenius_ne hk hn β₀ htr
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne)

end

/-- **高次端计数**：$n=3^k$（$k\ge1$）时合法高次端集合的基数为 $3^{n-1}/n$。
迹 $1$ 集（$3^{n-1}$ 个）经 $\beta\mapsto\minpoly\beta$ 恰好 $n$-对-$1$。 -/
theorem card_highEndSet {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) (hn : n = 3 ^ k) :
    (highEndSet n).card = 3 ^ (n - 1) / n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hn0 : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have hfib : ∀ Q ∈ (traceOneSet n).image (minpoly (ZMod 3)),
      ((traceOneSet n).filter fun β => minpoly (ZMod 3) β = Q).card = n := by
    intro Q hQ
    obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hQ
    rw [fiber_eq_orbit hk hn β₀ hβ₀]
    exact orbit_card hk hn β₀ hβ₀
  have hS := card_traceOneSet hn0
  rw [Finset.card_eq_sum_card_image (minpoly (ZMod 3)) (traceOneSet n)] at hS
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul] at hS
  have hS' : 3 ^ (n - 1) = n * (highEndSet n).card := by
    rw [mul_comm]
    exact hS.symm
  exact (Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne n)) hS').symm

/-- **候选集刻画**：$n=3^k$（$k\ge1$）时 $\text{highEndSet}\,n$ 恰为次首项 $-1$ 的
首一不可约 $n$ 次式全体——每个这样的 $Q$ 在 $\mathbb F_{3^n}$ 中有根 $\gamma$，
其 $\minpoly$ 即 $Q$，且塔式 $\operatorname{finrank}=1$ 给出 $\operatorname{Tr}(\gamma)=1$。 -/
theorem mem_highEndSet_iff {n k : ℕ} [NeZero n] (hk : 0 < k) (hn : n = 3 ^ k)
    (Q : (ZMod 3)[X]) :
    Q ∈ highEndSet n ↔
      Q.Monic ∧ Irreducible Q ∧ Q.natDegree = n ∧ Q.nextCoeff = -1 := by
  constructor
  · intro h
    obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp h
    have htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β₀ = 1 := by
      simpa [traceOneSet] using hβ₀
    obtain ⟨hm, hi, hd⟩ := minpoly_monic_irreducible_of_trace_one hk hn β₀ htr
    exact ⟨hm, hi, hd, minpoly_nextCoeff_of_trace_one hk hn β₀ htr⟩
  · intro h
    obtain ⟨hQm, hQ, hQdeg, hQnext⟩ := h
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
    have hn0 : 0 < n := by
      rw [hn]
      exact pow_pos (by norm_num) k
    have h3card : Nat.card (ZMod 3) = 3 := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    -- $Q\mid X^{3^n}-X$：次数整除 $n$
    have hdvd : Q ∣ (X : (ZMod 3)[X]) ^ (3 ^ n) - X := by
      have hiff := hQ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
      rw [h3card] at hiff
      exact hiff.mp (by rw [hQdeg])
    -- $Q.\text{map}$ 在 $\mathbb F_{3^n}$ 上分裂（分裂域内 $X^{3^n}-X$ 全分裂）
    have hmapX : ((X : (ZMod 3)[X]) ^ (3 ^ n) - X).map
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) =
        (X : (FiniteField.Extension (ZMod 3) 3 n)[X]) ^ (3 ^ n) - X := by
      simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    have hsp : Splits (((X : (ZMod 3)[X]) ^ (3 ^ n) - X).map
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) := by
      have hcard : Fintype.card (FiniteField.Extension (ZMod 3) 3 n) = 3 ^ n := by
        rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, h3card]
      haveI : IsSplittingField (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
          ((X : (ZMod 3)[X]) ^ Fintype.card (FiniteField.Extension (ZMod 3) 3 n) - X) :=
        FiniteField.isSplittingField_sub (FiniteField.Extension (ZMod 3) 3 n) (ZMod 3)
      have := IsSplittingField.splits (L := FiniteField.Extension (ZMod 3) 3 n)
        ((X : (ZMod 3)[X]) ^ Fintype.card (FiniteField.Extension (ZMod 3) 3 n) - X)
      convert this using 1
      rw [hcard]
    have hgnz : ((X : (ZMod 3)[X]) ^ (3 ^ n) - X).map
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) ≠ 0 := by
      rw [hmapX]
      exact Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow (NeZero.ne n) (by norm_num))
    have hsplit : Splits (Q.map (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) :=
      hsp.of_dvd hgnz (Polynomial.map_dvd _ hdvd)
    -- 分裂给出根
    have hdeg2 : (Q.map (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))).natDegree
        = n := by
      rw [hQm.natDegree_map (algebraMap (ZMod 3)
        (FiniteField.Extension (ZMod 3) 3 n)), hQdeg]
    have hdegne : (Q.map (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))).degree
        ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (show Q.map _ ≠ 0 from (hQm.map _).ne_zero), hdeg2]
      exact Nat.cast_ne_zero.mpr (NeZero.ne n)
    obtain ⟨γ, hγ⟩ := hsplit.exists_eval_eq_zero hdegne
    -- $\minpoly\gamma=Q$，塔式 $\operatorname{finrank}=1$ 给 $\operatorname{Tr}\gamma=1$
    have hax : aeval γ Q = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      simpa using hγ
    have hmin : minpoly (ZMod 3) γ = Q :=
      (minpoly.eq_of_irreducible_of_monic hQ hax hQm).symm
    have hfin : Module.finrank ((ZMod 3)⟮γ⟯)
        (FiniteField.Extension (ZMod 3) 3 n) = 1 := by
      have hKL : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
        have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
        simpa using this
      have hKS : Module.finrank (ZMod 3) ((ZMod 3)⟮γ⟯) = n := by
        rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 3) γ), hmin, hQdeg]
      have hmul := Module.finrank_mul_finrank (F := ZMod 3) (K := (ZMod 3)⟮γ⟯)
        (A := FiniteField.Extension (ZMod 3) 3 n)
      rw [hKS, hKL] at hmul
      exact Nat.eq_of_mul_eq_mul_left hn0 (hmul.trans (Nat.mul_one n).symm)
    have htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ = 1 := by
      have h2 := trace_eq_finrank_mul_minpoly_nextCoeff (K := ZMod 3)
        (L := FiniteField.Extension (ZMod 3) 3 n) γ
      rw [hfin, hmin, hQnext] at h2
      simpa using h2
    exact Finset.mem_image.mpr ⟨γ, by simpa [traceOneSet] using htr, hmin⟩

/-- **立方族强哥德巴赫（形式目标）**：每个首一 $n/3$ 次 $H$ 的 $H^3$ 都有
$(n-1,n)$ 双不可约表示。 -/
def cubeGoldbachTarget (n : ℕ) : Prop :=
  ∀ H : (ZMod 3)[X], H.Monic → H.natDegree = n / 3 →
    ∃ P Q : (ZMod 3)[X], Irreducible P ∧ Irreducible Q ∧
      P.natDegree = n - 1 ∧ Q.natDegree = n ∧ P + Q = H ^ 3

/-- **命中命题（开放核心）**：每个首一 $n/3$ 次 $H$ 都容许某个迹 $1$ 元素
$\beta\in\mathbb F_{3^n}$ 使 $H^3-\minpoly\beta$ 不可约。 -/
def cubeHit (n : ℕ) [NeZero n] : Prop :=
  ∀ H : (ZMod 3)[X], H.Monic → H.natDegree = n / 3 →
    ∃ β ∈ traceOneSet n, Irreducible (H ^ 3 - minpoly (ZMod 3) β)

/-- **命中 ⟹ 目标**：$n=3^k$（$k\ge1$）时 $\text{cubeHit}\,n$ 推出立方族强哥德巴赫。 -/
theorem cubeGoldbach_of_hit {n k : ℕ} [NeZero n] (hk : 0 < k) (hn : n = 3 ^ k)
    (h : cubeHit n) : cubeGoldbachTarget n := by
  intro H hH hdeg
  obtain ⟨β, hβ, hP⟩ := h H hH hdeg
  exact cube_window_of_trace_one_hit hk hn H hH hdeg β (by simpa [traceOneSet] using hβ) hP

/-- **命中的纯多项式形**：$\text{cubeHit}\,n$ 等价于「每个首一 $n/3$ 次 $H$ 都容许
$\text{highEndSet}\,n$ 中某 $Q$ 使 $H^3-Q$ 不可约」。候选恰有 $3^{n-1}/n$ 个。 -/
theorem cubeHit_iff_polyForm {n : ℕ} [NeZero n] :
    cubeHit n ↔
      ∀ H : (ZMod 3)[X], H.Monic → H.natDegree = n / 3 →
        ∃ Q ∈ highEndSet n, Irreducible (H ^ 3 - Q) := by
  constructor
  · intro h H hH hdeg
    obtain ⟨β, hβ, hP⟩ := h H hH hdeg
    exact ⟨minpoly (ZMod 3) β, Finset.mem_image.mpr ⟨β, hβ, rfl⟩, hP⟩
  · intro h H hH hdeg
    obtain ⟨Q, hQ, hP⟩ := h H hH hdeg
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨β, hβ, hP⟩

end FormalDerivativeParity
