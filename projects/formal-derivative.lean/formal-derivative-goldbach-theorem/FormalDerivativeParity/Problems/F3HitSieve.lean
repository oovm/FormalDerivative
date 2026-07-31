import FormalDerivativeParity.Problems.F3HighEndCount
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

/-!
# 固定三元域命中的筛归约与第一块地基

承接 `F3HighEndCount`。开放核心 `cubeHit` 的障碍（纸面
`goldbach-small-field/simultaneous-lifts-and-trace.md` §4）是迹-范数混合计数。
本模块把它转化为**二次特征**语言并钉死计数目标：

* `isSquare_iff_norm_eq_one`：$\mathbb F_{3^n}$（$n\ge1$）单位群循环、阶 $3^n-1$ 为偶，
  故 $\operatorname{Tr}$-条件里的范数等式 $N(\gamma)=1$ 恰等价于 $\gamma$ 是平方——
  混合计数从此只涉及二次特征，其高斯和 $G^2=-3^n$ 是初等的；
* `F3HitSieve`：把命中归约为"坏集（使 $H^3-\minpoly\beta$ 可约的迹 $1$ 元素）
  严格小于整个迹 $1$ 集"的计数命题；
* `cubeHit_of_F3HitSieve`：筛假设 ⟹ 命中（鸽笼）。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

/-- $\sum_{i<n}3^i=(3^n-1)/2$。 -/
private lemma sum_pow_three (n : ℕ) :
    (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = (3 ^ n - 1) / 2 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (3 : ℕ) ^ i) * 2 + 1 = 3 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_mul, pow_succ]
        generalize (∑ i ∈ Finset.range m, (3 : ℕ) ^ i) = S at ih ⊢
        generalize (3 : ℕ) ^ m = P at ih ⊢
        omega
  have h := key n
  rw [Nat.mul_comm] at h
  generalize (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = S at h ⊢
  generalize (3 : ℕ) ^ n = P at h ⊢
  exact (Nat.div_eq_of_eq_mul_left (by norm_num : (0 : ℕ) < 2) (by omega)).symm

/-- **范数等于 $1$ 当且仅当平方**：$\mathbb F_{3^n}$（$n\ge1$）的单位群循环、
阶 $3^n-1$ 为偶，$N(\gamma)=\gamma^{(3^n-1)/2}$。 -/
theorem isSquare_iff_norm_eq_one {n : ℕ} [NeZero n] (hn : 0 < n)
    (γ : (FiniteField.Extension (ZMod 3) 3 n)ˣ) :
    IsSquare ((γ : _) : FiniteField.Extension (ZMod 3) 3 n) ↔
      Algebra.norm (ZMod 3) ((γ : _) : FiniteField.Extension (ZMod 3) 3 n) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  haveI : Fintype ((FiniteField.Extension (ZMod 3) 3 n)ˣ) := Fintype.ofFinite _
  have h3card : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcardL : Fintype.card (FiniteField.Extension (ZMod 3) 3 n) = 3 ^ n := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, h3card]
  have hM : Nat.card (FiniteField.Extension (ZMod 3) 3 n)ˣ = 3 ^ n - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcardL]
  have hMeven : 2 ∣ 3 ^ n - 1 := by
    have h1 : 3 ^ n % 2 = 1 := by
      have hm : 3 ^ n ≡ 1 ^ n [MOD 2] := Nat.ModEq.pow n (by decide)
      rwa [one_pow] at hm
    omega
  -- 范数公式：algebraMap (norm x) = x ^ ((3^n-1)/2)
  have hnorm : ∀ x : (FiniteField.Extension (ZMod 3) 3 n)ˣ,
      algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
        (Algebra.norm (ZMod 3) (x : FiniteField.Extension (ZMod 3) 3 n)) =
        (x : FiniteField.Extension (ZMod 3) 3 n) ^ ((3 ^ n - 1) / 2) := by
    intro x
    have h1 := FiniteField.algebraMap_norm_eq_pow_sum (K := ZMod 3)
      (L := FiniteField.Extension (ZMod 3) 3 n) (x : FiniteField.Extension (ZMod 3) 3 n)
    have hfr : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
      have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
      simpa using this
    rw [h1, hfr, h3card, sum_pow_three]
  have hcore : Algebra.norm (ZMod 3) (γ : FiniteField.Extension (ZMod 3) 3 n) = 1 ↔
      ((γ : _) : FiniteField.Extension (ZMod 3) 3 n) ^ ((3 ^ n - 1) / 2) = 1 := by
    constructor
    · intro h
      rw [← hnorm γ, h, map_one]
    · intro h
      exact (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)).injective
        (by rw [hnorm γ, h, map_one])
  rw [hcore]
  constructor
  · intro hsq
    obtain ⟨δ, hδ⟩ := hsq
    have hδ0 : (δ : FiniteField.Extension (ZMod 3) 3 n) ≠ 0 := by
      intro hz
      have hz2 : (γ : FiniteField.Extension (ZMod 3) 3 n) = 0 := by
        rw [hδ, hz, mul_zero]
      exact Units.ne_zero γ (by simpa using hz2)
    have hp : (δ : FiniteField.Extension (ZMod 3) 3 n) ^ (3 ^ n - 1) = 1 := by
      rw [← hcardL]
      simpa using FiniteField.pow_card_sub_one_eq_one (a := (δ : _)) (ha := hδ0)
    have h3 : ((γ : _) : FiniteField.Extension (ZMod 3) 3 n) ^ ((3 ^ n - 1) / 2) =
        (δ : FiniteField.Extension (ZMod 3) 3 n) ^ (3 ^ n - 1) := by
      rw [hδ, ← pow_two, ← pow_mul, Nat.mul_div_cancel' hMeven]
    rw [h3, hp]
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator
      (α := (FiniteField.Extension (ZMod 3) 3 n)ˣ)
    have hgo : orderOf g = 3 ^ n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hM]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, γ = g ^ k := by
      have hx := hg γ
      rw [← mem_powers_iff_mem_zpowers] at hx
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, hk.symm⟩
    have hdvd : orderOf g ∣ k * ((3 ^ n - 1) / 2) :=
      orderOf_dvd_of_pow_eq_one (by
        rw [pow_mul, ← hk]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val]; simpa using h))
    rw [hgo] at hdvd
    have hpos : 0 < (3 ^ n - 1) / 2 := by
      have : 2 ≤ 3 ^ n - 1 := by
        have h1 : 1 < 3 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
        omega
      exact Nat.div_pos this (by norm_num)
    have hM2 : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := Nat.mul_div_cancel' hMeven
    have h2 : 2 ∣ k := by
      have h3 : (3 ^ n - 1) / 2 * 2 ∣ (3 ^ n - 1) / 2 * k := by
        convert hdvd using 1
        · rw [mul_comm, hM2]
        · rw [mul_comm]
      exact Nat.dvd_of_mul_dvd_mul_left hpos h3
    obtain ⟨u, rfl⟩ := h2
    refine ⟨((g ^ u : (FiniteField.Extension (ZMod 3) 3 n)ˣ) : _), ?_⟩
    calc (γ : FiniteField.Extension (ZMod 3) 3 n) =
          ((g ^ (2 * u) : (FiniteField.Extension (ZMod 3) 3 n)ˣ) : _) := by rw [← hk]
      _ = ((g ^ u : (FiniteField.Extension (ZMod 3) 3 n)ˣ) ^ 2 :
            (FiniteField.Extension (ZMod 3) 3 n)ˣ) := by
          rw [← pow_mul, mul_comm u 2]
      _ = ((g ^ u : (FiniteField.Extension (ZMod 3) 3 n)ˣ) : _) * _ := pow_two _

/-- **命中筛假设**：每个首一 $n/3$ 次 $H$ 的坏集
$\{\beta\in\text{traceOneSet}\ n:\neg\text{Irreducible}(H^3-\minpoly\beta)\}$
严格小于迹 $1$ 集。这是 §4 障碍的精确计数形式。 -/
def F3HitSieve (n : ℕ) [NeZero n] : Prop := by
  classical
  exact ∀ H : (ZMod 3)[X], H.Monic → H.natDegree = n / 3 →
    ((traceOneSet n).filter fun β =>
      ¬ Irreducible (H ^ 3 - minpoly (ZMod 3) β)).card < (traceOneSet n).card

/-- 筛假设 ⟹ 命中（鸽笼）。 -/
theorem cubeHit_of_F3HitSieve {n : ℕ} [NeZero n] (h : F3HitSieve n) : cubeHit n := by
  intro H hH hdeg
  classical
  by_contra hneg
  push Not at hneg
  have hsub : traceOneSet n ⊆
      (traceOneSet n).filter fun β => ¬ Irreducible (H ^ 3 - minpoly (ZMod 3) β) := by
    intro β hβ
    rw [Finset.mem_filter]
    exact ⟨hβ, hneg β hβ⟩
  have h1 := h H hH hdeg
  have h2 := Finset.card_le_card hsub
  omega

end FormalDerivativeParity
