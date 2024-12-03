import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# 整数表示的第二节矩框架

固定 `X`，取素数窗口

    P_X = {p : ℕ | p 素, (X + 1) / 2 ≤ p ≤ X}

以及有序表示计数

    r_X(N) = #{(p, q) ∈ P_X × P_X | p + q = N},
    D_X(h) = #{(p, q) ∈ P_X × P_X | p - q = h}.

本模块证明两条**无条件**的有限恒等式：

* `sum_repCount_eq`：`∑_N r_X(N) = #P_X ^ 2`（总数）；
* `repCount_moment_eq`：`∑_N r_X(N)^2 = ∑_h D_X(h)^2`（按和、按差各数一次同一个四元组）。

以及一条纯实数的 Cauchy–Schwarz 判据 `card_rich_ge_of_moments`：
若总质量 `T` 与二阶矩 `Q` 满足 `T ≤ ∑ r`、`∑ r^2 ≤ Q`，则至少
`T^2 / (4Q)` 个 `N` 的表示数不少于 `T / (2 #S)`。

最后给出条件性结论 `positive_proportion_of_moments`：一旦补上
`∑_h D_X(h)^2 ≤ Q` 的算术上界与 `T ≤ ∑ r` 的素数供给下界，就得到
正比例的偶数各有许多表示。

**范围说明**：本模块**没有**证明 `∑_h D_X(h)^2` 的算术上界，也没有证明
`#P_X` 的下界。Mathlib 已有素数定理 `Nat.isEquivalent_primeCounting`，
但它的 Selberg 筛只是一维抽象框架，没有素数差对的二维筛应用。因此这里的
结论是条件性的，不构成整数哥德巴赫进展；二阶矩的独立上界仍是缺口。
-/

namespace FormalDerivativeParity

open scoped BigOperators
open Finset

/-- 按纤维求和的平方恒等式：
`∑_b (#{a ∈ s | f a = b})^2` 等于 `s × s` 中 `f` 值相等的二元组个数。 -/
theorem sum_sq_card_filter {α β R : Type*} [DecidableEq β] [CommSemiring R]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hmap : ∀ a ∈ s, f a ∈ t) :
    ∑ b ∈ t, (((s.filter (fun a => f a = b)).card : R)) ^ 2
      = (((s ×ˢ s).filter (fun z => f z.1 = f z.2)).card : R) := by
  classical
  set E := (s ×ˢ s).filter (fun z => f z.1 = f z.2) with hE
  have hmaps : (E : Set (α × α)).MapsTo (fun z => f z.1) t := by
    intro z hz
    rw [hE, Finset.mem_coe, Finset.mem_filter] at hz
    exact hmap z.1 (Finset.mem_product.mp hz.1).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hfiber : (E.filter (fun z => f z.1 = b))
      = (s.filter (fun a => f a = b)) ×ˢ (s.filter (fun a => f a = b)) := by
    ext z
    simp only [hE, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hz1, hz2⟩, heq⟩, hfb⟩
      exact ⟨⟨hz1, hfb⟩, hz2, heq ▸ hfb⟩
    · rintro ⟨⟨hz1, hfb1⟩, hz2, hfb2⟩
      exact ⟨⟨⟨hz1, hz2⟩, hfb1.trans hfb2.symm⟩, hfb1⟩
  rw [hfiber, Finset.card_product]
  push_cast
  ring

/-- 等和四元组：`p₁ + p₂ = p₃ + p₄`。 -/
def sumQuad (s : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((s ×ˢ s) ×ˢ (s ×ˢ s)).filter (fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2)

/-- 等差四元组：`p₁ - p₂ = p₃ - p₄`。 -/
def diffQuad (s : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((s ×ˢ s) ×ˢ (s ×ˢ s)).filter
    (fun z => (z.1.1 : ℤ) - z.1.2 = (z.2.1 : ℤ) - z.2.2)

/-- 把 `((p₁,p₂),(p₃,p₄))` 换成 `((p₁,p₃),(p₄,p₂))`：等和变等差。 -/
def swapMiddle (z : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((z.1.1, z.2.1), (z.2.2, z.1.2))

theorem swapMiddle_injective : Function.Injective swapMiddle := by
  intro z1 z2 h
  have h1 := congrArg (fun t => t.1.1) h
  have h2 := congrArg (fun t => t.1.2) h
  have h3 := congrArg (fun t => t.2.1) h
  have h4 := congrArg (fun t => t.2.2) h
  ext <;> assumption

/-- 等和四元组与等差四元组一一对应。 -/
theorem card_sumQuad_eq_card_diffQuad (s : Finset ℕ) :
    (sumQuad s).card = (diffQuad s).card := by
  classical
  refine Finset.card_bij (fun z _ => swapMiddle z) ?hmem ?hinj ?hsurj
  · intro z hz
    simp only [sumQuad, diffQuad, swapMiddle, Finset.mem_filter, Finset.mem_product] at hz ⊢
    obtain ⟨⟨⟨hz11, hz12⟩, hz21, hz22⟩, hsum⟩ := hz
    refine ⟨⟨⟨hz11, hz21⟩, hz22, hz12⟩, ?_⟩
    have hsum' : (z.1.1 : ℤ) + z.1.2 = (z.2.1 : ℤ) + z.2.2 := by exact_mod_cast hsum
    linarith
  · intro z1 _ z2 _ h
    exact swapMiddle_injective h
  · intro w hw
    simp only [diffQuad, Finset.mem_filter, Finset.mem_product] at hw
    obtain ⟨⟨⟨hw11, hw12⟩, hw21, hw22⟩, hdiff⟩ := hw
    refine ⟨((w.1.1, w.2.2), (w.1.2, w.2.1)), ?_, ?_⟩
    · simp only [sumQuad, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hw11, hw22⟩, hw12, hw21⟩, ?_⟩
      have hdiff' : (w.1.1 : ℤ) - w.1.2 = (w.2.1 : ℤ) - w.2.2 := hdiff
      omega
    · rfl

/-- 素数窗口 `P_X = {p 素 | (X + 1) / 2 ≤ p ≤ X}`。 -/
def dyadicPrimeWindow (X : ℕ) : Finset ℕ :=
  (Finset.Icc ((X + 1) / 2) X).filter Nat.Prime

/-- 有序表示计数 `r_X(N)`。 -/
def repCount (X N : ℕ) : ℕ :=
  ((dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X).filter (fun z => z.1 + z.2 = N)).card

/-- 素数差对计数 `D_X(h)`。 -/
def diffCount (X : ℕ) (h : ℤ) : ℕ :=
  ((dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X).filter (fun z => (z.1 : ℤ) - z.2 = h)).card

/-- 窗口内二元组的和落在 `[X, 2X]`。 -/
theorem dyadicPrimeWindow_sum_mem (X : ℕ) :
    ∀ z ∈ dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X, z.1 + z.2 ∈ Finset.Icc X (2 * X) := by
  intro z hz
  rw [Finset.mem_product] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [dyadicPrimeWindow, Finset.mem_filter, Finset.mem_Icc] at hz1 hz2
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- 窗口内二元组的差落在 `[-X, X]`。 -/
theorem dyadicPrimeWindow_diff_mem (X : ℕ) :
    ∀ z ∈ dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X,
      (z.1 : ℤ) - z.2 ∈ Finset.Icc (-(X : ℤ)) (X : ℤ) := by
  intro z hz
  rw [Finset.mem_product] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [dyadicPrimeWindow, Finset.mem_filter, Finset.mem_Icc] at hz1 hz2
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- **总数**：`∑_N r_X(N) = #P_X ^ 2`。 -/
theorem sum_repCount_eq (X : ℕ) :
    ∑ N ∈ Finset.Icc X (2 * X), (repCount X N : ℝ) = ((dyadicPrimeWindow X).card : ℝ) ^ 2 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X)
    (t := Finset.Icc X (2 * X)) (f := fun z => z.1 + z.2)
    (dyadicPrimeWindow_sum_mem X)
  rw [Finset.card_product] at h
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at h'
  simpa [repCount, sq] using h'.symm

/-- **二阶矩恒等式**：按和、按差各数一次同一个四元组。 -/
theorem repCount_moment_eq (X : ℕ) :
    ∑ N ∈ Finset.Icc X (2 * X), (repCount X N : ℝ) ^ 2
      = ∑ h ∈ Finset.Icc (-(X : ℤ)) (X : ℤ), (diffCount X h : ℝ) ^ 2 := by
  classical
  have hsum : ∑ N ∈ Finset.Icc X (2 * X), (repCount X N : ℝ) ^ 2
      = ((sumQuad (dyadicPrimeWindow X)).card : ℝ) := by
    have h := sum_sq_card_filter (R := ℝ)
      (s := dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X) (t := Finset.Icc X (2 * X))
      (f := fun z => z.1 + z.2) (dyadicPrimeWindow_sum_mem X)
    simpa [repCount, sumQuad] using h
  have hdiff : ∑ h ∈ Finset.Icc (-(X : ℤ)) (X : ℤ), (diffCount X h : ℝ) ^ 2
      = ((diffQuad (dyadicPrimeWindow X)).card : ℝ) := by
    have h := sum_sq_card_filter (R := ℝ)
      (s := dyadicPrimeWindow X ×ˢ dyadicPrimeWindow X) (t := Finset.Icc (-(X : ℤ)) (X : ℤ))
      (f := fun z => (z.1 : ℤ) - z.2) (dyadicPrimeWindow_diff_mem X)
    simpa [diffCount, diffQuad] using h
  rw [hsum, hdiff, card_sumQuad_eq_card_diffQuad]

/-- **Cauchy–Schwarz 判据**：总质量与二阶矩给出“表示数不低于阈值”的个数下界。 -/
theorem card_rich_ge_of_moments {S : Finset ℕ} {r : ℕ → ℝ} {T Q t : ℝ}
    (hr : ∀ N, 0 ≤ r N)
    (hT : T ≤ ∑ N ∈ S, r N)
    (hQ : ∑ N ∈ S, (r N) ^ 2 ≤ Q)
    (hQpos : 0 < Q)
    (ht0 : 0 ≤ t)
    (hcard : 2 * t * ((S.card : ℝ)) ≤ T) :
    T ^ 2 / (4 * Q) ≤ (((S.filter (fun N => t ≤ r N)).card : ℝ)) := by
  classical
  set G := S.filter (fun N => t ≤ r N) with hG
  have hGsub : G ⊆ S := Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hGsub (f := r)
  have hsmall : ∑ N ∈ S \ G, r N ≤ t * ((S.card : ℝ)) := by
    have hbound : ∀ N ∈ S \ G, r N ≤ t := by
      intro N hN
      rw [Finset.mem_sdiff] at hN
      obtain ⟨hNS, hNG⟩ := hN
      have hlt : ¬ t ≤ r N := by
        intro hge
        exact hNG (by
          rw [hG]
          exact Finset.mem_filter.mpr ⟨hNS, hge⟩)
      exact le_of_lt (lt_of_not_ge hlt)
    calc ∑ N ∈ S \ G, r N ≤ ∑ N ∈ S \ G, t := Finset.sum_le_sum hbound
      _ = t * (((S \ G).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ t * ((S.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ ht0
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
  have hGS : T / 2 ≤ ∑ N ∈ G, r N := by
    have h2 : t * ((S.card : ℝ)) ≤ T / 2 := by linarith
    linarith [hT, hsplit, hsmall, h2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := G) (f := r) (g := fun _ => (1 : ℝ))
  have hcs' : (∑ N ∈ G, r N) ^ 2 ≤ (∑ N ∈ G, (r N) ^ 2) * ((G.card : ℝ)) := by
    simpa using hcs
  have hGQ : ∑ N ∈ G, (r N) ^ 2 ≤ Q := by
    refine le_trans ?_ hQ
    apply Finset.sum_le_sum_of_subset_of_nonneg hGsub
    intro N _ _
    exact sq_nonneg (r N)
  have hT0 : 0 ≤ T := by
    have hScard : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hcard, ht0, hScard]
  have hG0 : 0 ≤ ∑ N ∈ G, r N := Finset.sum_nonneg (fun N _ => hr N)
  have hmain : (T / 2) ^ 2 ≤ ((G.card : ℝ)) * Q := by
    calc (T / 2) ^ 2 ≤ (∑ N ∈ G, r N) ^ 2 := by nlinarith [hGS, hT0, hG0]
      _ ≤ (∑ N ∈ G, (r N) ^ 2) * ((G.card : ℝ)) := hcs'
      _ ≤ Q * ((G.card : ℝ)) := by nlinarith [hGQ, Nat.cast_nonneg (α := ℝ) G.card]
      _ = ((G.card : ℝ)) * Q := by ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Q)]
  nlinarith [hmain]

/-- **条件性正比例结论**：若素数窗口至少有 `m` 个素数，且差对二阶矩
`∑_h D_X(h)^2` 不超过 `Q`，则至少 `m^4/(4Q)` 个 `N ∈ [X, 2X]` 满足
`r_X(N) ≥ m^2/(2(X+1))`。 -/
theorem positive_proportion_of_moments (X : ℕ) (hX : 1 ≤ X) {m Q : ℝ}
    (hm : 0 < m) (hQ : 0 < Q)
    (hsupply : m ≤ ((dyadicPrimeWindow X).card : ℝ))
    (hmoment : ∑ h ∈ Finset.Icc (-(X : ℤ)) (X : ℤ), (diffCount X h : ℝ) ^ 2 ≤ Q) :
    m ^ 4 / (4 * Q) ≤
      (((Finset.Icc X (2 * X)).filter
        (fun N => m ^ 2 / (2 * ((X : ℝ) + 1)) ≤ (repCount X N : ℝ))).card : ℝ) := by
  classical
  set S := Finset.Icc X (2 * X) with hS
  set t : ℝ := m ^ 2 / (2 * ((X : ℝ) + 1)) with ht
  have hScard : (S.card : ℝ) = (X : ℝ) + 1 := by
    rw [hS, Nat.card_Icc]
    have h : 2 * X + 1 - X = X + 1 := by omega
    rw [h]
    push_cast
    ring
  have htotal : m ^ 2 ≤ ∑ N ∈ S, (repCount X N : ℝ) := by
    rw [hS, sum_repCount_eq X]
    have h0 : (0 : ℝ) ≤ ((dyadicPrimeWindow X).card : ℝ) := Nat.cast_nonneg _
    nlinarith [hsupply, hm, h0]
  have hmoment' : ∑ N ∈ S, (repCount X N : ℝ) ^ 2 ≤ Q := by
    rw [hS, repCount_moment_eq X]
    exact hmoment
  have hcard : 2 * t * ((S.card : ℝ)) ≤ m ^ 2 := by
    rw [ht, hScard]
    have hX1 : ((X : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    norm_num
  have hmain := card_rich_ge_of_moments (S := S) (r := fun N => (repCount X N : ℝ))
    (T := m ^ 2) (Q := Q) (t := t)
    (fun N => by positivity) htotal hmoment' hQ (by rw [ht]; positivity) hcard
  have hsq : (m ^ 2) ^ 2 = m ^ 4 := by ring
  rw [hsq] at hmain
  simpa [ht] using hmain

end FormalDerivativeParity

