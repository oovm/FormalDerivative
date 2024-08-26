import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import FormalDerivativeParity.Problems.PowerRecovery
import Mathlib.Tactic

/-!
# 精确的幂恢复判据：候选根理想、主性与单位

对 Dedekind 整环 `A`、非零元素 `a` 与正整数 `k`，本模块给出把“`a` 是 `k` 次幂”
拆成三步的精确判据：

1. **全部赋值**：若每个高度一素理想 `v` 在 `(a)` 中的重数都被 `k` 整除，
   就构造候选根理想
   `J = ∏ᶠ v, v ^ (v(a) / k)`；
   由理想分解定理可证 `J ^ k = (a)`，并且 `J` 是唯一的 `k` 次根理想。
2. **主性（类群障碍）**：`J` 是否为主理想 `(b)`。若不然，`a` 不可能是 `k` 次幂。
3. **单位障碍**：若 `J = (b)`，写 `a = u · b ^ k`；`a` 是 `k` 次幂
   当且仅当单位 `u` 本身是（`A` 中的）`k` 次幂。

主定理 `isKthPower_iff_rootIdeal_principal` 把这三步合成一个充要条件；
`not_isKthPower_of_rootIdeal_not_principal` 是类群障碍的直接推论。

两个具体障碍：

- `ℤ[√-5]` 中 `(2) = 𝔭 ^ 2`，其中 `𝔭 = (2, 1 + √-5)`；`𝔭` 不是主理想，
  而 `2` 也不是平方。这展示“每个素理想重数都是偶数”不足以保证全局幂。
- `ℤ` 中 `-1` 是单位，全部重数为零，候选根理想为 `(1)`，但 `-1` 不是平方。
  这展示第二步不可省略。两个障碍分别落在类群与单位上。

本模块不声称 `ℤ[√-5]` 的 `IsDedekindDomain` 实例；该例只把
`(2) = 𝔭 ^ 2`、`𝔭` 非主、`2` 非平方三者作为显式理想/元素计算形式化。
-/

namespace FormalDerivativeParity

open IsDedekindDomain Function
open scoped BigOperators

section DedekindCriterion

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- 非零元素生成的非零主理想。 -/
theorem span_singleton_ne_bot {a : A} (ha : a ≠ 0) : Ideal.span {a} ≠ ⊥ := by
  simpa using (Ideal.span_singleton_eq_bot (α := A) (x := a)).not.mpr ha

/-- 由全部局部重数构造的候选 `k` 次根理想。 -/
noncomputable def rootIdeal (a : A) (k : ℕ) : Ideal A :=
  ∏ᶠ v : HeightOneSpectrum A,
    v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) / k)

/-- 当全部重数都被 `k` 整除时，候选根理想的 `k` 次幂恰为 `(a)`。 -/
theorem rootIdeal_pow {a : A} (ha : a ≠ 0) {k : ℕ}
    (hdiv : ∀ v : HeightOneSpectrum A,
      k ∣ multiplicity v.asIdeal (Ideal.span {a})) :
    rootIdeal a k ^ k = Ideal.span {a} := by
  classical
  have hI : Ideal.span {a} ≠ ⊥ := span_singleton_ne_bot ha
  set S : Finset (HeightOneSpectrum A) := (Ideal.finite_factors hI).toFinset with hS
  have hmemS : ∀ v : HeightOneSpectrum A, v.asIdeal ∣ Ideal.span {a} → v ∈ S := by
    intro v hv
    rw [hS]
    exact (Ideal.finite_factors hI).mem_toFinset.mpr hv
  have hsupp : mulSupport (fun v : HeightOneSpectrum A =>
      v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) / k)) ⊆ ↑S := by
    intro v hv
    have he : multiplicity v.asIdeal (Ideal.span {a}) ≠ 0 := by
      intro h0
      apply hv
      simp [h0]
    exact hmemS v (dvd_of_multiplicity_pos (Nat.pos_of_ne_zero he))
  have hsupp' : mulSupport (fun v : HeightOneSpectrum A =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a})) ⊆ ↑S := by
    intro v hv
    have he : multiplicity v.asIdeal (Ideal.span {a}) ≠ 0 := by
      intro h0
      apply hv
      simp [h0]
    exact hmemS v (dvd_of_multiplicity_pos (Nat.pos_of_ne_zero he))
  have hroot_eq : rootIdeal a k
      = ∏ v ∈ S, v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) / k) := by
    unfold rootIdeal
    exact finprod_eq_finsetProd_of_mulSupport_subset _ hsupp
  rw [hroot_eq, ← Finset.prod_pow]
  trans ∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a})
  · apply Finset.prod_congr rfl
    intro v _
    rw [← pow_mul, Nat.div_mul_cancel (hdiv v)]
  · rw [← finprod_eq_finsetProd_of_mulSupport_subset
      (f := fun v : HeightOneSpectrum A =>
        v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a})) (s := S) hsupp']
    exact Ideal.finprod_heightOneSpectrum_pow_multiplicity hI

/-- 非零理想的 `k` 次根唯一：若 `J ^ k = K ^ k`，则 `J = K`。 -/
theorem eq_of_pow_eq_pow {J K : Ideal A} (hJ : J ≠ ⊥) (hK : K ≠ ⊥)
    {k : ℕ} (hk : 0 < k) (h : J ^ k = K ^ k) : J = K := by
  have hmul : ∀ v : HeightOneSpectrum A,
      multiplicity v.asIdeal J = multiplicity v.asIdeal K := by
    intro v
    have hp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    have h1 : multiplicity v.asIdeal (J ^ k) = k * multiplicity v.asIdeal J :=
      multiplicity_pow hp
    have h2 : multiplicity v.asIdeal (K ^ k) = k * multiplicity v.asIdeal K :=
      multiplicity_pow hp
    have h3 : multiplicity v.asIdeal (J ^ k) = multiplicity v.asIdeal (K ^ k) := by rw [h]
    rw [h1, h2] at h3
    exact Nat.eq_of_mul_eq_mul_left hk h3
  calc J = ∏ᶠ v : HeightOneSpectrum A, v.asIdeal ^ multiplicity v.asIdeal J :=
        (Ideal.finprod_heightOneSpectrum_pow_multiplicity hJ).symm
    _ = ∏ᶠ v : HeightOneSpectrum A, v.asIdeal ^ multiplicity v.asIdeal K := by
        apply finprod_congr
        intro v
        rw [hmul v]
    _ = K := Ideal.finprod_heightOneSpectrum_pow_multiplicity hK

/-- 在全部重数被 `k` 整除的前提下，候选根理想是唯一的 `k` 次根理想。 -/
theorem rootIdeal_unique {a : A} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k)
    (hdiv : ∀ v : HeightOneSpectrum A,
      k ∣ multiplicity v.asIdeal (Ideal.span {a}))
    {J : Ideal A} (hJ : J ^ k = Ideal.span {a}) : J = rootIdeal a k := by
  have hI : Ideal.span {a} ≠ ⊥ := span_singleton_ne_bot ha
  have hroot : rootIdeal a k ^ k = Ideal.span {a} := rootIdeal_pow ha hdiv
  have hzero : (⊥ : Ideal A) ^ k = ⊥ := by
    simpa using zero_pow (M₀ := Ideal A) hk.ne'
  have hJne : J ≠ ⊥ := by
    rintro rfl
    rw [hzero] at hJ
    exact hI hJ.symm
  have hrootne : rootIdeal a k ≠ ⊥ := by
    intro h0
    rw [h0, hzero] at hroot
    exact hI hroot.symm
  exact eq_of_pow_eq_pow hJne hrootne hk (by rw [hJ, hroot])

/-- **精确幂恢复判据**：在 Dedekind 整环中，非零元 `a` 是 `k` 次幂当且仅当
其候选根理想主，且剩余单位是 `k` 次幂。 -/
theorem isKthPower_iff_rootIdeal_principal {a : A} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k)
    (hdiv : ∀ v : HeightOneSpectrum A,
      k ∣ multiplicity v.asIdeal (Ideal.span {a})) :
    (∃ c : A, a = c ^ k) ↔
      ∃ b u v : A, rootIdeal a k = Ideal.span {b} ∧ IsUnit u ∧ u = v ^ k ∧
        a = u * b ^ k := by
  constructor
  · rintro ⟨c, rfl⟩
    have hck : c ≠ 0 := by
      rintro rfl
      rw [zero_pow hk.ne'] at ha
      exact ha rfl
    have hspan : (Ideal.span {c}) ^ k = Ideal.span {c ^ k} := by
      rw [Ideal.span_singleton_pow]
    have hroot : rootIdeal (c ^ k) k = Ideal.span {c} := by
      symm
      exact rootIdeal_unique (a := c ^ k) (pow_ne_zero k hck) hk hdiv hspan
    exact ⟨c, 1, 1, hroot, isUnit_one, (one_pow k).symm, by rw [one_mul]⟩
  · rintro ⟨b, u, v, hroot, _hu, huv, hau⟩
    refine ⟨v * b, ?_⟩
    rw [mul_pow, ← huv, ← hau]

/-- 类群障碍：候选根理想不为一元生成，则 `a` 不是 `k` 次幂。 -/
theorem not_isKthPower_of_rootIdeal_not_principal {a : A} (ha : a ≠ 0) {k : ℕ}
    (hk : 0 < k) (hdiv : ∀ v : HeightOneSpectrum A,
      k ∣ multiplicity v.asIdeal (Ideal.span {a}))
    (hnot : ¬ ∃ b, rootIdeal a k = Ideal.span {b}) :
    ¬ ∃ c : A, a = c ^ k := by
  intro h
  obtain ⟨b, _, _, hroot, _, _, _⟩ :=
    (isKthPower_iff_rootIdeal_principal ha hk hdiv).mp h
  exact hnot ⟨b, hroot⟩

end DedekindCriterion

section UnitObstruction

/-- 单位障碍的整数原型：`-1` 是单位，因此全部素重数为零、候选根理想为 `(1)`，
但 `-1` 不是平方。 -/
theorem int_unit_obstruction :
    IsUnit (-1 : ℤ) ∧ ¬ ∃ c : ℤ, (-1 : ℤ) = c ^ 2 := by
  refine ⟨isUnit_iff_exists_inv.mpr ⟨-1, by norm_num⟩, ?_⟩
  rintro ⟨c, hc⟩
  nlinarith [sq_nonneg c]

end UnitObstruction

section ZsqrtNegFive

/-- `ℤ[√-5]`。 -/
abbrev ZsqrtNegFive : Type := ℤ√(-5)

instance : NoZeroDivisors ZsqrtNegFive := ⟨fun {a b} h => by
  have hnorm : a.norm * b.norm = 0 := by
    rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
  rcases Int.mul_eq_zero.mp hnorm with ha | hb
  · left
    exact (Zsqrtd.norm_eq_zero_iff (by norm_num : (-5 : ℤ) < 0) a).mp ha
  · right
    exact (Zsqrtd.norm_eq_zero_iff (by norm_num : (-5 : ℤ) < 0) b).mp hb⟩

instance : IsDomain ZsqrtNegFive := NoZeroDivisors.to_isDomain ZsqrtNegFive

/-- `1 + √-5`。 -/
def sqrtNegFiveAlpha : ZsqrtNegFive := 1 + Zsqrtd.sqrtd

/-- 类群障碍的原型理想 `𝔭 = (2, 1 + √-5)`。 -/
def classObstructionIdeal : Ideal ZsqrtNegFive :=
  Ideal.span {(2 : ZsqrtNegFive), sqrtNegFiveAlpha}

theorem sqrtNegFiveAlpha_sq :
    sqrtNegFiveAlpha ^ 2 = 2 * sqrtNegFiveAlpha - 6 := by
  have hs : (Zsqrtd.sqrtd : ZsqrtNegFive) * Zsqrtd.sqrtd = (-5 : ZsqrtNegFive) := by
    simpa using (Zsqrtd.dmuld (d := (-5 : ℤ)))
  calc (sqrtNegFiveAlpha : ZsqrtNegFive) ^ 2 = 1 + 2 * Zsqrtd.sqrtd + Zsqrtd.sqrtd * Zsqrtd.sqrtd := by
        rw [sqrtNegFiveAlpha]; ring
    _ = 1 + 2 * Zsqrtd.sqrtd + (-5) := by rw [hs]
    _ = 2 * sqrtNegFiveAlpha - 6 := by rw [sqrtNegFiveAlpha]; ring

/-- `2` 属于 `𝔭 ^ 2`。 -/
theorem two_mem_classObstructionIdeal_sq : (2 : ZsqrtNegFive) ∈
    classObstructionIdeal * classObstructionIdeal := by
  rw [classObstructionIdeal, Ideal.span_pair_mul_span_pair]
  have h4 : (2 * 2 : ZsqrtNegFive) ∈
      Ideal.span ({2 * 2, 2 * sqrtNegFiveAlpha, sqrtNegFiveAlpha * 2,
        sqrtNegFiveAlpha * sqrtNegFiveAlpha} : Set ZsqrtNegFive) :=
    Ideal.subset_span (by simp)
  have h2a : (2 * sqrtNegFiveAlpha : ZsqrtNegFive) ∈
      Ideal.span ({2 * 2, 2 * sqrtNegFiveAlpha, sqrtNegFiveAlpha * 2,
        sqrtNegFiveAlpha * sqrtNegFiveAlpha} : Set ZsqrtNegFive) :=
    Ideal.subset_span (by simp)
  have haa : (sqrtNegFiveAlpha * sqrtNegFiveAlpha : ZsqrtNegFive) ∈
      Ideal.span ({2 * 2, 2 * sqrtNegFiveAlpha, sqrtNegFiveAlpha * 2,
        sqrtNegFiveAlpha * sqrtNegFiveAlpha} : Set ZsqrtNegFive) :=
    Ideal.subset_span (by simp)
  have h : (2 : ZsqrtNegFive) =
      2 * sqrtNegFiveAlpha - sqrtNegFiveAlpha * sqrtNegFiveAlpha - 2 * 2 := by
    rw [← pow_two, sqrtNegFiveAlpha_sq]
    ring
  rw [h]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ h2a haa) h4

/-- `𝔭 ^ 2 ⊆ (2)`。 -/
theorem classObstructionIdeal_sq_le :
    classObstructionIdeal * classObstructionIdeal ≤
      Ideal.span {(2 : ZsqrtNegFive)} := by
  rw [classObstructionIdeal, Ideal.span_pair_mul_span_pair, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Ideal.mem_span_singleton.mpr ⟨2, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨sqrtNegFiveAlpha, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨sqrtNegFiveAlpha, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨sqrtNegFiveAlpha - 3,
      by rw [← pow_two, sqrtNegFiveAlpha_sq]; ring⟩

/-- **(2) = 𝔭 ^ 2**：`2` 的理想分解只有偶重数。 -/
theorem classObstructionIdeal_sq :
    classObstructionIdeal * classObstructionIdeal =
      Ideal.span {(2 : ZsqrtNegFive)} := by
  apply le_antisymm classObstructionIdeal_sq_le
  rw [Ideal.span_le]
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  exact two_mem_classObstructionIdeal_sq

/-- `𝔭` 不是主理想：若 `𝔭 = (b)`，则 `(b ^ 2) = (2)`，取范数得
`N(b) ^ 2 = 4`，故 `N(b) = 2`，与 `x ^ 2 + 5 y ^ 2 = 2` 无整数解矛盾。 -/
theorem classObstructionIdeal_not_principal :
    ¬ ∃ b : ZsqrtNegFive, classObstructionIdeal = Ideal.span {b} := by
  rintro ⟨b, hb⟩
  have hb2 : Ideal.span {b ^ 2} = Ideal.span {(2 : ZsqrtNegFive)} := by
    calc Ideal.span {b ^ 2} = (Ideal.span {b}) ^ 2 := by rw [Ideal.span_singleton_pow]
      _ = classObstructionIdeal ^ 2 := by rw [hb]
      _ = classObstructionIdeal * classObstructionIdeal := by ring
      _ = Ideal.span {2} := classObstructionIdeal_sq
  have hassoc : Associated (b ^ 2) (2 : ZsqrtNegFive) :=
    Ideal.span_singleton_eq_span_singleton.mp hb2
  obtain ⟨u, hu⟩ := hassoc
  have hnormu : (u : ZsqrtNegFive).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-5 : ℤ) ≤ 0) (u : ZsqrtNegFive)).mpr u.isUnit
  have hsqnorm : (b ^ 2).norm = 4 := by
    have h1 : (b ^ 2).norm * (u : ZsqrtNegFive).norm = (2 : ZsqrtNegFive).norm := by
      rw [← Zsqrtd.norm_mul, hu]
    rw [hnormu, mul_one] at h1
    simpa [Zsqrtd.norm] using h1
  have hnorm : b.norm ^ 2 = 4 := by
    rw [pow_two, Zsqrtd.norm_mul] at hsqnorm
    calc b.norm ^ 2 = b.norm * b.norm := by ring
      _ = 4 := hsqnorm
  have hnonneg : 0 ≤ b.norm := Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) b
  have hb2norm : b.norm = 2 := by nlinarith
  have hparts : b.re * b.re + 5 * b.im * b.im = 2 := by
    simpa [Zsqrtd.norm] using hb2norm
  exact no_norm_two b.re b.im (by nlinarith)

/-- **类群障碍的结论**：尽管 `(2) = 𝔭 ^ 2` 的素重数全为偶数，`2` 不是平方。 -/
theorem two_not_square_in_ZsqrtNegFive :
    ¬ ∃ c : ZsqrtNegFive, (2 : ZsqrtNegFive) = c ^ 2 := by
  rintro ⟨c, hc⟩
  have hsqnorm : (c ^ 2).norm = 4 := by
    rw [← hc]
    simp [Zsqrtd.norm]
  have hnorm : c.norm ^ 2 = 4 := by
    rw [pow_two, Zsqrtd.norm_mul] at hsqnorm
    calc c.norm ^ 2 = c.norm * c.norm := by ring
      _ = 4 := hsqnorm
  have hnonneg : 0 ≤ c.norm := Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) c
  have hc2norm : c.norm = 2 := by nlinarith
  have hparts : c.re * c.re + 5 * c.im * c.im = 2 := by
    simpa [Zsqrtd.norm] using hc2norm
  exact no_norm_two c.re c.im (by nlinarith)

end ZsqrtNegFive

end FormalDerivativeParity
