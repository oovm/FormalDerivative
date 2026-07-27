/-
Copyright (c) 2026 Goldbach formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalDerivativeParity.Problems.F3WindowPairIdentity

/-!
# 固定次数首一不可约多项式的初等下界

对 $d>0$，令 $I_d$ 为 $\mathbb F_3[T]$ 中 $d$ 次首一不可约式的个数。
用 $\mathbb F_{3^d}$ 中元素的最小多项式覆盖全部元素，得到
$$3^d \le dI_d+(\lfloor d/2\rfloor+1)3^{\lfloor d/2\rfloor}.$$
次数小于 $d$ 的元素，其最小多项式次数是 $d$ 的真因子，故至多 $d/2$。
每个 $e$ 次不可约式至多有 $e$ 个根，而 $eI_e\le3^e$。

这是计数下界，不是 Dirichlet 特征和的 Weil 界。
-/

noncomputable section

namespace GoldbachWindow

open Polynomial

/-- 全部 $d$ 次首一不可约多项式（作为多项式而非子类型）。 -/
def irredPolysOfDegree (d : ℕ) : Finset (ZMod 3)[X] :=
  (irredMonicDegreeFinset d).image Subtype.val

theorem monic_of_mem_irredPolysOfDegree {d : ℕ} {p : (ZMod 3)[X]}
    (hp : p ∈ irredPolysOfDegree d) : p.Monic := by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact q.2.1

/-- 一个多项式在扩张 $E$ 中的根集。 -/
def polyRootFinset (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    (p : (ZMod 3)[X]) : Finset E :=
  (p.rootSet E).toFinset

theorem card_polyRootFinset_le (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    (p : (ZMod 3)[X]) : (polyRootFinset E p).card ≤ p.natDegree := by
  have h := p.ncard_rootSet_le E
  rw [Set.ncard_eq_toFinset_card'] at h
  exact h

/-- 一组多项式的根集之并。 -/
def rootUnion (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    (S : Finset (ZMod 3)[X]) : Finset E := by
  classical
  exact S.biUnion (polyRootFinset E)

theorem mem_rootUnion (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    {S : Finset (ZMod 3)[X]} {x : E} (hmonic : ∀ p ∈ S, p.Monic) :
    x ∈ rootUnion E S ↔ ∃ p ∈ S, aeval x p = 0 := by
  classical
  change x ∈ S.biUnion (polyRootFinset E) ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    have hx' : x ∈ p.rootSet E := Set.mem_toFinset.mp hx
    exact ⟨p, hp, aeval_eq_zero_of_mem_rootSet hx'⟩
  · rintro ⟨p, hp, hx⟩
    have hx' : x ∈ p.rootSet E := (hmonic p hp).mem_rootSet.mpr hx
    exact ⟨p, hp, Set.mem_toFinset.mpr hx'⟩

theorem card_rootUnion_le (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    (S : Finset (ZMod 3)[X]) :
    (rootUnion E S).card ≤ ∑ p ∈ S, p.natDegree := by
  classical
  change (S.biUnion (polyRootFinset E)).card ≤ _
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ =>
    card_polyRootFinset_le E p)

/-- $d$ 次不可约式的根集之并的基数至多 $dI_d$。 -/
theorem card_rootUnion_irredPolysOfDegree_le (E : Type*)
    [Field E] [Algebra (ZMod 3) E] [Fintype E] (d : ℕ) :
    (rootUnion E (irredPolysOfDegree d)).card ≤
      d * (irredMonicDegreeFinset d).card := by
  classical
  refine (card_rootUnion_le E _).trans ?_
  rw [irredPolysOfDegree, Finset.sum_image]
  · rw [Finset.sum_congr rfl (fun p _ => p.2.2), Finset.sum_const,
      nsmul_eq_mul]
    exact (Nat.mul_comm _ _).le
  · intro p _ q _ hpq
    exact Subtype.ext hpq

/-- 次数至多 $D$ 的所有不可约式的根集之并。 -/
def smallRootUnion (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    (D : ℕ) : Finset E := by
  classical
  exact (Finset.range (D + 1)).biUnion fun e => rootUnion E (irredPolysOfDegree e)

theorem card_smallRootUnion_le (E : Type*)
    [Field E] [Algebra (ZMod 3) E] [Fintype E] (D : ℕ) :
    (smallRootUnion E D).card ≤ (D + 1) * 3 ^ D := by
  classical
  change ((Finset.range (D + 1)).biUnion
    (fun e => rootUnion E (irredPolysOfDegree e))).card ≤ _
  calc
    _ ≤ ∑ e ∈ Finset.range (D + 1), (rootUnion E (irredPolysOfDegree e)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ e ∈ Finset.range (D + 1), 3 ^ e := by
      apply Finset.sum_le_sum
      intro e _
      refine (card_rootUnion_irredPolysOfDegree_le E e).trans ?_
      have h := FormalDerivativeParity.irredCount_mul_le e
      rw [card_irredMonicDegreeFinset_eq_irredCount]
      simpa [Nat.mul_comm] using h
    _ ≤ ∑ _e ∈ Finset.range (D + 1), 3 ^ D := by
      apply Finset.sum_le_sum
      intro e he
      exact Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))
    _ = (D + 1) * 3 ^ D := by simp

/-- 真因子次数估计：若 $e\mid d$、$e\ne d$、$d>0$，则 $2e\le d$。 -/
theorem two_mul_le_of_proper_dvd {e d : ℕ} (hd : 0 < d)
    (hed : e ∣ d) (hene : e ≠ d) : 2 * e ≤ d := by
  obtain ⟨k, hk⟩ := hed
  have hdEq : d = e * k := hk
  have he : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, zero_mul] at hdEq
    omega
  have hkpos : 0 < k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    rw [hkzero, mul_zero] at hdEq
    omega
  have hk2 : 2 ≤ k := by
    by_contra hk'
    have hk1 : k < 2 := by omega
    have hkone : k = 1 := by omega
    rw [hkone, mul_one] at hdEq
    exact hene hdEq.symm
  calc 2 * e = e * 2 := by ring
    _ ≤ e * k := Nat.mul_le_mul_left e hk2
    _ = d := hdEq.symm

/-- **元素覆盖不等式**：在 $d$ 次有限域扩张 $E$ 中，
$$3^d\le dI_d+(\lfloor d/2\rfloor+1)3^{\lfloor d/2\rfloor}.$$ -/
theorem card_extension_le_irred_count_bounds (d : ℕ) (hd : 0 < d)
    (E : Type*) [Field E] [Algebra (ZMod 3) E] [Fintype E]
    [FiniteDimensional (ZMod 3) E]
    (hfinrank : Module.finrank (ZMod 3) E = d) :
    3 ^ d ≤ d * (irredMonicDegreeFinset d).card +
      (d / 2 + 1) * 3 ^ (d / 2) := by
  classical
  have : NeZero d := ⟨by omega⟩
  let hint : ∀ α : E, IsIntegral (ZMod 3) α := fun α =>
    IsIntegral.of_finite (ZMod 3) α
  have hcover : (Finset.univ : Finset E) ⊆
      rootUnion E (irredPolysOfDegree d) ∪ smallRootUnion E (d / 2) := by
    intro α _
    let e := (minpoly (ZMod 3) α).natDegree
    have heint : IsIntegral (ZMod 3) α := hint α
    have hedvd : e ∣ d := by
      rw [← hfinrank]
      exact minpoly.degree_dvd heint
    by_cases hed : e = d
    · apply Finset.mem_union_left
      rw [mem_rootUnion E (fun p hp => monic_of_mem_irredPolysOfDegree hp)]
      have hmono : (minpoly (ZMod 3) α).Monic := minpoly.monic heint
      have hirr : Irreducible (minpoly (ZMod 3) α) := minpoly.irreducible heint
      refine ⟨minpoly (ZMod 3) α, ?_, minpoly.aeval (ZMod 3) α⟩
      rw [irredPolysOfDegree, Finset.mem_image]
      refine ⟨⟨minpoly (ZMod 3) α, hmono, hed⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hirr⟩
    · apply Finset.mem_union_right
      have hproper : 2 * e ≤ d := two_mul_le_of_proper_dvd hd hedvd hed
      have hehalf : e ≤ d / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        simpa [Nat.mul_comm] using hproper
      have herange : e ∈ Finset.range (d / 2 + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hehalf)
      rw [smallRootUnion, Finset.mem_biUnion]
      refine ⟨e, herange, ?_⟩
      rw [mem_rootUnion E (fun p hp => monic_of_mem_irredPolysOfDegree hp)]
      have hmono : (minpoly (ZMod 3) α).Monic := minpoly.monic heint
      have hirr : Irreducible (minpoly (ZMod 3) α) := minpoly.irreducible heint
      refine ⟨minpoly (ZMod 3) α, ?_, minpoly.aeval (ZMod 3) α⟩
      rw [irredPolysOfDegree, Finset.mem_image]
      refine ⟨⟨minpoly (ZMod 3) α, hmono, rfl⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hirr⟩
  have hcardE : Fintype.card E = 3 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, hfinrank]
  have hhigh := card_rootUnion_irredPolysOfDegree_le E d
  have hsmall := card_smallRootUnion_le E (d / 2)
  have hunion := Finset.card_union_le
    (rootUnion E (irredPolysOfDegree d)) (smallRootUnion E (d / 2))
  have hle := Finset.card_le_card hcover
  rw [Finset.card_univ, hcardE] at hle
  omega

/-- 在标准扩张 $\mathbb F_{3^d}$ 中的显式计数不等式。 -/
theorem irredCount_lower_explicit (d : ℕ) (hd : 0 < d) :
    3 ^ d ≤ d * (irredMonicDegreeFinset d).card +
      (d / 2 + 1) * 3 ^ (d / 2) := by
  have : NeZero d := ⟨by omega⟩
  let E := FiniteField.Extension (ZMod 3) 3 d
  let _ : Algebra (ZMod 3) E := FiniteField.instAlgebraExtension (ZMod 3) 3 d
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank (ZMod 3) E = d :=
    FiniteField.finrank_extension (ZMod 3) 3 d
  exact card_extension_le_irred_count_bounds d hd E hfin

/-- 计数下界的实数形式。 -/
theorem irredCount_lower_real (d : ℕ) (hd : 0 < d) :
    ((3 ^ d : ℝ) - ((d / 2 + 1) * 3 ^ (d / 2) : ℕ)) / (d : ℝ) ≤
      ((irredMonicDegreeFinset d).card : ℝ) := by
  have hnat := irredCount_lower_explicit d hd
  have hreal : (3 ^ d : ℝ) ≤
      (d : ℝ) * ((irredMonicDegreeFinset d).card : ℝ) +
        ((d / 2 + 1) * 3 ^ (d / 2) : ℕ) := by
    exact_mod_cast hnat
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  nlinarith

/-- 低次误差至多一半时，$I_d\ge 3^d/(2d)$。 -/
theorem irredCount_lower_half_of_error_le_half (d : ℕ) (hd : 0 < d)
    (herr : 2 * ((d / 2 + 1) * 3 ^ (d / 2)) ≤ 3 ^ d) :
    (3 ^ d : ℝ) / (2 * (d : ℝ)) ≤
      ((irredMonicDegreeFinset d).card : ℝ) := by
  have hlow := irredCount_lower_real d hd
  have herrNat : 2 * ((d / 2 + 1) * 3 ^ (d / 2)) ≤ 3 ^ d := herr
  have herrR : (((d / 2 + 1) * 3 ^ (d / 2) : ℕ) : ℝ) ≤ (3 ^ d : ℝ) / 2 := by
    have h : (2 : ℝ) * (((d / 2 + 1) * 3 ^ (d / 2) : ℕ) : ℝ) ≤ (3 ^ d : ℝ) := by
      exact_mod_cast herrNat
    linarith
  have hreal : (3 ^ d : ℝ) ≤
      (d : ℝ) * ((irredMonicDegreeFinset d).card : ℝ) +
        (((d / 2 + 1) * 3 ^ (d / 2) : ℕ) : ℝ) := by
    have hnat := irredCount_lower_explicit d hd
    exact_mod_cast hnat
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private theorem linear_le_three_pow_succ (k : ℕ) :
    2 * (k + 1) ≤ 3 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        2 * (k + 1 + 1) ≤ 3 * (2 * (k + 1)) := by omega
        _ ≤ 3 * 3 ^ (k + 1) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1 + 1) := by ring

private theorem linear_le_three_pow_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    2 * (k + 1) ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc
        2 * (k + 1 + 1) ≤ 3 * (2 * (k + 1)) := by omega
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1) := by ring

/-- $d\ge3$ 时，低次误差不超过 $3^d/2$。 -/
theorem irredCount_error_le_half_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    2 * ((d / 2 + 1) * 3 ^ (d / 2)) ≤ 3 ^ d := by
  have hlin : 2 * (d / 2 + 1) ≤ 3 ^ ((d + 1) / 2) := by
    by_cases hodd : d % 2 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
      have hd1 : (2 * k + 1) / 2 = k := by omega
      have hd2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hd1, hd2]
      exact linear_le_three_pow_succ k
    · have heven : d % 2 = 0 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      have hk : 2 ≤ k := by omega
      have hd1 : (2 * k) / 2 = k := by omega
      have hd2 : (2 * k + 1) / 2 = k := by omega
      rw [hd1, hd2]
      exact linear_le_three_pow_of_two_le hk
  have hexp : (d + 1) / 2 + d / 2 = d := by omega
  calc
    2 * ((d / 2 + 1) * 3 ^ (d / 2)) =
        (2 * (d / 2 + 1)) * 3 ^ (d / 2) := by ring
    _ ≤ 3 ^ ((d + 1) / 2) * 3 ^ (d / 2) :=
      Nat.mul_le_mul_right _ hlin
    _ = 3 ^ d := by rw [← pow_add, hexp]

/-- $d\ge3$ 时统一的渐近型下界 $I_d\ge3^d/(2d)$。 -/
theorem irredCount_lower_half_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    (3 ^ d : ℝ) / (2 * (d : ℝ)) ≤
      ((irredMonicDegreeFinset d).card : ℝ) :=
  irredCount_lower_half_of_error_le_half d (by omega)
    (irredCount_error_le_half_of_three_le hd)

/-- 代入 $I_d\ge3^d/(2d)$ 后的显式预算上界。 -/
theorem missingCharBudget_le_four_dsq_phi_Bsq_div
    (r d : ℕ) (B : ℝ) (hd : 3 ≤ d) :
    missingCharBudget r d B ≤
      4 * (((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
        (Fintype.card (windowRing r)ˣ : ℝ)) * (d : ℝ) ^ 2 * B ^ 2 /
          (3 ^ (2 * d) : ℝ) := by
  have hlow := irredCount_lower_half_of_three_le hd
  have hLpos : 0 < (3 ^ d : ℝ) / (2 * (d : ℝ)) := by positivity
  have hbudget := missingCharBudget_le_of_count_lower_bound r d B
    ((3 ^ d : ℝ) / (2 * (d : ℝ))) hLpos hlow
  refine hbudget.trans_eq ?_
  have hdR : (d : ℝ) ≠ 0 := by positivity
  field_simp [hdR]
  ring_nf

/-- 非平凡字符集至多有 \(\varphi\) 个元素。 -/
theorem card_nontrivial_mulChars_le (r : ℕ) :
    (Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card ≤
      Fintype.card (windowRing r)ˣ := by
  have hcard := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity
    (windowRing r) ℂ
  have hcard' : Fintype.card (MulChar (windowRing r) ℂ) =
      Fintype.card (windowRing r)ˣ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard']
  omega

/-- 窗口单位群至多有 \(3^r\) 个元素。 -/
theorem card_windowUnits_le_three_pow (r : ℕ) :
    Fintype.card (windowRing r)ˣ ≤ 3 ^ r := by
  classical
  let e : (windowRing r)ˣ ↪ windowRing r :=
    ⟨fun u => (u : windowRing r), Units.val_injective⟩
  calc
    Fintype.card (windowRing r)ˣ ≤ Fintype.card (windowRing r) :=
      Fintype.card_le_of_injective _ Units.val_injective
    _ = 3 ^ r := card_windowRing r

/-- 预算的粗略统一上界 \(4d^2 3^{2r}B^2/3^{2d}\)。 -/
theorem missingCharBudget_le_coarse
    (r d : ℕ) (B : ℝ) (hd : 3 ≤ d) :
    missingCharBudget r d B ≤
      4 * (d : ℝ) ^ 2 * (3 ^ (2 * r) : ℝ) * B ^ 2 / (3 ^ (2 * d) : ℝ) := by
  have hexact := missingCharBudget_le_four_dsq_phi_Bsq_div r d B hd
  have hchar : ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) ≤
      (Fintype.card (windowRing r)ˣ : ℝ) := by
    exact_mod_cast card_nontrivial_mulChars_le r
  have hunits : (Fintype.card (windowRing r)ˣ : ℝ) ≤ (3 ^ r : ℝ) := by
    exact_mod_cast card_windowUnits_le_three_pow r
  have hsq : (Fintype.card (windowRing r)ˣ : ℝ) ^ 2 ≤ (3 ^ r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hunits 2
  have hden : 0 < (3 ^ (2 * d) : ℝ) := by positivity
  have hB : 0 ≤ B ^ 2 := sq_nonneg B
  calc
    missingCharBudget r d B ≤
        4 * (((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
          (Fintype.card (windowRing r)ˣ : ℝ)) * (d : ℝ) ^ 2 * B ^ 2 /
            (3 ^ (2 * d) : ℝ) := hexact
    _ ≤ 4 * ((Fintype.card (windowRing r)ˣ : ℝ) *
          (Fintype.card (windowRing r)ˣ : ℝ)) * (d : ℝ) ^ 2 * B ^ 2 /
            (3 ^ (2 * d) : ℝ) := by
      gcongr
    _ ≤ 4 * ((3 ^ r : ℝ) * (3 ^ r : ℝ)) * (d : ℝ) ^ 2 * B ^ 2 /
          (3 ^ (2 * d) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hden)
      have hK : 0 ≤ 4 * (d : ℝ) ^ 2 * B ^ 2 := by positivity
      calc
        4 * ((Fintype.card (windowRing r)ˣ : ℝ) *
            (Fintype.card (windowRing r)ˣ : ℝ)) * (d : ℝ) ^ 2 * B ^ 2 =
            (4 * (d : ℝ) ^ 2 * B ^ 2) *
              (Fintype.card (windowRing r)ˣ : ℝ) ^ 2 := by ring
        _ ≤ (4 * (d : ℝ) ^ 2 * B ^ 2) * (3 ^ r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hK
        _ = 4 * ((3 ^ r : ℝ) * (3 ^ r : ℝ)) * (d : ℝ) ^ 2 * B ^ 2 := by ring
    _ = 4 * (d : ℝ) ^ 2 * (3 ^ (2 * r) : ℝ) * B ^ 2 /
          (3 ^ (2 * d) : ℝ) := by
      rw [show 2 * r = r + r by omega, pow_add]
      ring

/-- 缺失类在单位群中的比例预算 $|s|B^2/I_d^2$。 -/
def missingRatioCharBudget (r d : ℕ) (B : ℝ) : ℝ :=
  ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) * B ^ 2 /
    ((irredMonicDegreeFinset d).card : ℝ) ^ 2

theorem missingCharBudget_eq_phi_mul_ratio (r d : ℕ) (B : ℝ) :
    missingCharBudget r d B =
      (Fintype.card (windowRing r)ˣ : ℝ) * missingRatioCharBudget r d B := by
  rw [missingCharBudget, missingRatioCharBudget]
  ring

/-- 缺失比例不超过其 Fourier 预算。 -/
theorem missingCard_div_phi_le_ratioBudget
    (r d : ℕ) (M : Finset (windowRing r)) (hd : 1 < d)
    (hMunit : ∀ a ∈ M, IsUnit a)
    (hMmissing : ∀ a ∈ M, a ∉ irredWindowClasses r d)
    (B : ℝ) (hB : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r d χ‖ ≤ B)
    (hI : 0 < ((irredMonicDegreeFinset d).card : ℝ)) :
    (M.card : ℝ) / (Fintype.card (windowRing r)ˣ : ℝ) ≤
      missingRatioCharBudget r d B := by
  have hmain := irredCard_sq_mul_missingCard_le_of_char_bound
    r d M hd hMunit hMmissing B hB
  have hφposNat : 0 < Fintype.card (windowRing r)ˣ :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  have hφpos : 0 < (Fintype.card (windowRing r)ˣ : ℝ) :=
    Nat.cast_pos.mpr hφposNat
  rw [missingRatioCharBudget, div_le_div_iff₀ hφpos (sq_pos_of_pos hI)]
  have hμnonneg : 0 ≤ (M.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hmain, hφpos, hI, hμnonneg]

/-- 代入 $I_d\ge3^d/(2d)$ 与 $|s|\le3^r$ 后的比例粗界。 -/
theorem missingRatioCharBudget_le_coarse
    (r d : ℕ) (B : ℝ) (hd : 3 ≤ d) :
    missingRatioCharBudget r d B ≤
      4 * (d : ℝ) ^ 2 * (3 ^ r : ℝ) * B ^ 2 / (3 ^ (2 * d) : ℝ) := by
  have hlow := irredCount_lower_half_of_three_le hd
  have hLpos : 0 < (3 ^ d : ℝ) / (2 * (d : ℝ)) := by positivity
  have hI : 0 < ((irredMonicDegreeFinset d).card : ℝ) :=
    lt_of_lt_of_le hLpos hlow
  have hLsq : ((3 ^ d : ℝ) / (2 * (d : ℝ))) ^ 2 ≤
      ((irredMonicDegreeFinset d).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ hLpos.le hlow 2
  have hchar : ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) ≤
      (3 ^ r : ℝ) := by
    exact_mod_cast (card_nontrivial_mulChars_le r).trans (card_windowUnits_le_three_pow r)
  have hnum : 0 ≤ ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
      B ^ 2 := by positivity
  calc
    missingRatioCharBudget r d B =
        ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) * B ^ 2 /
          ((irredMonicDegreeFinset d).card : ℝ) ^ 2 := rfl
    _ ≤ ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) * B ^ 2 /
          (((3 ^ d : ℝ) / (2 * (d : ℝ))) ^ 2) :=
      div_le_div_of_nonneg_left hnum (sq_pos_of_pos hLpos) hLsq
    _ = 4 * ((Finset.univ.erase (1 : MulChar (windowRing r) ℂ)).card : ℝ) *
          (d : ℝ) ^ 2 * B ^ 2 / (3 ^ (2 * d) : ℝ) := by
      field_simp [show (d : ℝ) ≠ 0 by positivity]
      ring_nf
    _ ≤ 4 * (d : ℝ) ^ 2 * (3 ^ r : ℝ) * B ^ 2 / (3 ^ (2 * d) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hK : 0 ≤ 4 * (d : ℝ) ^ 2 * B ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hchar hK]

/-- 若 $B_d^2\le C r^2 3^d/d^2$，则缺失比例预算至多 $4Cr^2 3^{r-d}$
（以 $3^r/3^d$ 的无减法形式写出）。 -/
theorem missingRatioCharBudget_le_of_sq_bound
    (r d : ℕ) (B C : ℝ) (hd : 3 ≤ d)
    (hB : B ^ 2 ≤ C * (r : ℝ) ^ 2 * (3 ^ d : ℝ) / (d : ℝ) ^ 2) :
    missingRatioCharBudget r d B ≤
      4 * C * (r : ℝ) ^ 2 * (3 ^ r : ℝ) / (3 ^ d : ℝ) := by
  have hcoarse := missingRatioCharBudget_le_coarse r d B hd
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have h3d : (0 : ℝ) < 3 ^ d := by positivity
  calc
    missingRatioCharBudget r d B ≤
        4 * (d : ℝ) ^ 2 * (3 ^ r : ℝ) * B ^ 2 / (3 ^ (2 * d) : ℝ) := hcoarse
    _ ≤ 4 * (d : ℝ) ^ 2 * (3 ^ r : ℝ) *
          (C * (r : ℝ) ^ 2 * (3 ^ d : ℝ) / (d : ℝ) ^ 2) /
            (3 ^ (2 * d) : ℝ) := by
      gcongr
    _ = 4 * C * (r : ℝ) ^ 2 * (3 ^ r : ℝ) / (3 ^ d : ℝ) := by
      field_simp [hdR, h3d.ne']
      rw [show 2 * d = d + d by omega, pow_add]
      ring

/-- 两端缺失比例预算之和小于 $1/3$ 时，任意目标都有窗口双不可约配对。 -/
theorem exists_targetPairMod_of_ratio_budget_sum_lt_third
    (r m n : ℕ) (F : (ZMod 3)[X]) (k : ℕ) (hr : r = k + 1)
    (hm : 1 < m) (hn : 1 < n) (Bm Bn : ℝ)
    (hBm : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r m χ‖ ≤ Bm)
    (hBn : ∀ χ ≠ (1 : MulChar (windowRing r) ℂ),
      ‖irredCharSum r n χ‖ ≤ Bn)
    (hsum : missingRatioCharBudget r m Bm +
      missingRatioCharBudget r n Bn < 1 / 3) :
    ∃ p ∈ irredMonicDegreeFinset m, ∃ q ∈ irredMonicDegreeFinset n,
      targetPairMod r F p.1 q.1 := by
  classical
  subst r
  let φ : ℝ := Fintype.card (windowRing (k + 1))ˣ
  have hφNat : 0 < Fintype.card (windowRing (k + 1))ˣ :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  have hφ : 0 < φ := Nat.cast_pos.mpr hφNat
  have hφle : φ ≤ (3 ^ (k + 1) : ℝ) := by
    change (Fintype.card (windowRing (k + 1))ˣ : ℝ) ≤ (3 ^ (k + 1) : ℝ)
    exact_mod_cast card_windowUnits_le_three_pow (k + 1)
  have hIm : 0 < ((irredMonicDegreeFinset m).card : ℝ) := by
    exact_mod_cast card_irredMonicDegreeFinset_pos m (by omega)
  have hIn : 0 < ((irredMonicDegreeFinset n).card : ℝ) := by
    exact_mod_cast card_irredMonicDegreeFinset_pos n (by omega)
  obtain ⟨hPunit, hPmissing⟩ := windowPMissing_unit_and_missing (k + 1) m F
  have hPdiv := missingCard_div_phi_le_ratioBudget (k + 1) m
    (windowPMissing (k + 1) F m) hm hPunit hPmissing Bm hBm hIm
  obtain ⟨hQunit, hQmissing⟩ := windowQMissingClasses_unit_and_missing (k + 1) n F
  have hQdiv := missingCard_div_phi_le_ratioBudget (k + 1) n
    (windowQMissingClasses (k + 1) F n) hn hQunit hQmissing Bn hBn hIn
  rw [card_windowQMissingClasses] at hQdiv
  have hP : (windowPMissing (k + 1) F m).card ≤
      φ * missingRatioCharBudget (k + 1) m Bm := by
    have hφden : (Fintype.card (windowRing (k + 1))ˣ : ℝ) = φ := rfl
    rw [hφden] at hPdiv
    have h := (div_le_iff₀ hφ).mp hPdiv
    nlinarith
  have hQ : (windowQMissing (k + 1) F n).card ≤
      φ * missingRatioCharBudget (k + 1) n Bn := by
    have hφden : (Fintype.card (windowRing (k + 1))ˣ : ℝ) = φ := rfl
    rw [hφden] at hQdiv
    have h := (div_le_iff₀ hφ).mp hQdiv
    nlinarith
  have hφthird : φ * (1 / 3) ≤ (3 ^ k : ℝ) := by
    have hpow : (3 ^ (k + 1) : ℝ) = 3 * (3 ^ k : ℝ) := by
      rw [pow_succ]
      ring
    linarith [hφle, hpow]
  have hraw : ((windowPMissing (k + 1) F m).card : ℝ) +
      ((windowQMissing (k + 1) F n).card : ℝ) < (3 ^ k : ℝ) := by
    have hsumφ : φ * (missingRatioCharBudget (k + 1) m Bm +
        missingRatioCharBudget (k + 1) n Bn) < φ * (1 / 3) :=
      mul_lt_mul_of_pos_left hsum hφ
    calc
      (_ : ℝ) + (_ : ℝ) ≤ φ * missingRatioCharBudget (k + 1) m Bm +
          φ * missingRatioCharBudget (k + 1) n Bn := add_le_add hP hQ
      _ = φ * (missingRatioCharBudget (k + 1) m Bm +
          missingRatioCharBudget (k + 1) n Bn) := by ring
      _ < φ * (1 / 3) := hsumφ
      _ ≤ (3 ^ k : ℝ) := hφthird
  have hcards : (windowPMissing (k + 1) F m).card +
      (windowQMissing (k + 1) F n).card < 3 ^ k := by
    exact_mod_cast hraw
  exact exists_targetPairMod_of_missing_card_add_lt_three_pow
    (k + 1) m n F k rfl hcards

end GoldbachWindow
