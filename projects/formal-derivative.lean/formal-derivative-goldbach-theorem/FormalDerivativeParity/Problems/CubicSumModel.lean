import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# 三次固定和模型：不可约对的正下界

取有限域 `F`（`q = #F`，`q ≡ 1 (mod 3)`）、固定 `h : F`，考察固定和分解

    F_a = T ^ 3 - a,   G_a = T ^ 3 - (h - a),   F_a + G_a = 2 T ^ 3 - h.

本模块证明：至少有 `(q - 4) / 3` 个 `a : F` 使 `F_a` 与 `G_a` 都不可约
（`cubic_pair_count_lower`）。

## 证明结构

1. 三次 `T ^ 3 - a` 不可约当且仅当它不是立方
   （`irreducible_X_cube_sub_C_iff`，由 `irreducible_X_pow_sub_C_iff_of_prime`）。
2. 有限域单位群 `Fˣ` 是循环群，三次幂映射的像大小为
   `#Fˣ / gcd(#Fˣ, 3) = (q - 1) / 3`（`noncubeUnits_card`）。因此非立方
   单位有 `(q - 1) - (q - 1) / 3` 个；写成 `q - 1 = 3k` 时即 `2k`
   （`noncubeSet_card_eq`），也就是“非立方占非零元素的三分之二”。
3. 两端都不可约当且仅当 `a` 与 `h - a` 都不是立方，即
   `a ∈ S ∩ (h - S)`（`cubicPair_set_eq`）。对任意 `h`，把坏点
   `S \ (h - S)` 经 `a ↦ h - a` 单射进 `S` 的补集，得容斥下界
   `#(S ∩ (h - S)) ≥ 2 #S - q`（`card_inter_ge`）。
4. 代入 `#S = 2k`、`q = 3k + 1` 得 `#(S ∩ (h - S)) ≥ k - 1 = (q - 4) / 3`。

## 与框架的关系

* `cubicPairCount h` 是固定和纤维上 `(Ω₁, Ω₂) = (1, 1)` 的配对计数；
  `sum_cubicPairIndicator` 把它写成逐点指示量之和，与二次模型
  `QuadraticSumModel.pairIndicator_sum_boxed` 使用同一接口。
* 迫使计数为正的独立输入是**立方映射的像只有非零元素的三分之一**，
  再加上固定和 `a + (h - a) = h` 的容斥。全程不需要假设两个变量独立，
  也不需要新的加法结构。
* `QuadraticSumModel.old_projection_fails_on_cubics` 说明旧的有理根投影在
  三次式上失效；本模块用“非立方”判据替代它并给出定量下界。

## 范围

这是受限三次族 `T ^ 3 - a` 的结果，不是整数哥德巴赫进展：整数素数没有
“非零元素三分之二”的密度优势，本证明的容斥也不能迁移到整数。
`q ≡ 1 (mod 3)` 是本质条件：`q ≡ 2 (mod 3)` 时三次幂在 `Fˣ` 上是双射，
非立方集合为空，下界不成立。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

/-- `a` 是域 `F` 中的立方。 -/
def IsCube {F : Type*} [Field F] (a : F) : Prop := ∃ x : F, x ^ 3 = a

/-- 有限域上“是立方”可判定（用于指示量中的条件表达式）。 -/
noncomputable instance isCubeDecidable {F : Type*} [Field F] [Fintype F] (a : F) :
    Decidable (IsCube a) :=
  Classical.dec _

/-- 三次 `T ^ 3 - a` 不可约当且仅当 `a` 不是立方。 -/
theorem irreducible_X_cube_sub_C_iff {F : Type*} [Field F] {a : F} :
    Irreducible (X ^ 3 - C a) ↔ ¬ IsCube a := by
  rw [irreducible_X_pow_sub_C_iff_of_prime (by norm_num : Nat.Prime 3)]
  simp [IsCube, eq_comm]

/-- 单位群中三次幂映射的像恰是非零立方元素。 -/
theorem mem_range_pow_iff_isCube {F : Type*} [Field F] (u : Fˣ) :
    u ∈ (powMonoidHom 3 : Fˣ →* Fˣ).range ↔ IsCube (u : F) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(v : F), ?_⟩
    rw [← hv]
    simp
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h0
      apply u.ne_zero
      rw [← hx, h0]
      simp
    refine ⟨Units.mk0 x hx0, ?_⟩
    ext
    simp [hx]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 非立方的单位集合。 -/
noncomputable def noncubeUnits : Finset Fˣ := by
  classical
  exact Finset.univ.filter (fun u : Fˣ => ¬ IsCube (u : F))

/-- 非立方的域元素集合（包含 `0` 以外才可能是非立方，`0 = 0 ^ 3`）。 -/
noncomputable def noncubeSet : Finset F := by
  classical
  exact Finset.univ.filter (fun a : F => ¬ IsCube a)

/-- 非立方单位的个数：`(q - 1) - (q - 1) / 3`。 -/
theorem noncubeUnits_card (hq : 3 ∣ Fintype.card F - 1) :
    (noncubeUnits (F := F)).card = (Fintype.card F - 1) - (Fintype.card F - 1) / 3 := by
  classical
  have hrange : Nat.card (powMonoidHom 3 : Fˣ →* Fˣ).range = (Fintype.card F - 1) / 3 := by
    rw [IsCyclic.card_powMonoidHom_range]
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    have hg : (Fintype.card F - 1).gcd 3 = 3 := Nat.gcd_eq_right hq
    rw [hg]
  have hHcard : (Finset.univ.filter (fun u : Fˣ => u ∈ (powMonoidHom 3 : Fˣ →* Fˣ).range)).card
      = Nat.card (powMonoidHom 3 : Fˣ →* Fˣ).range := by
    rw [Nat.card_eq_fintype_card,
      ← Fintype.card_subtype (fun u : Fˣ => u ∈ (powMonoidHom 3 : Fˣ →* Fˣ).range)]
  have hEq : noncubeUnits (F := F)
      = Finset.univ \ (Finset.univ.filter
          (fun u : Fˣ => u ∈ (powMonoidHom 3 : Fˣ →* Fˣ).range)) := by
    ext u
    simp only [noncubeUnits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, mem_range_pow_iff_isCube]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    Fintype.card_units, hHcard, hrange]

/-- 非立方域元素的个数与单位情形一致：非立方必非零。 -/
theorem noncubeSet_card (hq : 3 ∣ Fintype.card F - 1) :
    (noncubeSet (F := F)).card = (Fintype.card F - 1) - (Fintype.card F - 1) / 3 := by
  classical
  have hEq : noncubeSet (F := F) = noncubeUnits.image (fun u : Fˣ => (u : F)) := by
    ext a
    constructor
    · intro ha
      simp only [noncubeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact ha ⟨0, by simp⟩
      refine Finset.mem_image.mpr ⟨Units.mk0 a ha0, ?_, by simp⟩
      simp only [noncubeUnits, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using ha
    · intro ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      simp only [noncubeUnits, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [noncubeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hu
  calc (noncubeSet (F := F)).card
      = (noncubeUnits.image (fun u : Fˣ => (u : F))).card := by rw [hEq]
    _ = (noncubeUnits (F := F)).card :=
        Finset.card_image_of_injOn (fun u _ v _ h => Units.ext h)
    _ = _ := noncubeUnits_card hq

/-- 写成 `q - 1 = 3k` 时，非立方元素恰有 `2k` 个（占非零元素的三分之二）。 -/
theorem noncubeSet_card_eq (hq : 3 ∣ Fintype.card F - 1) {k : ℕ}
    (hk : Fintype.card F - 1 = 3 * k) :
    (noncubeSet (F := F)).card = 2 * k := by
  rw [noncubeSet_card hq, hk]
  have hdiv3 : 3 * k / 3 = k := Nat.mul_div_cancel_left k (by norm_num : 0 < 3)
  rw [hdiv3]
  omega

/-- 容斥下界：对任意 `h`，`#(S ∩ (h - S)) ≥ 2 #S - q`。 -/
theorem card_inter_ge (h : F) :
    2 * (noncubeSet (F := F)).card - Fintype.card F ≤
      ((noncubeSet (F := F)).filter (fun a => h - a ∈ noncubeSet (F := F))).card := by
  classical
  set S := noncubeSet (F := F) with hS
  set G := S.filter (fun a : F => h - a ∈ S) with hG
  set D := S \ G with hD
  have hDsub : ∀ a ∈ D, h - a ∈ (Finset.univ \ S : Finset F) := by
    intro a ha
    rw [hD, Finset.mem_sdiff] at ha
    obtain ⟨haS, haG⟩ := ha
    rw [hG, Finset.mem_filter] at haG
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => haG ⟨haS, hmem⟩⟩
  have hinj : Set.InjOn (fun a : F => h - a) (D : Set F) := by
    intro a _ b _ hab
    exact sub_right_inj.mp hab
  have himg : (D.image (fun a : F => h - a)).card = D.card :=
    Finset.card_image_of_injOn hinj
  have hSle : S.card ≤ Fintype.card F := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hDle : D.card + S.card ≤ Fintype.card F := by
    have hle : (D.image (fun a : F => h - a)).card ≤ (Finset.univ \ S).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact hDsub a ha
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle
    omega
  have hDnat : D.card = S.card - G.card := by
    rw [hD]
    exact Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hleGS : G.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- 两端都不可约的参数集合。 -/
noncomputable def cubicPairSet (h : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun a : F =>
    Irreducible (X ^ 3 - C a) ∧ Irreducible (X ^ 3 - C (h - a)))

/-- 两端都不可约的参数集合恰是 `S ∩ (h - S)`。 -/
theorem cubicPair_set_eq (h : F) :
    cubicPairSet h = (noncubeSet (F := F)).filter (fun a => h - a ∈ noncubeSet (F := F)) := by
  classical
  ext a
  simp only [cubicPairSet, Finset.mem_filter, Finset.mem_univ, true_and, noncubeSet,
    irreducible_X_cube_sub_C_iff]

/-- 固定和纤维上 `(1, 1)` 配对计数：两端都不可约的 `a` 的个数。 -/
noncomputable def cubicPairCount (h : F) : ℕ := (cubicPairSet h).card

/-- 单点“两端都不可约”的三次指示量（取值 `0` 或 `1`）。 -/
noncomputable def cubicPairIndicator (h a : F) : ℤ := by
  classical
  exact if Irreducible (X ^ 3 - C a) ∧ Irreducible (X ^ 3 - C (h - a)) then 1 else 0

omit [DecidableEq F] in
/-- 指示量的逐点形式：两端都不可约当且仅当两个参数都不是立方。 -/
theorem cubicPairIndicator_eq (h a : F) :
    cubicPairIndicator h a = if ¬ IsCube a ∧ ¬ IsCube (h - a) then 1 else 0 := by
  classical
  unfold cubicPairIndicator
  rw [irreducible_X_cube_sub_C_iff, irreducible_X_cube_sub_C_iff]
  by_cases hc : ¬ IsCube a ∧ ¬ IsCube (h - a) <;> simp [hc]

omit [DecidableEq F] in
/-- 指示量之和等于配对计数。 -/
theorem sum_cubicPairIndicator (h : F) :
    (∑ a : F, cubicPairIndicator h a) = (cubicPairCount h : ℤ) := by
  classical
  unfold cubicPairIndicator cubicPairCount cubicPairSet
  rw [Finset.sum_boole]

/-- **三次固定和的主定理**：`q ≡ 1 (mod 3)` 时，至少有 `(q - 4) / 3` 个
`a : F` 使 `T ^ 3 - a` 与 `T ^ 3 - (h - a)` 都不可约。 -/
theorem cubic_pair_count_lower (h : F) (hq : 3 ∣ Fintype.card F - 1) :
    (Fintype.card F - 4) / 3 ≤ cubicPairCount h := by
  classical
  have hqdiv : 3 ∣ Fintype.card F - 1 := hq
  have hq2 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := hq
  have hqk : Fintype.card F = 3 * k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hS : (noncubeSet (F := F)).card = 2 * k := noncubeSet_card_eq hqdiv hk
  have hfilter : cubicPairCount h
      = ((noncubeSet (F := F)).filter (fun a => h - a ∈ noncubeSet (F := F))).card := by
    unfold cubicPairCount
    rw [cubicPair_set_eq]
  have hG : k - 1 ≤ cubicPairCount h := by
    rw [hfilter]
    have hInter := card_inter_ge (F := F) h
    rw [hS, hqk] at hInter
    omega
  have hdiv : (Fintype.card F - 4) / 3 = k - 1 := by
    rw [hqk]
    have h1 : 3 * k + 1 - 4 = 3 * k - 3 := by omega
    rw [h1]
    have h2 : 3 * k - 3 = 3 * (k - 1) := by
      rw [Nat.mul_sub_left_distrib]
    rw [h2]
    exact Nat.mul_div_cancel_left (k - 1) (by norm_num : 0 < 3)
  rw [hdiv]
  exact hG

-- 非空性检查：`𝔽₇` 上确实存在使两端都不可约的参数。
section CheckF7

local instance factPrime7Cubic : Fact (Nat.Prime 7) := ⟨by norm_num⟩

example (h : ZMod 7) : 1 ≤ cubicPairCount (F := ZMod 7) h := by
  have hq : 3 ∣ Fintype.card (ZMod 7) - 1 := by
    rw [ZMod.card]
    norm_num
  have hbound := cubic_pair_count_lower (F := ZMod 7) h hq
  rw [ZMod.card] at hbound
  norm_num at hbound
  exact hbound

end CheckF7

end FormalDerivativeParity
