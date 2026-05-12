import FormalDerivativeRiemann.KummerCubicBombieriBasis
import Mathlib.Data.Nat.Nth

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `y³ = D(x)` 的单项式基：任意次数（逻辑块 S20）

`d = 4` 时权重序列有闭式 `smonoWeight`（`0,3,4,6,7,8,…`）。一般 `d`（`3 ∤ d`）的
权重集合是三条等差数列 `{3i} ∪ {d+3i} ∪ {2d+3i}` 的并；由于 `0, d, 2d` 模 `3`
两两不同，该并集包含所有 `n ≥ 2d`。

本块用 `Nat.nth` 把该集合按严格递增顺序枚举：

* `goodWeight`：允许的极点阶谓词；
* `smonoWeightGen d i = Nat.nth (goodWeight d) i`，严格递增；
* `smonoWeightGen_le`：`smonoWeightGen d i ≤ 2d + i`（缺失值都在 `2d` 以下）；
* `smono3Gen`：第 `i` 个单项式（A/B/C 型由 `w % 3` 判定）；
* `poleOrder_smono3Gen`：`poleOrder = smonoWeightGen d i`（精确）；
* `smono3Gen_cases`：三型之一。

严格递增保持了 S8b 下游 `W ≠ 0` 支配论证所需的“指标序 = 极点阶序”。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-! ## `B`/`C` 型单项式的极点阶（任意 `d`） -/

/-- `B` 型单项式 `y·x^b` 的极点阶为 `d + 3b`。 -/
theorem poleOrder_monoB_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0) (b : ℕ) :
    poleOrder (⟨0, X ^ b, 0⟩ : CFunc3 D) = d + 3 * b := by
  have hnorm : normPoly (⟨0, X ^ b, 0⟩ : CFunc3 D) = D * X ^ (3 * b) := by
    unfold normPoly
    simp only [zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      add_zero, sub_zero]
    rw [← pow_mul, mul_comm b 3]
    ring
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD0 (pow_ne_zero _ (X_ne_zero)),
    Polynomial.natDegree_X_pow, hD]

/-- `C` 型单项式 `y²·x^c` 的极点阶为 `2d + 3c`。 -/
theorem poleOrder_monoC_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0) (c : ℕ) :
    poleOrder (⟨0, 0, X ^ c⟩ : CFunc3 D) = 2 * d + 3 * c := by
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hnorm : normPoly (⟨0, 0, X ^ c⟩ : CFunc3 D) = D ^ 2 * X ^ (3 * c) := by
    unfold normPoly
    simp only [zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      add_zero, sub_zero]
    rw [← pow_mul, mul_comm c 3]
    ring
  have hDsq : (D ^ 2).natDegree = 2 * d := by
    rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD2 (pow_ne_zero _ (X_ne_zero)),
    Polynomial.natDegree_X_pow, hDsq]

/-! ## 权重集合与严格递增枚举 -/

/-- 允许的极点阶：`{3i} ∪ {d+3i} ∪ {2d+3i}`。 -/
def goodWeight (d n : ℕ) : Prop :=
  n % 3 = 0 ∨ (n % 3 = d % 3 ∧ d ≤ n) ∨ (n % 3 = (2 * d) % 3 ∧ 2 * d ≤ n)

/-- `3 ∤ d` 时所有 `n ≥ 2d` 都在权重集合中。 -/
theorem goodWeight_of_le {d n : ℕ} (hd : d % 3 ≠ 0) (hn : 2 * d ≤ n) :
    goodWeight d n := by
  have hm1 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hm2 : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hm3 : (2 * d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hne : d % 3 ≠ (2 * d) % 3 := by
    intro h
    have h2 : (2 * d) % 3 = (2 * (d % 3)) % 3 := by rw [Nat.mul_mod]
    have : d % 3 = 0 := by omega
    exact hd this
  rcases (show n % 3 = 0 ∨ n % 3 = d % 3 ∨ n % 3 = (2 * d) % 3 by omega) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, by omega⟩)
  · exact Or.inr (Or.inr ⟨h, by omega⟩)

/-- 权重集合无限（含所有 `n ≥ 2d`）。 -/
theorem goodWeight_infinite {d : ℕ} (hd : d % 3 ≠ 0) :
    (Set.ofPred (goodWeight d)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  exact ⟨max a (2 * d) + 1, goodWeight_of_le hd (by omega), by omega⟩

/-- 第 `i` 个允许的极点阶（严格递增枚举）。 -/
noncomputable def smonoWeightGen (d i : ℕ) : ℕ := Nat.nth (goodWeight d) i

/-- `smonoWeightGen` 严格递增。 -/
theorem smonoWeightGen_strictMono {d : ℕ} (hd : d % 3 ≠ 0) :
    StrictMono (smonoWeightGen d) :=
  Nat.nth_strictMono (goodWeight_infinite hd)

/-- 枚举值确实在权重集合中。 -/
theorem smonoWeightGen_good {d i : ℕ} (hd : d % 3 ≠ 0) :
    goodWeight d (smonoWeightGen d i) :=
  Nat.nth_mem_of_infinite (goodWeight_infinite hd) i

/-- **权重上界**：`smonoWeightGen d i ≤ 2d + i`
（所有缺失值都在 `2d` 以下）。 -/
theorem smonoWeightGen_le {d i : ℕ} (hd : d % 3 ≠ 0) :
    smonoWeightGen d i ≤ 2 * d + i := by
  classical
  have hp := goodWeight_infinite hd
  have hcount : i + 1 ≤ Nat.count (goodWeight d) (2 * d + i + 1) := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.range (i + 1)).image (fun j => 2 * d + j) ⊆
        (Finset.range (2 * d + i + 1)).filter (goodWeight d) := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨j, hj, rfl⟩ := hn
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, goodWeight_of_le hd (by omega)⟩
    have hcard : ((Finset.range (i + 1)).image (fun j => 2 * d + j)).card = i + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hab' : 2 * d + a = 2 * d + b := hab
        omega
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hnot : ¬ Nat.count (goodWeight d) (2 * d + i + 1) ≤ i := by omega
  have h2 : ¬ (2 * d + i + 1 ≤ smonoWeightGen d i) := fun hle =>
    hnot ((Nat.count_le_iff_le_nth hp).mpr hle)
  simp only [smonoWeightGen] at h2 ⊢
  omega

/-- 指标序蕴含权重序（下游支配论证的形式）。 -/
theorem smonoWeightGen_lt {d : ℕ} (hd : d % 3 ≠ 0) {i j : ℕ} (hij : i < j) :
    smonoWeightGen d i < smonoWeightGen d j :=
  smonoWeightGen_strictMono hd hij

/-! ## 单项式基 -/

/-- 第 `i` 个单项式（按权重枚举；型由 `w % 3` 判定）。 -/
noncomputable def smono3Gen (d : ℕ) (i : ℕ) : CFunc3 D :=
  let w := smonoWeightGen d i
  if w % 3 = 0 then ⟨X ^ (w / 3), 0, 0⟩
  else if w % 3 = d % 3 then ⟨0, X ^ ((w - d) / 3), 0⟩
  else ⟨0, 0, X ^ ((w - 2 * d) / 3)⟩

/-- **单项式的精确极点阶**：`poleOrder (smono3Gen d i) = smonoWeightGen d i`。 -/
theorem poleOrder_smono3Gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0)
    (hd : d % 3 ≠ 0) (i : ℕ) :
    poleOrder (smono3Gen (D := D) d i) = smonoWeightGen d i := by
  set w := smonoWeightGen d i with hw
  have hgood : goodWeight d w := by rw [hw]; exact smonoWeightGen_good hd
  have hne : d % 3 ≠ (2 * d) % 3 := by
    intro h
    have h2 : (2 * d) % 3 = (2 * (d % 3)) % 3 := by rw [Nat.mul_mod]
    have : d % 3 = 0 := by omega
    exact hd this
  unfold smono3Gen
  by_cases h0 : w % 3 = 0
  · rw [if_pos h0, poleOrder_monoA]
    omega
  · by_cases h1 : w % 3 = d % 3
    · rw [if_neg h0, if_pos h1, poleOrder_monoB_gen hD hD0]
      have hdw : d ≤ w := by
        rcases hgood with h | ⟨-, h⟩ | ⟨heq, -⟩
        · exact absurd h h0
        · exact h
        · exact absurd (h1.symm.trans heq) hne
      omega
    · rw [if_neg h0, if_neg h1, poleOrder_monoC_gen hD hD0]
      have h2dw : 2 * d ≤ w := by
        rcases hgood with h | ⟨heq, -⟩ | ⟨-, h⟩
        · exact absurd h h0
        · exact absurd heq h1
        · exact h
      have hmod : w % 3 = (2 * d) % 3 := by
        rcases hgood with h | ⟨heq, -⟩ | ⟨heq, -⟩
        · exact absurd h h0
        · exact absurd heq h1
        · exact heq
      have hsub : (w - 2 * d) % 3 = 0 := by
        have hm1 : (w - 2 * d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hm2 : (2 * d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have heq := Nat.add_mod (w - 2 * d) (2 * d) 3
        rw [Nat.sub_add_cancel h2dw, hmod] at heq
        omega
      omega

/-- `smono3Gen` 是三型之一。 -/
theorem smono3Gen_cases (d i : ℕ) :
    (∃ a : ℕ, smono3Gen (D := D) d i = ⟨X ^ a, 0, 0⟩)
      ∨ (∃ b : ℕ, smono3Gen (D := D) d i = ⟨0, X ^ b, 0⟩)
      ∨ (∃ c : ℕ, smono3Gen (D := D) d i = ⟨0, 0, X ^ c⟩) := by
  simp only [smono3Gen]
  split_ifs with h0 h1
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

end CFunc3

end FormalDerivativeRiemann
