import FormalDerivativeParity.Problems.CubeTargetGeneral
import FormalDerivativeParity.Problems.GoldbachReduction

/-!
# 把 `FixedFieldGoldbach 𝔽₃` 归约为三元组存在性

`CubeTargetGeneral` 证明了逐点的表示—三元组等价。本模块把它打包成一条全称归约：

* `HasTripleSum F`：存在满足相应次数条件的三元组，使 `P = A³ + X B³ + X² C³` 与 `F - P`
  都不可约。三种形式按 `F.natDegree` 的模 3 剩余类区分；
* `hasGoldbachAtDegree_of_hasTripleSum`：`HasTripleSum F` 推出
  `HasGoldbachAtDegree F (F.natDegree - 1)`；
* `fixedFieldGoldbach_of_triple_existence`：若存在统一阈值，使所有充分高的首一 `F`
  都满足 `HasTripleSum F`，则 `FixedFieldGoldbach (ZMod 3)` 成立；
* `hasTripleSum_iff_hasGoldbachAtDegree`：`n ≥ 3` 时两个命题等价（反向由规范分解给出）；
* `fixedFieldGoldbach_iff_triple_existence`：猜想与三元组存在性完全等价
  （`𝔽₃` 上局部可容许性对一切 `F` 自动成立）。

于是整个猜想只剩一个输入：对每个充分高的首一目标，找到使两半同时不可约的三元组；
并且这个输入与原猜想等价，归约没有信息损失。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 三元组表示：按 `F.natDegree mod 3` 的三种形式，附相应次数条件与两半不可约。 -/
def HasTripleSum (F : (ZMod 3)[X]) : Prop :=
  (∃ (k : ℕ) (A B C : (ZMod 3)[X]), F.natDegree = 3 * k ∧ 1 ≤ k ∧
      natDegree A ≤ k - 1 ∧ natDegree B ≤ k - 1 ∧ C.Monic ∧ natDegree C = k - 1 ∧
      Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) ∧
      Irreducible (F - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))) ∨
  (∃ (k : ℕ) (A B C : (ZMod 3)[X]), F.natDegree = 3 * k + 1 ∧ 1 ≤ k ∧
      A.Monic ∧ natDegree A = k ∧ natDegree B ≤ k - 1 ∧ natDegree C ≤ k - 1 ∧
      Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) ∧
      Irreducible (F - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))) ∨
  (∃ (k : ℕ) (A B C : (ZMod 3)[X]), F.natDegree = 3 * k + 2 ∧ 1 ≤ k ∧
      natDegree A ≤ k ∧ B.Monic ∧ natDegree B = k ∧ natDegree C ≤ k - 1 ∧
      Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) ∧
      Irreducible (F - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)))

/-- 三元组存在性推出一个 `(n-1, n)` 表示。 -/
theorem hasGoldbachAtDegree_of_hasTripleSum {F : (ZMod 3)[X]} (hF : F.Monic)
    (h : HasTripleSum F) : HasGoldbachAtDegree F (F.natDegree - 1) := by
  rcases h with ⟨k, A, B, C, hnd, hk, hA, hB, hCm, hCd, hP, hQ⟩
    | ⟨k, A, B, C, hnd, hk, hAm, hAd, hB, hC, hP, hQ⟩
    | ⟨k, A, B, C, hnd, hk, hA, hBm, hBd, hC, hP, hQ⟩
  · have hg := representation_of_triple_sq hk hF hnd hA hB hCm hCd hP hQ
    rwa [show 3 * k - 1 = F.natDegree - 1 by omega] at hg
  · have hg := representation_of_triple_cube hk hF hnd hAm hAd hB hC hP hQ
    rwa [show 3 * k = F.natDegree - 1 by omega] at hg
  · have hg := representation_of_triple_X_mul hk hF hnd hA hBm hBd hC hP hQ
    rwa [show 3 * k + 1 = F.natDegree - 1 by omega] at hg

/-- 若所有充分高的首一目标都有三元组表示，则固定域 `𝔽₃` 的哥德巴赫猜想成立。 -/
theorem fixedFieldGoldbach_of_triple_existence
    (h : ∃ N : ℕ, ∀ F : (ZMod 3)[X], F.Monic → N ≤ F.natDegree → HasTripleSum F) :
    FixedFieldGoldbach (K := ZMod 3) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun F hF hdeg _ => hasGoldbachAtDegree_of_hasTripleSum hF (hN F hF hdeg)⟩

/-- 反过来：`(n-1, n)` 表示给出三元组表示（`n ≥ 3`）。 -/
theorem hasTripleSum_of_hasGoldbachAtDegree {F : (ZMod 3)[X]} (hF : F.Monic)
    (hdeg : 3 ≤ F.natDegree) (h : HasGoldbachAtDegree F (F.natDegree - 1)) :
    HasTripleSum F := by
  classical
  obtain ⟨-, P, hPm, hPd, hPirr, -, -, hQirr⟩ := h
  have hspec := cube_decomp_spec P
  have hPsum : P = cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3 := hspec.1
  have hPirr' : Irreducible (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3) := by
    rw [← hPsum]
    exact hPirr
  have hQirr' : Irreducible (F - (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3)) := by
    rw [← hPsum]
    exact hQirr
  have hlt : (F.natDegree - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hmod : (F.natDegree - 1) % 3
  · -- `m ≡ 0`：`A` 主导，`n = 3k + 1`
    have hm3 : F.natDegree - 1 = 3 * ((F.natDegree - 1) / 3) := by
      have := Nat.mod_add_div (F.natDegree - 1) 3
      omega
    have hk : 1 ≤ (F.natDegree - 1) / 3 := by omega
    have hnd : F.natDegree = 3 * ((F.natDegree - 1) / 3) + 1 := by omega
    obtain ⟨hAm, hAd, hB, hC⟩ := triple_conditions_cube hk hPm (by rw [hPd]; exact hm3)
    exact Or.inr (Or.inl ⟨(F.natDegree - 1) / 3, cubeA P, cubeB P, cubeC P, hnd, hk,
      hAm, hAd, hB, hC, hPirr', hQirr'⟩)
  · -- `m ≡ 1`：`B` 主导，`n = 3k + 2`
    have hm3 : F.natDegree - 1 = 3 * ((F.natDegree - 1) / 3) + 1 := by
      have := Nat.mod_add_div (F.natDegree - 1) 3
      omega
    have hk : 1 ≤ (F.natDegree - 1) / 3 := by omega
    have hnd : F.natDegree = 3 * ((F.natDegree - 1) / 3) + 2 := by omega
    obtain ⟨hBm, hBd, hA, hC⟩ := triple_conditions_X_mul hk hPm (by rw [hPd]; exact hm3)
    exact Or.inr (Or.inr ⟨(F.natDegree - 1) / 3, cubeA P, cubeB P, cubeC P, hnd, hk,
      hA, hBm, hBd, hC, hPirr', hQirr'⟩)
  · -- `m ≡ 2`：`C` 主导，`n = 3k`
    have hm3 : F.natDegree - 1 = 3 * ((F.natDegree - 1) / 3 + 1) - 1 := by
      have := Nat.mod_add_div (F.natDegree - 1) 3
      omega
    have hk : 1 ≤ (F.natDegree - 1) / 3 + 1 := by omega
    have hnd : F.natDegree = 3 * ((F.natDegree - 1) / 3 + 1) := by omega
    obtain ⟨hA, hB, hCm, hCd⟩ := triple_conditions_sq hk hPm (by rw [hPd]; exact hm3)
    exact Or.inl ⟨(F.natDegree - 1) / 3 + 1, cubeA P, cubeB P, cubeC P, hnd, hk,
      hA, hB, hCm, hCd, hPirr', hQirr'⟩

/-- 对 `n ≥ 3` 的首一目标，三元组表示与 `(n-1, n)` 表示等价。 -/
theorem hasTripleSum_iff_hasGoldbachAtDegree {F : (ZMod 3)[X]} (hF : F.Monic)
    (hdeg : 3 ≤ F.natDegree) :
    HasTripleSum F ↔ HasGoldbachAtDegree F (F.natDegree - 1) :=
  ⟨hasGoldbachAtDegree_of_hasTripleSum hF, hasTripleSum_of_hasGoldbachAtDegree hF hdeg⟩

/-- `FixedFieldGoldbach 𝔽₃` 与三元组存在性完全等价（`𝔽₃` 上局部可容许性自动成立）。 -/
theorem fixedFieldGoldbach_iff_triple_existence :
    FixedFieldGoldbach (K := ZMod 3) ↔
      ∃ N : ℕ, ∀ F : (ZMod 3)[X], F.Monic → N ≤ F.natDegree → HasTripleSum F := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h
    refine ⟨max N 3, fun F hF hdeg => ?_⟩
    have h3 : 3 ≤ F.natDegree := le_trans (le_max_right _ _) hdeg
    have hNle : N ≤ F.natDegree := le_trans (le_max_left _ _) hdeg
    exact hasTripleSum_of_hasGoldbachAtDegree hF h3
      (hN F hF hNle (locallyAdmissible_of_third_element F (c := 2) (by decide) (by decide)))
  · exact fixedFieldGoldbach_of_triple_existence

-- 公理审计
#print axioms hasGoldbachAtDegree_of_hasTripleSum
#print axioms fixedFieldGoldbach_of_triple_existence
#print axioms hasTripleSum_of_hasGoldbachAtDegree
#print axioms hasTripleSum_iff_hasGoldbachAtDegree
#print axioms fixedFieldGoldbach_iff_triple_existence

end FormalDerivativeParity
