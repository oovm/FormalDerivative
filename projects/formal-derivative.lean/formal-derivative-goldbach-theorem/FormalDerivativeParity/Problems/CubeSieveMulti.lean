import FormalDerivativeParity.Problems.CubeSieveLocal

/-!
# 多模数筛法：并集界与筛后非空性

`CubeSieveLocal` 给出单个不可约模数下的坏类上界。本模块把它们拼成有限并集：

* `card_degreeLT`：`deg A < h` 的样本总数是 `3 ^ h`；
* `card_bad_cube_union_le`：给定有限指标集 `S`、模数族 `L`、常数族 `c`，
  `# {A : deg A < h | ∃ i ∈ S, L i ∣ A³ − c i} ≤ ∑ i ∈ S, 3 ^ (h − deg L i)`；
* `card_good_cube_union`：相应地，避开全部坏类的样本至少
  `3 ^ h − ∑ i ∈ S, 3 ^ (h − deg L i)` 个；
* `exists_avoiding_cube_union`：右端为正时，存在同时避开全部坏类的 `A`。

这就是“每个模数至多一个坏剩余类”的局部因子加上并集界得到的筛法上界。
它把问题压缩为：在避开有限素数集之后，剩下的 `A` 中要找到两半都不可约的点
（这一步是不可约性计数，仍需新的解析输入，不在本模块范围内）。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

/-- `deg A < h` 的样本总数是 `3 ^ h`。 -/
theorem card_degreeLT (h : ℕ) :
    Fintype.card (Polynomial.degreeLT (ZMod 3) h) = 3 ^ h := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) h).toEquiv]
  simp

/-- 有限并集的坏类计数上界：每个模数至多一个坏剩余类，故坏样本数不超过
`∑ i ∈ S, 3 ^ (h − deg L i)`。 -/
theorem card_bad_cube_union_le {ι : Type*} (S : Finset ι)
    (L c : ι → (ZMod 3)[X]) {h : ℕ}
    (hmono : ∀ i ∈ S, (L i).Monic) (hirr : ∀ i ∈ S, Irreducible (L i))
    (hdeg : ∀ i ∈ S, (L i).natDegree ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∃ i ∈ S, L i ∣ (A : (ZMod 3)[X]) ^ 3 - c i}
      ≤ ∑ i ∈ S, 3 ^ (h - (L i).natDegree) := by
  classical
  have hset : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      ∃ i ∈ S, L i ∣ (A : (ZMod 3)[X]) ^ 3 - c i))
      = S.biUnion (fun i => Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
          L i ∣ (A : (ZMod 3)[X]) ^ 3 - c i)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun i hi => ?_))
  have hb := card_bad_cube_le (c := c i) (hmono i hi) (hirr i hi) (e := (L i).natDegree) rfl
    (hdeg i hi)
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hb

/-- 筛后计数：避开全部坏类的样本至少 `3 ^ h − ∑ i ∈ S, 3 ^ (h − deg L i)` 个。 -/
theorem card_good_cube_union {ι : Type*} (S : Finset ι)
    (L c : ι → (ZMod 3)[X]) {h : ℕ}
    (hmono : ∀ i ∈ S, (L i).Monic) (hirr : ∀ i ∈ S, Irreducible (L i))
    (hdeg : ∀ i ∈ S, (L i).natDegree ≤ h) :
    3 ^ h - ∑ i ∈ S, 3 ^ (h - (L i).natDegree)
      ≤ Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
          ¬ ∃ i ∈ S, L i ∣ (A : (ZMod 3)[X]) ^ 3 - c i} := by
  classical
  have hbad := card_bad_cube_union_le S L c hmono hirr hdeg
  rw [Nat.card_eq_fintype_card] at hbad
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, card_degreeLT]
  exact Nat.sub_le_sub_left hbad _

/-- 筛后非空：若坏类总数严格小于样本总数，则存在同时避开全部坏类的 `A`。 -/
theorem exists_avoiding_cube_union {ι : Type*} (S : Finset ι)
    (L c : ι → (ZMod 3)[X]) {h : ℕ}
    (hmono : ∀ i ∈ S, (L i).Monic) (hirr : ∀ i ∈ S, Irreducible (L i))
    (hdeg : ∀ i ∈ S, (L i).natDegree ≤ h)
    (hlt : ∑ i ∈ S, 3 ^ (h - (L i).natDegree) < 3 ^ h) :
    ∃ A : Polynomial.degreeLT (ZMod 3) h, ∀ i ∈ S, ¬ L i ∣ (A : (ZMod 3)[X]) ^ 3 - c i := by
  classical
  have hgood := card_good_cube_union S L c hmono hirr hdeg
  have hpos : 0 < Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      ¬ ∃ i ∈ S, L i ∣ (A : (ZMod 3)[X]) ^ 3 - c i} :=
    lt_of_lt_of_le (Nat.sub_pos_of_lt hlt) hgood
  obtain ⟨hne, _⟩ := Nat.card_pos_iff.mp hpos
  obtain ⟨A, hA⟩ := hne
  refine ⟨A, ?_⟩
  push Not at hA
  exact hA

/-- 立方目标的两族局部条件可以合并成一个有限并集：对每个模数 `L`，
`P(A) = A³ + X B³ + X² C³` 与 `Q(A) = (H − A)³ + X(−B)³ + X²(−C)³` 都不同余 `0`。
于是存在 `A` 使两半同时与 `∏_{L ∈ S} L` 互素，只要坏类总数小于 `3 ^ h`。 -/
theorem exists_cube_triple_avoiding {S : Finset (ZMod 3)[X]} {H B C : (ZMod 3)[X]} {h : ℕ}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (hdeg : ∀ L ∈ S, L.natDegree ≤ h)
    (hlt : 2 * ∑ L ∈ S, 3 ^ (h - L.natDegree) < 3 ^ h) :
    ∃ A : Polynomial.degreeLT (ZMod 3) h, ∀ L ∈ S,
      ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
      ¬ L ∣ (H - (A : (ZMod 3)[X])) ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3 := by
  classical
  -- 用 `Bool` 指标把 `P` 侧与 `Q` 侧合成一个有限并集
  let c : (ZMod 3)[X] × Bool → (ZMod 3)[X] := fun p =>
    if p.2 then H ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3 else -(X * B ^ 3 + X ^ 2 * C ^ 3)
  have hmono' : ∀ p ∈ S.product (Finset.univ : Finset Bool), (p.1).Monic :=
    fun p hp => hmono p.1 (Finset.mem_product.mp hp).1
  have hirr' : ∀ p ∈ S.product (Finset.univ : Finset Bool), Irreducible p.1 :=
    fun p hp => hirr p.1 (Finset.mem_product.mp hp).1
  have hdeg' : ∀ p ∈ S.product (Finset.univ : Finset Bool), p.1.natDegree ≤ h :=
    fun p hp => hdeg p.1 (Finset.mem_product.mp hp).1
  have hsum : ∑ p ∈ S.product (Finset.univ : Finset Bool), 3 ^ (h - p.1.natDegree)
      = 2 * ∑ L ∈ S, 3 ^ (h - L.natDegree) := by
    refine (Finset.sum_product' S (Finset.univ : Finset Bool)
      (fun L (_ : Bool) => 3 ^ (h - L.natDegree))).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun L _ => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul])
  obtain ⟨A, hA⟩ := exists_avoiding_cube_union (S.product (Finset.univ : Finset Bool))
    (fun p => p.1) c hmono' hirr' hdeg' (by rw [hsum]; exact hlt)
  have hcF : ∀ L : (ZMod 3)[X], c (L, false) = -(X * B ^ 3 + X ^ 2 * C ^ 3) := fun L => by
    simp [c]
  have hcT : ∀ L : (ZMod 3)[X],
      c (L, true) = H ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3 := fun L => by
    simp [c]
  refine ⟨A, fun L hL => ⟨?_, ?_⟩⟩
  · intro hdvd
    have hbad := hA (L, false) (Finset.mem_product.mpr ⟨hL, Finset.mem_univ false⟩)
    apply hbad
    have heq : (A : (ZMod 3)[X]) ^ 3 - c (L, false) =
        (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 := by
      rw [hcF L]
      ring
    rwa [heq]
  · intro hdvd
    have hbad := hA (L, true) (Finset.mem_product.mpr ⟨hL, Finset.mem_univ true⟩)
    apply hbad
    have heq : (A : (ZMod 3)[X]) ^ 3 - c (L, true) =
        -((H - (A : (ZMod 3)[X])) ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3) := by
      rw [hcT L, sub_pow_char]
      ring
    rw [heq]
    exact dvd_neg.mpr hdvd

-- 公理审计
#print axioms card_degreeLT
#print axioms card_bad_cube_union_le
#print axioms card_good_cube_union
#print axioms exists_avoiding_cube_union
#print axioms exists_cube_triple_avoiding

end FormalDerivativeParity
