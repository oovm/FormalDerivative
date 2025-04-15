import FormalDerivativeParity.Problems.CubeSievePairExact
import FormalDerivativeParity.Problems.CubeSieveExact

/-!
# 单模数上的双类局部因子（哥德巴赫两半的联合条件）

`GoldbachLocalFactor` 的局部可容许性给的是“存在一个类”的计数；本模块给出**坏事件**的
联合计数。固定不可约模 `L`（`deg L = e ≤ h`），考虑同一变量 `A` 上的两个三次条件
`L ∣ A³ - c₁` 与 `L ∣ A³ - c₂`。由三次根唯一性，每个条件是 `deg A < h` 里的一个陪集：

* `dvd_sub_of_both_dvd`：两条同余同时成立推出 `L ∣ c₁ - c₂`；
* `card_good_two_classes_same` / `_diff`：避开两个坏类的样本数满足
  `#good + 3^{h-e} + 3^{h-e} = 3^h + 3^{h-e}`（两陪集重合，`L ∣ c₁ - c₂`）
  或 `= 3^h`（两陪集不交，`L ∤ c₁ - c₂`）。

把它用于哥德巴赫的两半 `P(A) = A³ + XB³ + X²C³` 与 `F - P(A)`：两个常数之差为 `F`，
于是局部密度为 `(3^{e} - 2 + [L ∣ F])·3^{-e}`（`card_good_PQ_same` / `_diff`），
与 §1 的 `s-2`／`s-1` 模式一致。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 两条三次同余同时成立时，常数之差被 `L` 整除。 -/
theorem dvd_sub_of_both_dvd {L A c₁ c₂ : (ZMod 3)[X]}
    (h1 : L ∣ A ^ 3 - c₁) (h2 : L ∣ A ^ 3 - c₂) : L ∣ c₁ - c₂ := by
  have hsub : L ∣ c₂ - c₁ := by
    have h := h1.sub h2
    convert h using 1
    ring
  simpa [neg_sub] using dvd_neg.mpr hsub

/-- 常数之差被 `L` 整除时，两条三次同余等价。 -/
theorem dvd_sub_of_dvd_and {L A c₁ c₂ : (ZMod 3)[X]} (h : L ∣ c₁ - c₂)
    (h1 : L ∣ A ^ 3 - c₁) : L ∣ A ^ 3 - c₂ := by
  have hsum := dvd_add h1 h
  convert hsum using 1
  ring

/-- 单模数双类局部因子（两陪集重合的情形）。 -/
theorem card_good_two_classes_same {L c₁ c₂ : (ZMod 3)[X]} (hL : L.Monic)
    (hirr : Irreducible L) {e h : ℕ} (he : L.natDegree = e) (heh : e ≤ h)
    (hd : L ∣ c₁ - c₂) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      + 3 ^ (h - e) + 3 ^ (h - e) = 3 ^ h + 3 ^ (h - e) := by
  classical
  have hgen := card_good_two (α := Polynomial.degreeLT (ZMod 3) h)
    (fun A => L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁)
    (fun A => L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)
  have hα : Fintype.card (Polynomial.degreeLT (ZMod 3) h) = 3 ^ h := card_degreeLT h
  have hp : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁)).card = 3 ^ (h - e) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_cube_eq hL hirr he heh
  have hq : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card = 3 ^ (h - e) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_cube_eq hL hirr he heh
  have hpq : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card
      = 3 ^ (h - e) := by
    have hset : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
        L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂))
        = Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
            L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' => h'.1, fun h1 => ⟨h1, dvd_sub_of_dvd_and hd h1⟩⟩
    rw [hset, hp]
  have hgood : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card
      = Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
          ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [hgood, hp, hq, hpq, hα] at hgen
  exact hgen

/-- 单模数双类局部因子（两陪集不交的情形）。 -/
theorem card_good_two_classes_diff {L c₁ c₂ : (ZMod 3)[X]} (hL : L.Monic)
    (hirr : Irreducible L) {e h : ℕ} (he : L.natDegree = e) (heh : e ≤ h)
    (hd : ¬ L ∣ c₁ - c₂) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      + 3 ^ (h - e) + 3 ^ (h - e) = 3 ^ h := by
  classical
  have hgen := card_good_two (α := Polynomial.degreeLT (ZMod 3) h)
    (fun A => L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁)
    (fun A => L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)
  have hα : Fintype.card (Polynomial.degreeLT (ZMod 3) h) = 3 ^ h := card_degreeLT h
  have hp : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁)).card = 3 ^ (h - e) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_cube_eq hL hirr he heh
  have hq : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card = 3 ^ (h - e) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_cube_eq hL hirr he heh
  have hpq : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card = 0 := by
    have hempty : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
        L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A _
      exact fun h' => hd (dvd_sub_of_both_dvd h'.1 h'.2)
    rw [hempty]
    simp
  have hgood : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card
      = Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
          ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c₂} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [hgood, hp, hq, hpq, hα] at hgen
  exact hgen

/-- 哥德巴赫两半在一个模数上的联合局部因子：`L ∣ F`（两坏类重合）。 -/
theorem card_good_PQ_same {L F B C : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L)
    {e h : ℕ} (he : L.natDegree = e) (heh : e ≤ h) (hd : L ∣ F) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)}
      + 3 ^ (h - e) + 3 ^ (h - e) = 3 ^ h + 3 ^ (h - e) := by
  classical
  have hdiff : L ∣ -(X * B ^ 3 + X ^ 2 * C ^ 3) - (F - X * B ^ 3 - X ^ 2 * C ^ 3) := by
    have heq : -(X * B ^ 3 + X ^ 2 * C ^ 3) - (F - X * B ^ 3 - X ^ 2 * C ^ 3) = -F := by
      ring
    rw [heq]
    exact dvd_neg.mpr hd
  have hkey := card_good_two_classes_same (L := L) (c₁ := -(X * B ^ 3 + X ^ 2 * C ^ 3))
    (c₂ := F - X * B ^ 3 - X ^ 2 * C ^ 3) hL hirr he heh hdiff
  have hiff : ∀ A : Polynomial.degreeLT (ZMod 3) h,
      (¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - -(X * B ^ 3 + X ^ 2 * C ^ 3) ∧
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3)) ↔
      (¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)) := by
    intro A
    have h1 : (A : (ZMod 3)[X]) ^ 3 - -(X * B ^ 3 + X ^ 2 * C ^ 3) =
        (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 := by ring
    have h2 : (¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3)) ↔
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) := by
      have he : (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3) =
          -(F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)) := by ring
      rw [he]
      simp only [dvd_neg]
    rw [h1, h2]
  have hcard : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - -(X * B ^ 3 + X ^ 2 * C ^ 3) ∧
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3)}
      = Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)} :=
    Nat.card_congr (Equiv.subtypeEquivRight hiff)
  rw [hcard] at hkey
  exact hkey

/-- 哥德巴赫两半在一个模数上的联合局部因子：`L ∤ F`（两坏类不交）。 -/
theorem card_good_PQ_diff {L F B C : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L)
    {e h : ℕ} (he : L.natDegree = e) (heh : e ≤ h) (hd : ¬ L ∣ F) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)}
      + 3 ^ (h - e) + 3 ^ (h - e) = 3 ^ h := by
  classical
  have hdiff : ¬ L ∣ -(X * B ^ 3 + X ^ 2 * C ^ 3) - (F - X * B ^ 3 - X ^ 2 * C ^ 3) := by
    have heq : -(X * B ^ 3 + X ^ 2 * C ^ 3) - (F - X * B ^ 3 - X ^ 2 * C ^ 3) = -F := by
      ring
    rw [heq, dvd_neg]
    exact hd
  have hkey := card_good_two_classes_diff (L := L) (c₁ := -(X * B ^ 3 + X ^ 2 * C ^ 3))
    (c₂ := F - X * B ^ 3 - X ^ 2 * C ^ 3) hL hirr he heh hdiff
  have hiff : ∀ A : Polynomial.degreeLT (ZMod 3) h,
      (¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - -(X * B ^ 3 + X ^ 2 * C ^ 3) ∧
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3)) ↔
      (¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)) := by
    intro A
    have h1 : (A : (ZMod 3)[X]) ^ 3 - -(X * B ^ 3 + X ^ 2 * C ^ 3) =
        (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 := by ring
    have h2 : (¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3)) ↔
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) := by
      have he : (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3) =
          -(F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)) := by ring
      rw [he]
      simp only [dvd_neg]
    rw [h1, h2]
  have hcard : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - -(X * B ^ 3 + X ^ 2 * C ^ 3) ∧
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - (F - X * B ^ 3 - X ^ 2 * C ^ 3)}
      = Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
        ¬ L ∣ F - ((A : (ZMod 3)[X]) ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)} :=
    Nat.card_congr (Equiv.subtypeEquivRight hiff)
  rw [hcard] at hkey
  exact hkey

-- 公理审计
#print axioms dvd_sub_of_both_dvd
#print axioms dvd_sub_of_dvd_and
#print axioms card_good_two_classes_same
#print axioms card_good_two_classes_diff
#print axioms card_good_PQ_same
#print axioms card_good_PQ_diff

end FormalDerivativeParity
