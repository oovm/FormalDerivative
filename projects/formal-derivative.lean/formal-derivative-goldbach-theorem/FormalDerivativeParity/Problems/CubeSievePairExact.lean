import FormalDerivativeParity.Problems.CubeSieveCRT

/-!
# 两个互素模数的精确筛法公式

`CubeSievePair`／`CubeSieveCRT` 给出单模数与乘积模数的精确坏类计数。本模块把它们
代入二阶容斥恒等式，得到**精确**的两素数筛法公式：

* `card_good_two`：一般有限集上，避开两个子集并的基数满足
  `#good + #B₁ + #B₂ = #univ + #(B₁ ∩ B₂)`；
* `card_good_pair_add`：对两个不同的首一不可约模 `L₁, L₂`（`deg L_i = e_i`，`e₁ + e₂ ≤ h`），
  `# {A : deg A < h | L₁ ∤ A³ - c₁ ∧ L₂ ∤ A³ - c₂} + 3^(h-e₁) + 3^(h-e₂)
     = 3^h + 3^(h-e₁-e₂)`，

即局部密度相乘：`#good = 3^h (1 - 3^{-e₁}) (1 - 3^{-e₂})`。
这是筛法第一次取到等式（而不是上界），后续高阶容斥可据此逐级展开。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 有限集上避开两个子集并的容斥恒等式（加法形式，避免截断减法）。 -/
theorem card_good_two {α : Type*} [Fintype α] [DecidableEq α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (fun x => ¬ p x ∧ ¬ q x)).card
        + (Finset.univ.filter p).card + (Finset.univ.filter q).card
      = Fintype.card α + (Finset.univ.filter (fun x => p x ∧ q x)).card := by
  classical
  have hgood : Finset.univ.filter (fun x => ¬ p x ∧ ¬ q x)
      = Finset.univ \ (Finset.univ.filter p ∪ Finset.univ.filter q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  have h1 : (Finset.univ \ (Finset.univ.filter p ∪ Finset.univ.filter q)).card
      + (Finset.univ.filter p ∪ Finset.univ.filter q).card = Fintype.card α := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have h2 : (Finset.univ.filter p ∪ Finset.univ.filter q).card
      + (Finset.univ.filter (fun x => p x ∧ q x)).card
      = (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
    rw [← Finset.card_union_add_card_inter (Finset.univ.filter p) (Finset.univ.filter q)]
    have hset : Finset.univ.filter (fun x => p x ∧ q x)
        = Finset.univ.filter p ∩ Finset.univ.filter q := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset]
  rw [hgood]
  omega

/-- 两个互素模数的精确筛法：`#good + 3^(h-e₁) + 3^(h-e₂) = 3^h + 3^(h-e₁-e₂)`。 -/
theorem card_good_pair_add {L₁ L₂ c₁ c₂ : (ZMod 3)[X]} (h₁ : L₁.Monic) (hirr₁ : Irreducible L₁)
    (h₂ : L₂.Monic) (hirr₂ : Irreducible L₂) (hneL : L₁ ≠ L₂) {e₁ e₂ h : ℕ}
    (he₁ : L₁.natDegree = e₁) (he₂ : L₂.natDegree = e₂) (hsum : e₁ + e₂ ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      + 3 ^ (h - e₁) + 3 ^ (h - e₂) = 3 ^ h + 3 ^ (h - (e₁ + e₂)) := by
  classical
  have hgen := card_good_two (α := Polynomial.degreeLT (ZMod 3) h)
    (fun A => L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁)
    (fun A => L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)
  have hα : Fintype.card (Polynomial.degreeLT (ZMod 3) h) = 3 ^ h := card_degreeLT h
  have hcard₁ : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁)).card = 3 ^ (h - e₁) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_cube_eq h₁ hirr₁ he₁ (by omega)
  have hcard₂ : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card = 3 ^ (h - e₂) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_cube_eq h₂ hirr₂ he₂ (by omega)
  have hmono : ∀ L ∈ ({L₁, L₂} : Finset (ZMod 3)[X]), L.Monic := by
    intro L hL
    rcases Finset.mem_insert.mp hL with rfl | hL
    · exact h₁
    · rw [Finset.mem_singleton.mp hL]
      exact h₂
  have hirr : ∀ L ∈ ({L₁, L₂} : Finset (ZMod 3)[X]), Irreducible L := by
    intro L hL
    rcases Finset.mem_insert.mp hL with rfl | hL
    · exact hirr₁
    · rw [Finset.mem_singleton.mp hL]
      exact hirr₂
  have hsum2 : (∑ L ∈ ({L₁, L₂} : Finset (ZMod 3)[X]), L.natDegree) ≤ h := by
    rw [Finset.sum_insert (by simp [hneL]), Finset.sum_singleton, he₁, he₂]
    exact hsum
  have hprod := card_bad_cube_prod hmono hirr
    (fun L => if L = L₁ then c₁ else c₂) hsum2
  rw [Finset.sum_insert (by simp [hneL]), Finset.sum_singleton, he₁, he₂] at hprod
  have hboth : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      = 3 ^ (h - (e₁ + e₂)) := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight (fun A => ?_))).trans hprod
    constructor
    · intro hcon L hL
      rcases Finset.mem_insert.mp hL with rfl | hL'
      · simpa using hcon.1
      · rw [Finset.mem_singleton.mp hL']
        simpa [hneL, Ne.symm hneL] using hcon.2
    · intro hcon
      exact ⟨by simpa using hcon L₁ (by simp),
        by simpa [hneL, Ne.symm hneL] using hcon L₂ (by simp)⟩
  have hcardboth : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card
      = 3 ^ (h - (e₁ + e₂)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hboth
  have hgood : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
      ¬ L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂)).card
      = Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ¬ L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ ¬ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [hgood, hcard₁, hcard₂, hcardboth, hα] at hgen
  exact hgen

-- 公理审计
#print axioms card_good_two
#print axioms card_good_pair_add

end FormalDerivativeParity
