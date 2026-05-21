import FormalDerivativeRiemann.KummerCubicBombieriVanishingGen
import FormalDerivativeRiemann.KummerCubicBombieriCount

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的点计数上界：任意次数（逻辑块 S28）

把 S8b-4a 的 `pointCount_le` 从 `deg D = 4` 推广到任意 `deg D = d`（`3 ∤ d`）：

若 `W ≠ 0` 且 `W` 在全部曲线点 `{(x,y) : y³ = D(x)}` 上消失，则

`#{(x,y) : y³ = D(x)} ≤ poleOrder W + d`。

证明结构照搬：三点纤维处 `W` 的三个分量全为零（Vandermonde），
故三点纤维数 ≤ 某非零分量的零点数 ≤ `deg P`；单点纤维只可能在
`D(x) = 0` 处出现，至多 `d` 个。与 `d = 4` 的差别仅是常数
`4 ↦ d`、`8 ↦ 2d`（分量次数下界换成 S19 的 `_gen` 版本）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace CFunc3

variable {D : F[X]}

/-- **点计数上界（任意 `d`）**：若 `W ≠ 0` 且 `W` 在全部曲线点上消失，则
`#{(x,y) : y³ = D(x)} ≤ poleOrder W + d`。 -/
theorem pointCount_le_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    {W : CFunc3 D} (hW : W ≠ 0)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)
    (hvan : ∀ x y : F, y ^ 3 = D.eval x → CFunc3.eval W x y = 0) :
    (Finset.univ.filter (fun p : F × F => p.2 ^ 3 = D.eval p.1)).card
      ≤ CFunc3.poleOrder W + d := by
  classical
  set S := Finset.univ.filter (fun p : F × F => p.2 ^ 3 = D.eval p.1) with hS
  -- 按第一坐标分层
  have hsplit : S.card
      = ∑ x : F, (S.filter (fun p : F × F => p.1 = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)]
  -- 层与纤维等势
  have hfib_eq : ∀ x : F, (S.filter (fun p : F × F => p.1 = x)).card
      = (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
    intro x
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_filter] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp.2]
      exact hp.1
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter, hS, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hy.2⟩, rfl⟩
  -- 逐 `x` 的上界
  have hpoint : ∀ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card
      ≤ 3 * (if (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3
          then 1 else 0)
        + (if D.eval x = 0 then 1 else 0) := by
    intro x
    set fib := Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) with hfibx
    rcases fiber_card D x hω h3F with h | h | h
    · rw [h]
      split <;> split <;> omega
    · rw [h, if_neg (by norm_num : (1 : ℕ) ≠ 3)]
      have hDx := fiber_card_eq_one_imp hω h3F h
      rw [if_pos hDx]
    · rw [h, if_pos rfl]
      split <;> omega
  -- 求和装配
  have hsum_le : S.card
      ≤ 3 * (Finset.univ.filter (fun x : F =>
            (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
        + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := by
    calc S.card = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
          rw [hsplit]
          exact Finset.sum_congr rfl (fun x _ => hfib_eq x)
      _ ≤ ∑ x : F, (3 * (if (Finset.univ.filter (fun y : F =>
              y ^ 3 = D.eval x)).card = 3 then 1 else 0)
            + (if D.eval x = 0 then 1 else 0)) :=
          Finset.sum_le_sum (fun x _ => hpoint x)
      _ = 3 * (Finset.univ.filter (fun x : F =>
              (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
            + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_boole _ _
          · exact Finset.sum_boole _ _
  -- 三点纤维处三个分量全零
  have hvan3 : ∀ x : F,
      (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3 →
      W.A.eval x = 0 ∧ W.B.eval x = 0 ∧ W.C.eval x = 0 := by
    intro x hx
    obtain ⟨y₁, y₂, y₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hx
    have hy1 : y₁ ^ 3 = D.eval x := by
      have hm : y₁ ∈ Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    have hy2 : y₂ ^ 3 = D.eval x := by
      have hm : y₂ ∈ Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    have hy3 : y₃ ^ 3 = D.eval x := by
      have hm : y₃ ∈ Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    exact components_eq_zero_of_three_points ⟨h12, h13, h23⟩ hy1 hy2 hy3
      (hvan x y₁ hy1) (hvan x y₂ hy2) (hvan x y₃ hy3)
  -- `W ≠ 0` ⇒ 某分量非零，且三次纤维数 ≤ 该分量零点数
  have hcomp : ∃ P : F[X], P ≠ 0 ∧ 3 * P.natDegree ≤ CFunc3.poleOrder W ∧
      (Finset.univ.filter (fun x : F =>
        (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
        ≤ (Finset.univ.filter (fun x : F => P.eval x = 0)).card := by
    have habc : W.A ≠ 0 ∨ W.B ≠ 0 ∨ W.C ≠ 0 := by
      by_contra h
      push_neg at h
      exact hW (CFunc3.ext h.1 h.2.1 h.2.2)
    have hfilter_le : ∀ P : F[X],
        (∀ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3 →
          P.eval x = 0) →
        (Finset.univ.filter (fun x : F =>
          (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
          ≤ (Finset.univ.filter (fun x : F => P.eval x = 0)).card := by
      intro P hP
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hP x hx.2⟩
    rcases habc with hA | hB | hC
    · exact ⟨W.A, hA, CFunc3.three_mul_natDegree_le_poleOrder_gen hD hd W,
        hfilter_le W.A (fun x hx => (hvan3 x hx).1)⟩
    · exact ⟨W.B, hB, by
        have hd4 := CFunc3.d_add_three_mul_natDegree_le_poleOrder_gen hD hd hB
        omega,
        hfilter_le W.B (fun x hx => (hvan3 x hx).2.1)⟩
    · exact ⟨W.C, hC, by
        have hd8 := CFunc3.two_d_add_three_mul_natDegree_le_poleOrder_gen hD hd hC
        omega,
        hfilter_le W.C (fun x hx => (hvan3 x hx).2.2)⟩
  obtain ⟨P, hPne, hPdeg, hPzero⟩ := hcomp
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  have hProot : (Finset.univ.filter (fun x : F => P.eval x = 0)).card ≤ P.natDegree :=
    rootCount_le_natDegree P hPne
  have hDroot : (Finset.univ.filter (fun x : F => D.eval x = 0)).card ≤ d := by
    have := rootCount_le_natDegree D hD0
    rw [hD] at this
    exact this
  calc S.card ≤ 3 * (Finset.univ.filter (fun x : F =>
          (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
        + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := hsum_le
    _ ≤ 3 * (Finset.univ.filter (fun x : F => P.eval x = 0)).card
        + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := by
        have := Nat.mul_le_mul_left 3 hPzero
        omega
    _ ≤ 3 * P.natDegree + d := by
        have := Nat.mul_le_mul_left 3 hProot
        omega
    _ ≤ CFunc3.poleOrder W + d := by omega

end CFunc3

end FormalDerivativeRiemann
