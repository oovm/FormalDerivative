import FormalDerivativeRiemann.KummerCubicBombieriFrob

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的极点阶参数空间（逻辑块 S8b-3a）

曲线 `y³ = D(x)`（`deg D = 4`，亏格 `3`）上，极点阶 `≤ t` 的函数空间维数为
`t + 1 − 3 = t − 2`。本文件把它参数化为

`Param3 F t = degreeLT (t/3 + 1) × degreeLT ((t−4)/3 + 1) × degreeLT ((t−8)/3 + 1)`，

即 `A + yB + y²C` 的三个分量分别满足 `3·deg A ≤ t`、`4 + 3·deg B ≤ t`、
`8 + 3·deg C ≤ t`。主要结论：

* `card_param3`：`#(Param3 F t) = q^(t−2)`（`t ≥ 8`）；
* `poleOrder_toCFunc_le`：参数对应的函数极点阶 `≤ t`；
* `toCFunc_ofCFunc`：极点阶 `≤ P` 的函数都可以读回 `Param3 F P`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

/-- 极点阶参数空间：三个分量的加权次数预算。 -/
structure Param3 (F : Type*) [Semiring F] (t : ℕ) where
  a : Polynomial.degreeLT F (t / 3 + 1)
  b : Polynomial.degreeLT F ((t - 4) / 3 + 1)
  c : Polynomial.degreeLT F ((t - 8) / 3 + 1)

namespace Param3

variable {t : ℕ}

section Finite

variable [Fintype F]

/-- `degreeLT` 的有限性。 -/
noncomputable instance instFintypeDegreeLT (n : ℕ) : Fintype (Polynomial.degreeLT F n) :=
  Fintype.ofEquiv (Fin n → F) (Polynomial.degreeLTEquiv F n).toEquiv.symm

/-- `degreeLT` 的基数：`q^n`。 -/
theorem card_degreeLT (n : ℕ) :
    Fintype.card (Polynomial.degreeLT F n) = Fintype.card F ^ n := by
  have h := Fintype.card_congr (Polynomial.degreeLTEquiv F n).toEquiv
  simpa [Fintype.card_fun] using h

/-- 参数空间与三个 `degreeLT` 乘积的等价。 -/
def param3Equiv (t : ℕ) : Param3 F t ≃
    (Polynomial.degreeLT F (t / 3 + 1) × Polynomial.degreeLT F ((t - 4) / 3 + 1)
      × Polynomial.degreeLT F ((t - 8) / 3 + 1)) where
  toFun p := (p.a, (p.b, p.c))
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype (Param3 F t) :=
  Fintype.ofEquiv
    (Polynomial.degreeLT F (t / 3 + 1) × Polynomial.degreeLT F ((t - 4) / 3 + 1)
      × Polynomial.degreeLT F ((t - 8) / 3 + 1))
    (param3Equiv t).symm

/-- 三个分量维数之和：`t − 2`（亏格 `3` 的亏量）。 -/
theorem dims_sum (ht : 8 ≤ t) :
    t / 3 + 1 + ((t - 4) / 3 + 1) + ((t - 8) / 3 + 1) = t - 2 := by
  omega

/-- **参数空间的基数**：`#(Param3 F t) = q^(t−2)`（`t ≥ 8`）。 -/
theorem card_param3 (ht : 8 ≤ t) :
    Fintype.card (Param3 F t) = Fintype.card F ^ (t - 2) := by
  rw [Fintype.card_congr (param3Equiv (F := F) t)]
  simp only [Fintype.card_prod, card_degreeLT, ← pow_add]
  have hexp : t / 3 + 1 + ((t - 4) / 3 + 1 + ((t - 8) / 3 + 1)) = t - 2 := by
    omega
  rw [hexp]

end Finite

/-- 参数对应的仿射函数 `A + yB + y²C`。 -/
noncomputable def toCFunc (D : F[X]) (b : Param3 F t) : CFunc3 D :=
  ⟨(b.a : F[X]), (b.b : F[X]), (b.c : F[X])⟩

/-- 极点阶不超过 `P` 时 `A` 分量落在 `degreeLT (P/3+1)`。 -/
theorem mem_a {D : F[X]} (hD : D.natDegree = 4) {P : ℕ} {u : CFunc3 D}
    (h : CFunc3.poleOrder u ≤ P) :
    u.A ∈ Polynomial.degreeLT F (P / 3 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hA : u.A = 0
  · rw [hA, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hA).mp (by
      have h2 := CFunc3.three_mul_natDegree_le_poleOrder hD u
      have h3 : u.A.natDegree ≤ P / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega)

/-- 极点阶不超过 `P`（`P ≥ 4`）时 `B` 分量落在 `degreeLT ((P−4)/3+1)`。 -/
theorem mem_b {D : F[X]} (hD : D.natDegree = 4) {P : ℕ} (hP : 4 ≤ P) {u : CFunc3 D}
    (h : CFunc3.poleOrder u ≤ P) :
    u.B ∈ Polynomial.degreeLT F ((P - 4) / 3 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hB : u.B = 0
  · rw [hB, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hB).mp (by
      have h2 := CFunc3.four_add_three_mul_natDegree_le_poleOrder hD hB
      have h3 : u.B.natDegree ≤ (P - 4) / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega)

/-- 极点阶不超过 `P`（`P ≥ 8`）时 `C` 分量落在 `degreeLT ((P−8)/3+1)`。 -/
theorem mem_c {D : F[X]} (hD : D.natDegree = 4) {P : ℕ} (hP : 8 ≤ P) {u : CFunc3 D}
    (h : CFunc3.poleOrder u ≤ P) :
    u.C ∈ Polynomial.degreeLT F ((P - 8) / 3 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hC : u.C = 0
  · rw [hC, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hC).mp (by
      have h2 := CFunc3.eight_add_three_mul_natDegree_le_poleOrder hD hC
      have h3 : u.C.natDegree ≤ (P - 8) / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega)

/-- 从仿射函数读取低次部分。 -/
noncomputable def ofCFunc {D : F[X]} (hD : D.natDegree = 4) (P : ℕ) (hP8 : 8 ≤ P)
    (u : CFunc3 D) (h : CFunc3.poleOrder u ≤ P) : Param3 F P :=
  ⟨⟨u.A, mem_a hD h⟩, ⟨u.B, mem_b hD (by omega) h⟩, ⟨u.C, mem_c hD hP8 h⟩⟩

/-- 低次部分重构原函数。 -/
theorem toCFunc_ofCFunc {D : F[X]} (hD : D.natDegree = 4) (P : ℕ) (hP8 : 8 ≤ P)
    (u : CFunc3 D) (h : CFunc3.poleOrder u ≤ P) :
    (ofCFunc hD P hP8 u h).toCFunc D = u := rfl

/-- `toCFunc` 是单射。 -/
theorem toCFunc_injective (D : F[X]) :
    Function.Injective (toCFunc (F := F) (t := t) D) := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h1 : (a1 : F[X]) = (a2 : F[X]) := congrArg CFunc3.A h
  have h2 : (b1 : F[X]) = (b2 : F[X]) := congrArg CFunc3.B h
  have h3 : (c1 : F[X]) = (c2 : F[X]) := congrArg CFunc3.C h
  rw [Subtype.ext h1, Subtype.ext h2, Subtype.ext h3]

/-- 参数对应的函数极点阶不超过 `t`（`t ≥ 8`）。 -/
theorem poleOrder_toCFunc_le {D : F[X]} (hD : D.natDegree = 4) (ht : 8 ≤ t)
    (b : Param3 F t) :
    CFunc3.poleOrder (b.toCFunc D) ≤ t := by
  refine CFunc3.poleOrder_le_of_deg_le hD ?_ ?_ ?_
  · show 3 * (b.a : F[X]).natDegree ≤ t
    have hb : (b.a : F[X]).natDegree < t / 3 + 1 := by
      by_cases h0 : (b.a : F[X]) = 0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.a.2)
    have h2 : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
    omega
  · show 4 + 3 * (b.b : F[X]).natDegree ≤ t
    have hb : (b.b : F[X]).natDegree < (t - 4) / 3 + 1 := by
      by_cases h0 : (b.b : F[X]) = 0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.b.2)
    have h2 : 3 * ((t - 4) / 3) ≤ t - 4 := Nat.mul_div_le (t - 4) 3
    omega
  · show 8 + 3 * (b.c : F[X]).natDegree ≤ t
    have hb : (b.c : F[X]).natDegree < (t - 8) / 3 + 1 := by
      by_cases h0 : (b.c : F[X]) = 0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.c.2)
    have h2 : 3 * ((t - 8) / 3) ≤ t - 8 := Nat.mul_div_le (t - 8) 3
    omega

end Param3

end FormalDerivativeRiemann
