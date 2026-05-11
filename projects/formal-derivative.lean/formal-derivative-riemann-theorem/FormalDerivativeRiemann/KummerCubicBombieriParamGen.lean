import FormalDerivativeRiemann.KummerCubicBombieriBaseGen
import FormalDerivativeRiemann.KummerCubicBombieriAlg

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `y³ = D(x)` 的极点阶参数空间：任意次数（逻辑块 S19）

把 S8b-3a（`Param3`，`deg D = 4`）推广到任意 `deg D = d`（`3 ∤ d`）：

* `poleOrder_eq_max_of_ne_gen`：三分量非零时
  `poleOrder u = max (3a) (max (d+3b) (2d+3c))`；
* `three_mul_natDegree_le_poleOrder_gen` 等：分量次数下界；
* `Param3Gen F d t`：三个分量的加权次数预算
  `3·deg A ≤ t`、`d + 3·deg B ≤ t`、`2d + 3·deg C ≤ t`；
* `card_param3Gen`：`#(Param3Gen F d t) = q^(t − d + 2)`（`t ≥ 2d`）；
* `toCFunc` / `ofCFunc` / `poleOrder_toCFunc_le_gen`：参数与极点阶 `≤ t`
  的函数空间之间的往返。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- 交叉项的次数上界（任意 `d`）：`≤ d + deg A + deg B + deg C`。 -/
theorem natDegree_cross_le_gen {d : ℕ} (hD : D.natDegree = d) (u : CFunc3 D) :
    (3 * D * u.A * u.B * u.C).natDegree
      ≤ d + u.A.natDegree + u.B.natDegree + u.C.natDegree := by
  calc (3 * D * u.A * u.B * u.C).natDegree
      ≤ (3 * D * u.A * u.B).natDegree + u.C.natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((3 * D * u.A).natDegree + u.B.natDegree) + u.C.natDegree := by
        have := Polynomial.natDegree_mul_le (p := (3 : F[X]) * D * u.A) (q := u.B)
        omega
    _ ≤ (((3 : F[X]) * D).natDegree + u.A.natDegree) + u.B.natDegree + u.C.natDegree := by
        have := Polynomial.natDegree_mul_le (p := (3 : F[X]) * D) (q := u.A)
        omega
    _ ≤ ((D.natDegree + u.A.natDegree) + u.B.natDegree) + u.C.natDegree := by
        have := Polynomial.natDegree_mul_le (p := (3 : F[X])) (q := D)
        have h3 : ((3 : F[X])).natDegree = 0 := by simp
        omega
    _ = d + u.A.natDegree + u.B.natDegree + u.C.natDegree := by rw [hD]

/-- 三个分量都非零时，`poleOrder` 等于三个加权次数的最大值（任意 `d`，`3 ∤ d`）。 -/
theorem poleOrder_eq_max_of_ne_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
     {u : CFunc3 D}
    (hA : u.A ≠ 0) (hB : u.B ≠ 0) (hC : u.C ≠ 0) :
    poleOrder u = max (3 * u.A.natDegree)
      (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)) := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  have h1 : (u.A ^ 3).natDegree = 3 * u.A.natDegree := natDegree_cube hA
  have h2 : (D * u.B ^ 3).natDegree = d + 3 * u.B.natDegree :=
    natDegree_D_mul_cube_gen hD hD0 hB
  have h4 : (D ^ 2 * u.C ^ 3).natDegree = 2 * d + 3 * u.C.natDegree :=
    natDegree_D_sq_mul_cube_gen hD hD0 hC
  have h12 : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
    rw [h1, h2]
    intro heq
    exact hd (by omega)
  have h13 : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
    rw [h1, h4]
    intro heq
    exact hd (by omega)
  have h23 : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
    rw [h2, h4]
    intro heq
    exact hd (by omega)
  have hdiag : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
      = max (3 * u.A.natDegree)
          (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)) := by
    rw [natDegree_add_three_eq_max h12 h13 h23, h1, h2, h4]
  have hlt : (3 * D * u.A * u.B * u.C).natDegree
      < (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree := by
    rw [hdiag]
    exact lt_of_le_of_lt (natDegree_cross_le_gen hD u)
      (cross_degree_lt_gen hd _ _ _)
  rw [poleOrder, normPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdiag]

/-- **`A` 分量的次数下界（任意 `d`）**：`3·deg A ≤ poleOrder u`。 -/
theorem three_mul_natDegree_le_poleOrder_gen {d : ℕ} (hD : D.natDegree = d)
    (hd : d % 3 ≠ 0)  (u : CFunc3 D) :
    3 * u.A.natDegree ≤ poleOrder u := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  by_cases hA : u.A = 0
  · simp [hA]
  · by_cases hB : u.B = 0
    · by_cases hC : u.C = 0
      · have hnorm : normPoly u = u.A ^ 3 := by simp [normPoly, hB, hC]
        rw [poleOrder, hnorm, natDegree_cube hA]
      · have hnorm : normPoly u = u.A ^ 3 + D ^ 2 * u.C ^ 3 := by simp [normPoly, hB]
        have hne : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_sq_mul_cube_gen hD hD0 hC]
          intro heq
          exact hd (by omega)
        have hmax : (u.A ^ 3 + D ^ 2 * u.C ^ 3).natDegree
            = max (3 * u.A.natDegree) (2 * d + 3 * u.C.natDegree) := by
          rw [natDegree_add_eq_max_of_ne hne,
            natDegree_cube hA, natDegree_D_sq_mul_cube_gen hD hD0 hC]
        rw [poleOrder, hnorm, hmax]
        exact le_max_left _ _
    · by_cases hC : u.C = 0
      · have hnorm : normPoly u = u.A ^ 3 + D * u.B ^ 3 := by simp [normPoly, hC]
        have hne : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_mul_cube_gen hD hD0 hB]
          intro heq
          exact hd (by omega)
        have hmax : (u.A ^ 3 + D * u.B ^ 3).natDegree
            = max (3 * u.A.natDegree) (d + 3 * u.B.natDegree) := by
          rw [natDegree_add_eq_max_of_ne hne,
            natDegree_cube hA, natDegree_D_mul_cube_gen hD hD0 hB]
        rw [poleOrder, hnorm, hmax]
        exact le_max_left _ _
      · rw [poleOrder_eq_max_of_ne_gen hD hd hA hB hC]
        exact le_max_left _ _

/-- **`B` 分量的次数下界（任意 `d`，`B ≠ 0`）**：`d + 3·deg B ≤ poleOrder u`。 -/
theorem d_add_three_mul_natDegree_le_poleOrder_gen {d : ℕ} (hD : D.natDegree = d)
    (hd : d % 3 ≠ 0)  {u : CFunc3 D} (hB : u.B ≠ 0) :
    d + 3 * u.B.natDegree ≤ poleOrder u := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  by_cases hA : u.A = 0
  · by_cases hC : u.C = 0
    · have hnorm : normPoly u = D * u.B ^ 3 := by simp [normPoly, hA, hC]
      rw [poleOrder, hnorm, natDegree_D_mul_cube_gen hD hD0 hB]
    · have hnorm : normPoly u = D * u.B ^ 3 + D ^ 2 * u.C ^ 3 := by
        simp [normPoly, hA]
      have hne : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
        rw [natDegree_D_mul_cube_gen hD hD0 hB, natDegree_D_sq_mul_cube_gen hD hD0 hC]
        intro heq
        exact hd (by omega)
      have hmax : (D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_D_mul_cube_gen hD hD0 hB, natDegree_D_sq_mul_cube_gen hD hD0 hC]
      rw [poleOrder, hnorm, hmax]
      exact le_max_left _ _
  · by_cases hC : u.C = 0
    · have hnorm : normPoly u = u.A ^ 3 + D * u.B ^ 3 := by simp [normPoly, hC]
      have hne : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
        rw [natDegree_cube hA, natDegree_D_mul_cube_gen hD hD0 hB]
        intro heq
        exact hd (by omega)
      have hmax : (u.A ^ 3 + D * u.B ^ 3).natDegree
          = max (3 * u.A.natDegree) (d + 3 * u.B.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_cube hA, natDegree_D_mul_cube_gen hD hD0 hB]
      rw [poleOrder, hnorm, hmax]
      exact le_max_right _ _
    · rw [poleOrder_eq_max_of_ne_gen hD hd hA hB hC]
      exact le_trans (le_max_left (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree))
        (le_max_right (3 * u.A.natDegree)
          (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)))

/-- **`C` 分量的次数下界（任意 `d`，`C ≠ 0`）**：`2d + 3·deg C ≤ poleOrder u`。 -/
theorem two_d_add_three_mul_natDegree_le_poleOrder_gen {d : ℕ} (hD : D.natDegree = d)
    (hd : d % 3 ≠ 0)  {u : CFunc3 D} (hC : u.C ≠ 0) :
    2 * d + 3 * u.C.natDegree ≤ poleOrder u := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  by_cases hA : u.A = 0
  · by_cases hB : u.B = 0
    · have hnorm : normPoly u = D ^ 2 * u.C ^ 3 := by simp [normPoly, hA, hB]
      rw [poleOrder, hnorm, natDegree_D_sq_mul_cube_gen hD hD0 hC]
    · have hnorm : normPoly u = D * u.B ^ 3 + D ^ 2 * u.C ^ 3 := by
        simp [normPoly, hA]
      have hne : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
        rw [natDegree_D_mul_cube_gen hD hD0 hB, natDegree_D_sq_mul_cube_gen hD hD0 hC]
        intro heq
        exact hd (by omega)
      have hmax : (D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_D_mul_cube_gen hD hD0 hB, natDegree_D_sq_mul_cube_gen hD hD0 hC]
      rw [poleOrder, hnorm, hmax]
      exact le_max_right _ _
  · by_cases hB : u.B = 0
    · have hnorm : normPoly u = u.A ^ 3 + D ^ 2 * u.C ^ 3 := by simp [normPoly, hB]
      have hne : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
        rw [natDegree_cube hA, natDegree_D_sq_mul_cube_gen hD hD0 hC]
        intro heq
        exact hd (by omega)
      have hmax : (u.A ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (3 * u.A.natDegree) (2 * d + 3 * u.C.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_cube hA, natDegree_D_sq_mul_cube_gen hD hD0 hC]
      rw [poleOrder, hnorm, hmax]
      exact le_max_right _ _
    · rw [poleOrder_eq_max_of_ne_gen hD hd hA hB hC]
      exact le_trans (le_max_right (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree))
        (le_max_right (3 * u.A.natDegree)
          (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)))

end CFunc3

/-! ## 参数空间 `Param3Gen` -/

/-- 极点阶参数空间（任意 `d`）：三个分量的加权次数预算。 -/
structure Param3Gen (F : Type*) [Semiring F] (d t : ℕ) where
  a : Polynomial.degreeLT F (t / 3 + 1)
  b : Polynomial.degreeLT F ((t - d) / 3 + 1)
  c : Polynomial.degreeLT F ((t - 2 * d) / 3 + 1)

namespace Param3Gen

variable {d t : ℕ}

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
def param3GenEquiv (d t : ℕ) : Param3Gen F d t ≃
    (Polynomial.degreeLT F (t / 3 + 1) × Polynomial.degreeLT F ((t - d) / 3 + 1)
      × Polynomial.degreeLT F ((t - 2 * d) / 3 + 1)) where
  toFun p := (p.a, (p.b, p.c))
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype (Param3Gen F d t) :=
  Fintype.ofEquiv
    (Polynomial.degreeLT F (t / 3 + 1) × Polynomial.degreeLT F ((t - d) / 3 + 1)
      × Polynomial.degreeLT F ((t - 2 * d) / 3 + 1))
    (param3GenEquiv d t).symm

/-- 三个分量维数之和：`t − d + 2`（亏格 `d−1` 的亏量；`3 ∤ d`）。 -/
theorem dims_sum_gen (hd : d % 3 ≠ 0) (ht : 2 * d ≤ t) :
    t / 3 + 1 + ((t - d) / 3 + 1) + ((t - 2 * d) / 3 + 1) = t - d + 2 := by
  have htd : d ≤ t := by omega
  have e1 : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
  have e2 : 3 * ((t - d) / 3) + (t - d) % 3 = t - d := Nat.div_add_mod (t - d) 3
  have e3 : 3 * ((t - 2 * d) / 3) + (t - 2 * d) % 3 = t - 2 * d :=
    Nat.div_add_mod (t - 2 * d) 3
  have m1 : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have m2 : (t - d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have m3 : (t - 2 * d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hsub : t - (t - d) = d := Nat.sub_sub_self htd
  have r12 : t % 3 ≠ (t - d) % 3 := by
    intro h
    have hdvd : 3 ∣ d := by
      have hle : (t - d) / 3 ≤ t / 3 := Nat.div_le_div_right (Nat.sub_le t d)
      refine ⟨t / 3 - (t - d) / 3, ?_⟩
      rw [Nat.mul_sub]
      omega
    exact hd (Nat.mod_eq_zero_of_dvd hdvd)
  have r13 : t % 3 ≠ (t - 2 * d) % 3 := by
    intro h
    have hdvd : 3 ∣ 2 * d := by
      have hle : (t - 2 * d) / 3 ≤ t / 3 := Nat.div_le_div_right (Nat.sub_le t (2 * d))
      refine ⟨t / 3 - (t - 2 * d) / 3, ?_⟩
      rw [Nat.mul_sub]
      omega
    have h2 : (2 * d) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    exact hd (by omega)
  have r23 : (t - d) % 3 ≠ (t - 2 * d) % 3 := by
    intro h
    have hdvd : 3 ∣ d := by
      have hle : (t - 2 * d) / 3 ≤ (t - d) / 3 := Nat.div_le_div_right (by omega)
      refine ⟨(t - d) / 3 - (t - 2 * d) / 3, ?_⟩
      rw [Nat.mul_sub]
      omega
    exact hd (Nat.mod_eq_zero_of_dvd hdvd)
  have hS : t % 3 + (t - d) % 3 + (t - 2 * d) % 3 = 3 := by omega
  omega

/-- **参数空间的基数**：`#(Param3Gen F d t) = q^(t−d+2)`（`3 ∤ d`、`t ≥ 2d`）。 -/
theorem card_param3Gen (hd : d % 3 ≠ 0) (ht : 2 * d ≤ t) :
    Fintype.card (Param3Gen F d t) = Fintype.card F ^ (t - d + 2) := by
  rw [Fintype.card_congr (param3GenEquiv (F := F) d t)]
  simp only [Fintype.card_prod, card_degreeLT, ← pow_add]
  have hexp : t / 3 + 1 + ((t - d) / 3 + 1 + ((t - 2 * d) / 3 + 1)) = t - d + 2 := by
    rw [← add_assoc]
    exact dims_sum_gen hd ht
  rw [hexp]

end Finite

/-- 参数对应的仿射函数 `A + yB + y²C`。 -/
noncomputable def toCFunc (D : F[X]) (b : Param3Gen F d t) : CFunc3 D :=
  ⟨(b.a : F[X]), (b.b : F[X]), (b.c : F[X])⟩

/-- 极点阶不超过 `P` 时 `A` 分量落在 `degreeLT (P/3+1)`（任意 `d`）。 -/
theorem mem_a {D : F[X]} {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
     {P : ℕ} {u : CFunc3 D} (h : CFunc3.poleOrder u ≤ P) :
    u.A ∈ Polynomial.degreeLT F (P / 3 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hA : u.A = 0
  · rw [hA, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hA).mp (by
      have h2 := CFunc3.three_mul_natDegree_le_poleOrder_gen hD hd u
      have h3 : u.A.natDegree ≤ P / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega)

/-- 极点阶不超过 `P`（`P ≥ d`）时 `B` 分量落在 `degreeLT ((P−d)/3+1)`。 -/
theorem mem_b {D : F[X]} {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
     {P : ℕ} (hP : d ≤ P) {u : CFunc3 D}
    (h : CFunc3.poleOrder u ≤ P) :
    u.B ∈ Polynomial.degreeLT F ((P - d) / 3 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hB : u.B = 0
  · rw [hB, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hB).mp (by
      have h2 := CFunc3.d_add_three_mul_natDegree_le_poleOrder_gen hD hd hB
      have h3 : u.B.natDegree ≤ (P - d) / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega)

/-- 极点阶不超过 `P`（`P ≥ 2d`）时 `C` 分量落在 `degreeLT ((P−2d)/3+1)`。 -/
theorem mem_c {D : F[X]} {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
     {P : ℕ} (hP : 2 * d ≤ P) {u : CFunc3 D}
    (h : CFunc3.poleOrder u ≤ P) :
    u.C ∈ Polynomial.degreeLT F ((P - 2 * d) / 3 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hC : u.C = 0
  · rw [hC, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hC).mp (by
      have h2 := CFunc3.two_d_add_three_mul_natDegree_le_poleOrder_gen hD hd hC
      have h3 : u.C.natDegree ≤ (P - 2 * d) / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega)

/-- 从仿射函数读取低次部分。 -/
noncomputable def ofCFunc {D : F[X]} {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
     (P : ℕ) (hP : 2 * d ≤ P)
    (u : CFunc3 D) (h : CFunc3.poleOrder u ≤ P) : Param3Gen F d P :=
  ⟨⟨u.A, mem_a hD hd h⟩, ⟨u.B, mem_b hD hd (by omega) h⟩,
    ⟨u.C, mem_c hD hd hP h⟩⟩

/-- 低次部分重构原函数。 -/
theorem toCFunc_ofCFunc {D : F[X]} {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
     (P : ℕ) (hP : 2 * d ≤ P)
    (u : CFunc3 D) (h : CFunc3.poleOrder u ≤ P) :
    (ofCFunc hD hd P hP u h).toCFunc D = u := rfl

/-- `toCFunc` 是单射。 -/
theorem toCFunc_injective (D : F[X]) :
    Function.Injective (toCFunc (F := F) (d := d) (t := t) D) := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h1 : (a1 : F[X]) = (a2 : F[X]) := congrArg CFunc3.A h
  have h2 : (b1 : F[X]) = (b2 : F[X]) := congrArg CFunc3.B h
  have h3 : (c1 : F[X]) = (c2 : F[X]) := congrArg CFunc3.C h
  rw [Subtype.ext h1, Subtype.ext h2, Subtype.ext h3]

/-- 参数对应的函数极点阶不超过 `t`（`3 ∤ d`、`t ≥ 2d`）。 -/
theorem poleOrder_toCFunc_le {D : F[X]} {d : ℕ} (hD : D.natDegree = d)
    (hd : d % 3 ≠ 0)  (ht : 2 * d ≤ t)
    (b : Param3Gen F d t) :
    CFunc3.poleOrder (b.toCFunc D) ≤ t := by
  refine CFunc3.poleOrder_le_of_deg_le_gen hD hd ?_ ?_ ?_
  · show 3 * (b.a : F[X]).natDegree ≤ t
    have hb : (b.a : F[X]).natDegree < t / 3 + 1 := by
      by_cases h0 : (b.a : F[X]) = 0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.a.2)
    have h2 : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
    omega
  · show d + 3 * (b.b : F[X]).natDegree ≤ t
    have hb : (b.b : F[X]).natDegree < (t - d) / 3 + 1 := by
      by_cases h0 : (b.b : F[X]) = 0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.b.2)
    have h2 : 3 * ((t - d) / 3) ≤ t - d := Nat.mul_div_le (t - d) 3
    omega
  · show 2 * d + 3 * (b.c : F[X]).natDegree ≤ t
    have hb : (b.c : F[X]).natDegree < (t - 2 * d) / 3 + 1 := by
      by_cases h0 : (b.c : F[X]) = 0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.c.2)
    have h2 : 3 * ((t - 2 * d) / 3) ≤ t - 2 * d := Nat.mul_div_le (t - 2 * d) 3
    omega

end Param3Gen

end FormalDerivativeRiemann
