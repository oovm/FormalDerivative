import FormalDerivativeRiemann.KummerCubicBombieriBase

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的 Bombieri 基础模型：任意次数（逻辑块 S18）

把 S8b-1 的度数预算从 `deg D = 4` 推广到任意 `deg D = d`（`3 ∤ d`）。

关键观察：

* 对角三项 `A³`、`D·B³`、`D²·C³` 的次数分别为 `3a`、`d+3b`、`2d+3c`，
  模 `3` 的余数为 `0`、`d`、`2d`；`3 ∤ d` 时三者两两不同，故不抵消；
* 交叉项 `3·D·A·B·C` 的次数 `d+a+b+c` 严格小于三者最大值
  （`cross_degree_lt_gen`，`3 ∤ d` 是本质条件；`3 ∣ d` 时结论失效，
  与 L 因子多出平凡零点一致）。

于是 `normPoly_eq_zero_iff_gen`、`poleOrder_le_of_deg_le_gen` 对任意
`d % 3 ≠ 0` 成立，供后续 Bombieri–Stepanov 链（参数空间、极点阶记账）
按任意次数实例化。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-! ## 次数预算（任意 `d`） -/

/-- `(D·B³).natDegree = d + 3·deg B`（`deg D = d`）。 -/
theorem natDegree_D_mul_cube_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0) {B : F[X]}
    (hB : B ≠ 0) :
    (D * B ^ 3).natDegree = d + 3 * B.natDegree := by
  rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 3 hB), natDegree_cube hB, hD]

/-- `(D²·C³).natDegree = 2d + 3·deg C`（`deg D = d`）。 -/
theorem natDegree_D_sq_mul_cube_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0) {C : F[X]}
    (hC : C ≠ 0) :
    (D ^ 2 * C ^ 3).natDegree = 2 * d + 3 * C.natDegree := by
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hDsq : (D ^ 2).natDegree = 2 * D.natDegree := by
    rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0))]
  rw [Polynomial.natDegree_mul hD2 (pow_ne_zero 3 hC), hDsq, natDegree_cube hC, hD,
    mul_comm]

/-- **交叉项次数严格支配（任意 `d`，`3 ∤ d`）**：
`d + a + b + c < max (3a) (max (d+3b) (2d+3c))`。 -/
theorem cross_degree_lt_gen {d : ℕ} (hd : d % 3 ≠ 0) (a b c : ℕ) :
    d + a + b + c < max (3 * a) (max (d + 3 * b) (2 * d + 3 * c)) := by
  have hlt : d % 3 < 3 := Nat.mod_lt d (by norm_num)
  rcases le_total (max (d + 3 * b) (2 * d + 3 * c)) (3 * a) with h | h
  · rw [max_eq_left h]
    have hb : d + 3 * b ≤ 3 * a := le_trans (le_max_left _ _) h
    have hc : 2 * d + 3 * c ≤ 3 * a := le_trans (le_max_right _ _) h
    omega
  · rw [max_eq_right h]
    rcases le_total (2 * d + 3 * c) (d + 3 * b) with hbc | hbc
    · rw [max_eq_left hbc]
      omega
    · rw [max_eq_right hbc]
      omega

/-- **范数次数的上界（任意 `d`，`3 ∤ d`）**：
`≤ max (3·deg A) (d+3·deg B) (2d+3·deg C)`。 -/
theorem natDegree_normPoly_le_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    (u : CFunc3 D) :
    (normPoly u).natDegree ≤
      max (3 * u.A.natDegree) (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)) := by
  have hA3 : (u.A ^ 3).natDegree ≤ 3 * u.A.natDegree :=
    Polynomial.natDegree_pow_le (p := u.A) (n := 3)
  have hDB3 : (D * u.B ^ 3).natDegree ≤ d + 3 * u.B.natDegree := by
    calc (D * u.B ^ 3).natDegree ≤ D.natDegree + (u.B ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ d + 3 * u.B.natDegree := by
          have := Polynomial.natDegree_pow_le (p := u.B) (n := 3)
          omega
  have hD2C3 : (D ^ 2 * u.C ^ 3).natDegree ≤ 2 * d + 3 * u.C.natDegree := by
    calc (D ^ 2 * u.C ^ 3).natDegree ≤ (D ^ 2).natDegree + (u.C ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 2 * d + 3 * u.C.natDegree := by
          have h2 : (D ^ 2).natDegree ≤ 2 * D.natDegree :=
            Polynomial.natDegree_pow_le
          have h3 := Polynomial.natDegree_pow_le (p := u.C) (n := 3)
          omega
  have hcross : (3 * D * u.A * u.B * u.C).natDegree ≤
      max (3 * u.A.natDegree) (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)) := by
    have hdeg : (3 * D * u.A * u.B * u.C).natDegree ≤
        d + u.A.natDegree + u.B.natDegree + u.C.natDegree := by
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
    exact hdeg.trans (le_of_lt (cross_degree_lt_gen hd
      u.A.natDegree u.B.natDegree u.C.natDegree))
  have hdiag : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree ≤
      max (3 * u.A.natDegree) (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)) := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ((Polynomial.natDegree_add_le _ _).trans (max_le_max hA3 hDB3)).trans
        (max_le_max (le_refl _) (le_max_left _ _))
    · exact hD2C3.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdiag hcross)

/-- **极点阶上界（任意 `d`，`3 ∤ d`）**：分量次数满足预算时 `poleOrder u ≤ n`。 -/
theorem poleOrder_le_of_deg_le_gen {d n : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    {u : CFunc3 D}
    (hA : 3 * u.A.natDegree ≤ n) (hB : d + 3 * u.B.natDegree ≤ n)
    (hC : 2 * d + 3 * u.C.natDegree ≤ n) :
    poleOrder u ≤ n :=
  (natDegree_normPoly_le_gen hD hd u).trans (max_le hA (max_le hB hC))

/-- **交叉项的次数（任意 `d`）**：三个分量都非零、`3 ≠ 0` 时
`(3·D·A·B·C).natDegree = d + deg A + deg B + deg C`。 -/
theorem natDegree_cross_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0) (h3 : (3 : F) ≠ 0)
    {u : CFunc3 D} (hA : u.A ≠ 0) (hB : u.B ≠ 0) (hC : u.C ≠ 0) :
    (3 * D * u.A * u.B * u.C).natDegree
      = d + u.A.natDegree + u.B.natDegree + u.C.natDegree := by
  have h3poly : (3 : F[X]) ≠ 0 := by
    rw [show (3 : F[X]) = Polynomial.C (3 : F) from rfl, Polynomial.C_ne_zero]
    exact h3
  have h3D : (3 : F[X]) * D ≠ 0 := mul_ne_zero h3poly hD0
  have h3DA : (3 : F[X]) * D * u.A ≠ 0 := mul_ne_zero h3D hA
  have h3DAB : (3 : F[X]) * D * u.A * u.B ≠ 0 := mul_ne_zero h3DA hB
  rw [Polynomial.natDegree_mul h3DAB hC, Polynomial.natDegree_mul h3DA hB,
    Polynomial.natDegree_mul h3D hA, Polynomial.natDegree_mul h3poly hD0,
    show ((3 : F[X])).natDegree = 0 from by simp, hD]
  omega

/-- **范数等于零当且仅当函数为零（任意 `d`，`3 ∤ d`）**。 -/
theorem normPoly_eq_zero_iff_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0)
    (hd : d % 3 ≠ 0) (h3 : (3 : F) ≠ 0) (u : CFunc3 D) :
    normPoly u = 0 ↔ u.A = 0 ∧ u.B = 0 ∧ u.C = 0 := by
  constructor
  · intro h
    by_contra hne
    have hne' : u.A ≠ 0 ∨ u.B ≠ 0 ∨ u.C ≠ 0 := by
      by_cases hA : u.A = 0
      · by_cases hB : u.B = 0
        · by_cases hC : u.C = 0
          · exact absurd ⟨hA, hB, hC⟩ hne
          · exact Or.inr (Or.inr hC)
        · exact Or.inr (Or.inl hB)
      · exact Or.inl hA
    have hdiag : u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3 ≠ 0 :=
      add_three_ne_zero_of_ne
        (p := u.A ^ 3) (q := D * u.B ^ 3) (r := D ^ 2 * u.C ^ 3)
        (fun hp hq => by
          rw [natDegree_cube (A := u.A) (fun hA => hp (by simp [hA])),
            natDegree_D_mul_cube_gen hD hD0 (fun hB => hq (by simp [hB]))]
          intro heq
          have : d % 3 = 0 := by omega
          exact hd this)
        (fun hp hr => by
          rw [natDegree_cube (A := u.A) (fun hA => hp (by simp [hA])),
            natDegree_D_sq_mul_cube_gen hD hD0 (fun hC => hr (by simp [hC]))]
          intro heq
          have : d % 3 = 0 := by omega
          exact hd this)
        (fun hq hr => by
          rw [natDegree_D_mul_cube_gen hD hD0 (fun hB => hq (by simp [hB])),
            natDegree_D_sq_mul_cube_gen hD hD0 (fun hC => hr (by simp [hC]))]
          intro heq
          have : d % 3 = 0 := by omega
          exact hd this)
        (by
          rcases hne' with hA | hB | hC
          · exact Or.inl (pow_ne_zero 3 hA)
          · exact Or.inr (Or.inl (mul_ne_zero hD0 (pow_ne_zero 3 hB)))
          · exact Or.inr (Or.inr (mul_ne_zero (pow_ne_zero 2 hD0) (pow_ne_zero 3 hC))))
    by_cases hABC : u.A ≠ 0 ∧ u.B ≠ 0 ∧ u.C ≠ 0
    · obtain ⟨hA, hB, hC⟩ := hABC
      have hdiagdeg : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (3 * u.A.natDegree)
              (max (d + 3 * u.B.natDegree) (2 * d + 3 * u.C.natDegree)) := by
        have h12 : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_mul_cube_gen hD hD0 hB]
          intro heq
          have : d % 3 = 0 := by omega
          exact hd this
        have h13 : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_sq_mul_cube_gen hD hD0 hC]
          intro heq
          have : d % 3 = 0 := by omega
          exact hd this
        have h23 : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
          rw [natDegree_D_mul_cube_gen hD hD0 hB, natDegree_D_sq_mul_cube_gen hD hD0 hC]
          intro heq
          have : d % 3 = 0 := by omega
          exact hd this
        rw [natDegree_add_three_eq_max h12 h13 h23,
          natDegree_cube hA, natDegree_D_mul_cube_gen hD hD0 hB, natDegree_D_sq_mul_cube_gen hD hD0 hC]
      have hcrossdeg := natDegree_cross_gen hD hD0 h3 hA hB hC
      have heq : u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3
          = 3 * D * u.A * u.B * u.C := by
        have h' := h
        simp only [normPoly] at h'
        linear_combination h'
      have hdegEq : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = (3 * D * u.A * u.B * u.C).natDegree := by rw [heq]
      rw [hdiagdeg, hcrossdeg] at hdegEq
      exact (ne_of_lt (cross_degree_lt_gen hd _ _ _)) hdegEq.symm
    · have hABC' : u.A = 0 ∨ u.B = 0 ∨ u.C = 0 := by
        by_cases hA : u.A = 0
        · exact Or.inl hA
        · by_cases hB : u.B = 0
          · exact Or.inr (Or.inl hB)
          · by_cases hC : u.C = 0
            · exact Or.inr (Or.inr hC)
            · exact absurd ⟨hA, hB, hC⟩ hABC
      have hcross0 : 3 * D * u.A * u.B * u.C = 0 := by
        rcases hABC' with hA | hB | hC
        · simp [hA]
        · simp [hB]
        · simp [hC]
      have h' := h
      simp only [normPoly] at h'
      rw [hcross0, sub_zero] at h'
      exact hdiag h'
  · rintro ⟨hA, hB, hC⟩
    simp [normPoly, hA, hB, hC]

end CFunc3

end FormalDerivativeRiemann
