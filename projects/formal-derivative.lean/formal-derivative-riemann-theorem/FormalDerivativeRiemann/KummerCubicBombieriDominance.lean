import FormalDerivativeRiemann.KummerCubicBombieriExistence

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的严格支配引理（逻辑块 S8b-3d2）

若 `poleOrder v < poleOrder u`，则 `poleOrder (u + v) = poleOrder u`。

证明用范数极化 `N(u+v) = N(u) + N(v) + R`，交叉项 `R` 的 12 个单项都满足
"三个加权次数之和不小于最大者"，且至少一个因子来自 `v`（界 `≤ Pv < Pu`），
故 `deg R < Pu`。本文件含四个纯算术助手与主引理。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-! ## 纯算术助手 -/

/-- `3x ≤ Px`、`3y ≤ Py` 且 `Px, Py ≤ Pu`、其一 `≤ Pv < Pu` ⇒ `2x + y < Pu`。 -/
theorem two_mul_add_lt_gen (Pu Pv x y : ℕ)
    (hx : 3 * x ≤ Pu ∨ 3 * x ≤ Pv) (hy : 3 * y ≤ Pu ∨ 3 * y ≤ Pv)
    (hsome : 3 * x ≤ Pv ∨ 3 * y ≤ Pv) (hlt : Pv < Pu) : 2 * x + y < Pu := by
  have h3 : 3 * (2 * x + y) < 3 * Pu := by
    rw [show 3 * (2 * x + y) = 2 * (3 * x) + 3 * y by ring]
    rcases hsome with hs | hs <;> omega
  omega

/-- `4+3x ≤ Px`、`4+3y ≤ Py` 且 `Px, Py ≤ Pu`、其一 `≤ Pv < Pu` ⇒ `4+2x+y < Pu`。 -/
theorem four_add_two_mul_add_lt_gen (Pu Pv x y : ℕ)
    (hx : 4 + 3 * x ≤ Pu ∨ 4 + 3 * x ≤ Pv) (hy : 4 + 3 * y ≤ Pu ∨ 4 + 3 * y ≤ Pv)
    (hsome : 4 + 3 * x ≤ Pv ∨ 4 + 3 * y ≤ Pv) (hlt : Pv < Pu) :
    4 + 2 * x + y < Pu := by
  have h3 : 3 * (4 + 2 * x + y) < 3 * Pu := by
    rw [show 3 * (4 + 2 * x + y) = 2 * (4 + 3 * x) + (4 + 3 * y) by ring]
    rcases hsome with hs | hs <;> omega
  omega

/-- `8+3x ≤ Px`、`8+3y ≤ Py` 且 `Px, Py ≤ Pu`、其一 `≤ Pv < Pu` ⇒ `8+2x+y < Pu`。 -/
theorem eight_add_two_mul_add_lt_gen (Pu Pv x y : ℕ)
    (hx : 8 + 3 * x ≤ Pu ∨ 8 + 3 * x ≤ Pv) (hy : 8 + 3 * y ≤ Pu ∨ 8 + 3 * y ≤ Pv)
    (hsome : 8 + 3 * x ≤ Pv ∨ 8 + 3 * y ≤ Pv) (hlt : Pv < Pu) :
    8 + 2 * x + y < Pu := by
  have h3 : 3 * (8 + 2 * x + y) < 3 * Pu := by
    rw [show 3 * (8 + 2 * x + y) = 2 * (8 + 3 * x) + (8 + 3 * y) by ring]
    rcases hsome with hs | hs <;> omega
  omega

/-- 交叉项：三个加权界都 `≤ Pu`，其一 `≤ Pv < Pu` ⇒ `4+a+b+c < Pu`。 -/
theorem cross_deg_lt_gen (Pu Pv a b c : ℕ)
    (ha : 3 * a ≤ Pu ∨ 3 * a ≤ Pv) (hb : 4 + 3 * b ≤ Pu ∨ 4 + 3 * b ≤ Pv)
    (hc : 8 + 3 * c ≤ Pu ∨ 8 + 3 * c ≤ Pv)
    (hsome : 3 * a ≤ Pv ∨ 4 + 3 * b ≤ Pv ∨ 8 + 3 * c ≤ Pv) (hlt : Pv < Pu) :
    4 + a + b + c < Pu := by
  have h3 : 3 * (4 + a + b + c) < 3 * Pu := by
    rw [show 3 * (4 + a + b + c) = 3 * a + (4 + 3 * b) + (8 + 3 * c) by ring]
    rcases hsome with hs | hs | hs <;> omega
  omega

/-! ## 严格支配 -/

/-- **严格支配**：`poleOrder v < poleOrder u` 时 `poleOrder(u+v) = poleOrder u`。 -/
theorem poleOrder_add_of_gt (hD : D.natDegree = 4) {u v : CFunc3 D}
    (h : poleOrder v < poleOrder u) :
    poleOrder (add u v) = poleOrder u := by
  set Pu := poleOrder u with hPu
  set Pv := poleOrder v with hPv
  have hPu_pos : 0 < Pu := lt_of_le_of_lt (Nat.zero_le _) h
  have uA : 3 * u.A.natDegree ≤ Pu := three_mul_natDegree_le_poleOrder hD u
  have uB : u.B = 0 ∨ 4 + 3 * u.B.natDegree ≤ Pu := by
    by_cases hB : u.B = 0
    · exact Or.inl hB
    · exact Or.inr (four_add_three_mul_natDegree_le_poleOrder hD hB)
  have uC : u.C = 0 ∨ 8 + 3 * u.C.natDegree ≤ Pu := by
    by_cases hC : u.C = 0
    · exact Or.inl hC
    · exact Or.inr (eight_add_three_mul_natDegree_le_poleOrder hD hC)
  have vA : 3 * v.A.natDegree ≤ Pv := three_mul_natDegree_le_poleOrder hD v
  have vB : v.B = 0 ∨ 4 + 3 * v.B.natDegree ≤ Pv := by
    by_cases hB : v.B = 0
    · exact Or.inl hB
    · exact Or.inr (four_add_three_mul_natDegree_le_poleOrder hD hB)
  have vC : v.C = 0 ∨ 8 + 3 * v.C.natDegree ≤ Pv := by
    by_cases hC : v.C = 0
    · exact Or.inl hC
    · exact Or.inr (eight_add_three_mul_natDegree_le_poleOrder hD hC)
  have ht1 : (3 * u.A ^ 2 * v.A).natDegree < Pu := by
    have hdeg : (3 * u.A ^ 2 * v.A).natDegree ≤ 2 * u.A.natDegree + v.A.natDegree := by
      have h := natDegree_mul_three_le (3 : F[X]) (u.A ^ 2) v.A
      have h3 : ((3 : F[X])).natDegree = 0 := by simp
      have h2 : (u.A ^ 2).natDegree ≤ 2 * u.A.natDegree := Polynomial.natDegree_pow_le
      omega
    exact hdeg.trans_lt (two_mul_add_lt_gen Pu Pv u.A.natDegree v.A.natDegree
      (Or.inl uA) (Or.inl (vA.trans h.le)) (Or.inr vA) h)
  have ht2 : (3 * u.A * v.A ^ 2).natDegree < Pu := by
    have hdeg : (3 * u.A * v.A ^ 2).natDegree ≤ 2 * v.A.natDegree + u.A.natDegree := by
      have h := natDegree_mul_three_le (3 : F[X]) u.A (v.A ^ 2)
      have h3 : ((3 : F[X])).natDegree = 0 := by simp
      have h2 : (v.A ^ 2).natDegree ≤ 2 * v.A.natDegree := Polynomial.natDegree_pow_le
      omega
    exact hdeg.trans_lt (two_mul_add_lt_gen Pu Pv v.A.natDegree u.A.natDegree
      (Or.inr vA) (Or.inl uA) (Or.inl vA) h)
  have ht3 : (3 * D * u.B ^ 2 * v.B).natDegree < Pu := by
    rcases uB with h0 | hb
    · rw [h0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases vB with h0 | hb'
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * u.B ^ 2 * v.B).natDegree
            ≤ 4 + 2 * u.B.natDegree + v.B.natDegree := by
          have h := natDegree_mul_three_le ((3 : F[X]) * D) (u.B ^ 2) v.B
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          have h2 : (u.B ^ 2).natDegree ≤ 2 * u.B.natDegree := Polynomial.natDegree_pow_le
          omega
        exact hdeg.trans_lt (four_add_two_mul_add_lt_gen Pu Pv u.B.natDegree v.B.natDegree
          (Or.inl hb) (Or.inr hb') (Or.inr hb') h)
  have ht4 : (3 * D * v.B ^ 2 * u.B).natDegree < Pu := by
    rcases vB with h0 | hb
    · rw [h0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases uB with h0 | hb'
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * v.B ^ 2 * u.B).natDegree
            ≤ 4 + 2 * v.B.natDegree + u.B.natDegree := by
          have h := natDegree_mul_three_le ((3 : F[X]) * D) (v.B ^ 2) u.B
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          have h2 : (v.B ^ 2).natDegree ≤ 2 * v.B.natDegree := Polynomial.natDegree_pow_le
          omega
        exact hdeg.trans_lt (four_add_two_mul_add_lt_gen Pu Pv v.B.natDegree u.B.natDegree
          (Or.inr hb) (Or.inl hb') (Or.inl hb) h)
  have ht5 : (3 * D ^ 2 * u.C ^ 2 * v.C).natDegree < Pu := by
    rcases uC with h0 | hc
    · rw [h0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases vC with h0 | hc'
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D ^ 2 * u.C ^ 2 * v.C).natDegree
            ≤ 8 + 2 * u.C.natDegree + v.C.natDegree := by
          have h := natDegree_mul_three_le ((3 : F[X]) * D ^ 2) (u.C ^ 2) v.C
          have hD8 := natDegree_three_mul_D_sq_le (D := D) hD
          have h2 : (u.C ^ 2).natDegree ≤ 2 * u.C.natDegree := Polynomial.natDegree_pow_le
          omega
        exact hdeg.trans_lt (eight_add_two_mul_add_lt_gen Pu Pv u.C.natDegree v.C.natDegree
          (Or.inl hc) (Or.inr hc') (Or.inr hc') h)
  have ht6 : (3 * D ^ 2 * v.C ^ 2 * u.C).natDegree < Pu := by
    rcases vC with h0 | hc
    · rw [h0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases uC with h0 | hc'
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D ^ 2 * v.C ^ 2 * u.C).natDegree
            ≤ 8 + 2 * v.C.natDegree + u.C.natDegree := by
          have h := natDegree_mul_three_le ((3 : F[X]) * D ^ 2) (v.C ^ 2) u.C
          have hD8 := natDegree_three_mul_D_sq_le (D := D) hD
          have h2 : (v.C ^ 2).natDegree ≤ 2 * v.C.natDegree := Polynomial.natDegree_pow_le
          omega
        exact hdeg.trans_lt (eight_add_two_mul_add_lt_gen Pu Pv v.C.natDegree u.C.natDegree
          (Or.inr hc) (Or.inl hc') (Or.inl hc) h)
  have hs1 : (3 * D * u.A * v.B * v.C).natDegree < Pu := by
    rcases vB with h0 | hb
    · rw [h0, mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases vC with h0 | hc
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * u.A * v.B * v.C).natDegree
            ≤ 4 + u.A.natDegree + v.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A v.B v.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        exact hdeg.trans_lt (cross_deg_lt_gen Pu Pv u.A.natDegree v.B.natDegree
          v.C.natDegree (Or.inl uA) (Or.inr hb) (Or.inr hc) (Or.inr (Or.inl hb)) h)
  have hs2 : (3 * D * v.A * u.B * v.C).natDegree < Pu := by
    rcases uB with h0 | hb
    · rw [h0, mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases vC with h0 | hc
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * v.A * u.B * v.C).natDegree
            ≤ 4 + v.A.natDegree + u.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A u.B v.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        exact hdeg.trans_lt (cross_deg_lt_gen Pu Pv v.A.natDegree u.B.natDegree
          v.C.natDegree (Or.inr vA) (Or.inl hb) (Or.inr hc) (Or.inl vA) h)
  have hs3 : (3 * D * v.A * v.B * u.C).natDegree < Pu := by
    rcases vB with h0 | hb
    · rw [h0, mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases uC with h0 | hc
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * v.A * v.B * u.C).natDegree
            ≤ 4 + v.A.natDegree + v.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A v.B u.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        exact hdeg.trans_lt (cross_deg_lt_gen Pu Pv v.A.natDegree v.B.natDegree
          u.C.natDegree (Or.inr vA) (Or.inr hb) (Or.inl hc) (Or.inl vA) h)
  have hs4 : (3 * D * u.A * u.B * v.C).natDegree < Pu := by
    rcases uB with h0 | hb
    · rw [h0, mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases vC with h0 | hc
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * u.A * u.B * v.C).natDegree
            ≤ 4 + u.A.natDegree + u.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A u.B v.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        exact hdeg.trans_lt (cross_deg_lt_gen Pu Pv u.A.natDegree u.B.natDegree
          v.C.natDegree (Or.inl uA) (Or.inl hb) (Or.inr hc) (Or.inr (Or.inr hc)) h)
  have hs5 : (3 * D * u.A * v.B * u.C).natDegree < Pu := by
    rcases vB with h0 | hb
    · rw [h0, mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases uC with h0 | hc
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * u.A * v.B * u.C).natDegree
            ≤ 4 + u.A.natDegree + v.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A v.B u.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        exact hdeg.trans_lt (cross_deg_lt_gen Pu Pv u.A.natDegree v.B.natDegree
          u.C.natDegree (Or.inl uA) (Or.inr hb) (Or.inl hc) (Or.inr (Or.inl hb)) h)
  have hs6 : (3 * D * v.A * u.B * u.C).natDegree < Pu := by
    rcases uB with h0 | hb
    · rw [h0, mul_zero, zero_mul]
      simpa using hPu_pos
    · rcases uC with h0 | hc
      · rw [h0, mul_zero]
        simpa using hPu_pos
      · have hdeg : (3 * D * v.A * u.B * u.C).natDegree
            ≤ 4 + v.A.natDegree + u.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A u.B u.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        exact hdeg.trans_lt (cross_deg_lt_gen Pu Pv v.A.natDegree u.B.natDegree
          u.C.natDegree (Or.inr vA) (Or.inl hb) (Or.inl hc) (Or.inl vA) h)
  have hpos : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C).natDegree < Pu := by
    have h5 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
        + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
        + 3 * D ^ 2 * u.C ^ 2 * v.C).natDegree < Pu := by
      have h4 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
          + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B).natDegree < Pu := by
        have h3 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
            + 3 * D * u.B ^ 2 * v.B).natDegree < Pu := by
          have h2 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2).natDegree < Pu :=
            (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ht1 ht2)
          exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h2 ht3)
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h3 ht4)
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h4 ht5)
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h5 ht6)
  have hneg : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
      + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
      + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C).natDegree < Pu := by
    have h5 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
        + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
        + 3 * D * u.A * v.B * u.C).natDegree < Pu := by
      have h4 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C).natDegree < Pu := by
        have h3 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
            + 3 * D * v.A * v.B * u.C).natDegree < Pu := by
          have h2 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C).natDegree < Pu :=
            (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hs1 hs2)
          exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h2 hs3)
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h3 hs4)
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h4 hs5)
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h5 hs6)
  have hR : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C
      - (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
          + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C)).natDegree < Pu :=
    (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hpos hneg)
  have hNv : (normPoly v).natDegree < Pu := h
  have hT : (normPoly v + (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C
      - (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
          + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C))).natDegree < Pu :=
    (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hNv hR)
  have hnorm : normPoly (add u v) = normPoly u
      + (normPoly v + (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
          + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
          + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C
          - (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
              + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
              + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C))) := by
    rw [normPoly_add]
    ring
  rw [poleOrder, hnorm]
  exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hT


/-- **有限和的严格支配**：最高极点阶项唯一时，和的极点阶等于它。 -/
theorem poleOrder_sum_eq_of_dominant (hD : D.natDegree = 4) {ι : Type*}
    (s : Finset ι) (u : ι → CFunc3 D) {i₀ : ι}
    (hi₀ : i₀ ∈ s)
    (h : ∀ i ∈ s, i ≠ i₀ → poleOrder (u i) < poleOrder (u i₀)) :
    poleOrder (∑ i ∈ s, u i) = poleOrder (u i₀) := by
  classical
  revert hi₀ h
  induction s using Finset.induction_on with
  | empty =>
      intro hi₀ _
      simp at hi₀
  | insert a s ha ih =>
      intro hi₀ h
      rw [Finset.sum_insert ha]
      by_cases hai : a = i₀
      · subst hai
        by_cases hs : s = ∅
        · subst hs
          simp
        · have hpos : 0 < poleOrder (u a) := by
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
            have hlt := h i (by simp [hi]) (by rintro rfl; exact ha hi)
            omega
          have hT : poleOrder (∑ i ∈ s, u i) < poleOrder (u a) := by
            have hle : poleOrder (∑ i ∈ s, u i) ≤ poleOrder (u a) - 1 := by
              refine poleOrder_sum_le_of_forall_le hD s u (M := poleOrder (u a) - 1) ?_
              intro i hi
              have hlt := h i (by simp [hi]) (by rintro rfl; exact ha hi)
              omega
            omega
          exact poleOrder_add_of_gt hD hT
      · have hi₀s : i₀ ∈ s := by
          rcases Finset.mem_insert.mp hi₀ with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hi₀s (fun i hi hii => h i (by simp [hi]) hii)
        have hT_eq : poleOrder (∑ i ∈ s, u i) = poleOrder (u i₀) := ih'
        have hdom : poleOrder (u a) < poleOrder (∑ i ∈ s, u i) := by
          rw [hT_eq]
          exact h a (by simp) hai
        have hsum : poleOrder ((∑ i ∈ s, u i) + u a) = poleOrder (∑ i ∈ s, u i) :=
          poleOrder_add_of_gt hD hdom
        rw [add_comm, hsum, hT_eq]

end CFunc3

end FormalDerivativeRiemann
