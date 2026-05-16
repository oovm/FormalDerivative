import FormalDerivativeRiemann.KummerCubicBombieriBasisGen
import FormalDerivativeRiemann.KummerCubicBombieriParamGen
import FormalDerivativeRiemann.KummerCubicBombieriFrob

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的 Frobenius 扭幂：任意次数（逻辑块 S21）

把 S8b-2c 的极点阶上界 `poleOrder (powFrob p k u) ≤ p^k · poleOrder u`
从 `deg D = 4` 推广到任意 `deg D = d`（`3 ∤ d`）。

证明结构照搬：把 `powFrob` 的三个分量代入 `normPoly`，用
`d + 3b ≤ M`、`2d + 3c ≤ M`、`3a ≤ M`（S19 的分量下界）逐项控制
对角项与交叉项，最后用 `cross_degree_lt_gen` 得到严格支配。

* `natDegree_three_mul_D_le_gen` / `natDegree_three_mul_D_sq_le_gen`；
* `poleOrder_powFrob_le_gen`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- `(3·D)` 的次数不超过 `d`。 -/
theorem natDegree_three_mul_D_le_gen {d : ℕ} (hD : D.natDegree = d) :
    ((3 : F[X]) * D).natDegree ≤ d := by
  calc ((3 : F[X]) * D).natDegree ≤ ((3 : F[X])).natDegree + D.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ d := by
        have h3 : ((3 : F[X])).natDegree = 0 := by simp
        omega

/-- `(3·D²)` 的次数不超过 `2d`。 -/
theorem natDegree_three_mul_D_sq_le_gen {d : ℕ} (hD : D.natDegree = d) :
    ((3 : F[X]) * D ^ 2).natDegree ≤ 2 * d := by
  calc ((3 : F[X]) * D ^ 2).natDegree ≤ ((3 : F[X])).natDegree + (D ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 2 * d := by
        have h3 : ((3 : F[X])).natDegree = 0 := by simp
        have h2 : (D ^ 2).natDegree ≤ 2 * D.natDegree := Polynomial.natDegree_pow_le
        omega

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- **扭幂的极点阶上界（任意 `d`）**：`poleOrder (powFrob p k u) ≤ p^k · poleOrder u`。 -/
theorem poleOrder_powFrob_le_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    {k : ℕ} (he1 : 0 < p ^ k) (h3 : 3 ∣ p ^ k - 1) (u : CFunc3 D) :
    poleOrder (powFrob p k u) ≤ p ^ k * poleOrder u := by
  set e := p ^ k with he
  set q := (e - 1) / 3 with hq
  have heq : e = 3 * q + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  set M := poleOrder u with hM
  have huB : u.B = 0 ∨ d + 3 * u.B.natDegree ≤ M := by
    by_cases h : u.B = 0
    · exact Or.inl h
    · exact Or.inr (d_add_three_mul_natDegree_le_poleOrder_gen hD hd h)
  have huC : u.C = 0 ∨ 2 * d + 3 * u.C.natDegree ≤ M := by
    by_cases h : u.C = 0
    · exact Or.inl h
    · exact Or.inr (two_d_add_three_mul_natDegree_le_poleOrder_gen hD hd h)
  have ht1 : ((u.A ^ e) ^ 3).natDegree ≤ e * M := by
    have h2 : (u.A ^ e).natDegree ≤ e * u.A.natDegree := Polynomial.natDegree_pow_le
    calc ((u.A ^ e) ^ 3).natDegree ≤ 3 * (u.A ^ e).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ 3 * (e * u.A.natDegree) := Nat.mul_le_mul_left 3 h2
      _ = e * (3 * u.A.natDegree) := by ring
      _ ≤ e * M := Nat.mul_le_mul_left e (three_mul_natDegree_le_poleOrder_gen hD hd u)
  have ht2 : (D * (D ^ q * u.B ^ e) ^ 3).natDegree ≤ e * M := by
    rcases huB with hB0 | hB
    · simp [hB0, he1.ne']
    · calc (D * (D ^ q * u.B ^ e) ^ 3).natDegree
          ≤ D.natDegree + ((D ^ q * u.B ^ e) ^ 3).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d + 3 * (D ^ q * u.B ^ e).natDegree := by
            have h := Polynomial.natDegree_pow_le (p := D ^ q * u.B ^ e) (n := 3)
            omega
        _ ≤ d + 3 * (d * q + e * u.B.natDegree) := by
            have h1 : (D ^ q * u.B ^ e).natDegree ≤ d * q + e * u.B.natDegree := by
              have h2 := Polynomial.natDegree_mul_le (p := D ^ q) (q := u.B ^ e)
              have hDq : (D ^ q).natDegree ≤ d * q := by
                calc (D ^ q).natDegree ≤ q * D.natDegree := Polynomial.natDegree_pow_le
                  _ = d * q := by rw [hD]; ring
              have hBe : (u.B ^ e).natDegree ≤ e * u.B.natDegree :=
                Polynomial.natDegree_pow_le
              omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) d
        _ = e * (d + 3 * u.B.natDegree) := by rw [heq]; ring
        _ ≤ e * M := Nat.mul_le_mul_left e hB
  have ht3 : (D ^ 2 * (D ^ (2 * q) * u.C ^ e) ^ 3).natDegree ≤ e * M := by
    rcases huC with hC0 | hC
    · simp [hC0, he1.ne']
    · calc (D ^ 2 * (D ^ (2 * q) * u.C ^ e) ^ 3).natDegree
          ≤ (D ^ 2).natDegree + ((D ^ (2 * q) * u.C ^ e) ^ 3).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 2 * d + 3 * (D ^ (2 * q) * u.C ^ e).natDegree := by
            have hD2 : (D ^ 2).natDegree ≤ 2 * D.natDegree := Polynomial.natDegree_pow_le
            have h := Polynomial.natDegree_pow_le (p := D ^ (2 * q) * u.C ^ e) (n := 3)
            omega
        _ ≤ 2 * d + 3 * (2 * d * q + e * u.C.natDegree) := by
            have h1 : (D ^ (2 * q) * u.C ^ e).natDegree ≤ 2 * d * q + e * u.C.natDegree := by
              have h2 := Polynomial.natDegree_mul_le (p := D ^ (2 * q)) (q := u.C ^ e)
              have hDq : (D ^ (2 * q)).natDegree ≤ 2 * d * q := by
                calc (D ^ (2 * q)).natDegree ≤ (2 * q) * D.natDegree :=
                      Polynomial.natDegree_pow_le
                  _ = 2 * d * q := by rw [hD]; ring
              have hCe : (u.C ^ e).natDegree ≤ e * u.C.natDegree :=
                Polynomial.natDegree_pow_le
              omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) (2 * d)
        _ = e * (2 * d + 3 * u.C.natDegree) := by rw [heq]; ring
        _ ≤ e * M := Nat.mul_le_mul_left e hC
  have hs : (3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e)).natDegree
      ≤ e * M := by
    have hAe : (u.A ^ e).natDegree ≤ e * u.A.natDegree := Polynomial.natDegree_pow_le
    have hqB : (D ^ q * u.B ^ e).natDegree ≤ d * q + e * u.B.natDegree := by
      have h := Polynomial.natDegree_mul_le (p := D ^ q) (q := u.B ^ e)
      have hDq : (D ^ q).natDegree ≤ d * q := by
        calc (D ^ q).natDegree ≤ q * D.natDegree := Polynomial.natDegree_pow_le
          _ = d * q := by rw [hD]; ring
      have hBe : (u.B ^ e).natDegree ≤ e * u.B.natDegree := Polynomial.natDegree_pow_le
      omega
    have hqC : (D ^ (2 * q) * u.C ^ e).natDegree ≤ 2 * d * q + e * u.C.natDegree := by
      have h := Polynomial.natDegree_mul_le (p := D ^ (2 * q)) (q := u.C ^ e)
      have hDq : (D ^ (2 * q)).natDegree ≤ 2 * d * q := by
        calc (D ^ (2 * q)).natDegree ≤ (2 * q) * D.natDegree := Polynomial.natDegree_pow_le
          _ = 2 * d * q := by rw [hD]; ring
      have hCe : (u.C ^ e).natDegree ≤ e * u.C.natDegree := Polynomial.natDegree_pow_le
      omega
    have h3' : (3 * D * u.A ^ e).natDegree ≤ d + e * u.A.natDegree := by
      calc (3 * D * u.A ^ e).natDegree
          ≤ ((3 : F[X]) * D).natDegree + (u.A ^ e).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d + e * u.A.natDegree := Nat.add_le_add (natDegree_three_mul_D_le_gen hD) hAe
    have hdeg : (3 * D * u.A ^ e * (D ^ q * u.B ^ e)
          * (D ^ (2 * q) * u.C ^ e)).natDegree
        ≤ d + e * u.A.natDegree + (d * q + e * u.B.natDegree)
          + (2 * d * q + e * u.C.natDegree) := by
      calc (3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e)).natDegree
          ≤ (3 * D * u.A ^ e * (D ^ q * u.B ^ e)).natDegree
            + (D ^ (2 * q) * u.C ^ e).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((3 * D * u.A ^ e).natDegree + (D ^ q * u.B ^ e).natDegree)
              + (D ^ (2 * q) * u.C ^ e).natDegree := by
            exact Nat.add_le_add_right
              (Polynomial.natDegree_mul_le (p := 3 * D * u.A ^ e)
                (q := D ^ q * u.B ^ e)) _
        _ ≤ ((d + e * u.A.natDegree) + (d * q + e * u.B.natDegree))
              + (2 * d * q + e * u.C.natDegree) :=
            Nat.add_le_add (Nat.add_le_add h3' hqB) hqC
        _ = d + e * u.A.natDegree + (d * q + e * u.B.natDegree)
              + (2 * d * q + e * u.C.natDegree) := rfl
    have harith : d + e * u.A.natDegree + (d * q + e * u.B.natDegree)
        + (2 * d * q + e * u.C.natDegree)
        = e * (d + u.A.natDegree + u.B.natDegree + u.C.natDegree) := by
      rw [heq]; ring
    by_cases hz : u.A = 0 ∨ u.B = 0 ∨ u.C = 0
    · rcases hz with hA0 | hB0 | hC0
      · simp [hA0, he1.ne']
      · simp [hB0, he1.ne']
      · simp [hC0, he1.ne']
    · have hA : u.A ≠ 0 := fun h => hz (Or.inl h)
      have hB : u.B ≠ 0 := fun h => hz (Or.inr (Or.inl h))
      have hC : u.C ≠ 0 := fun h => hz (Or.inr (Or.inr h))
      have hlt : d + u.A.natDegree + u.B.natDegree + u.C.natDegree < M := by
        rw [hM, poleOrder_eq_max_of_ne_gen hD hd hA hB hC]
        exact cross_degree_lt_gen hd _ _ _
      calc (3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e)).natDegree
          ≤ d + e * u.A.natDegree + (d * q + e * u.B.natDegree)
            + (2 * d * q + e * u.C.natDegree) := hdeg
        _ = e * (d + u.A.natDegree + u.B.natDegree + u.C.natDegree) := harith
        _ ≤ e * M := le_of_lt (Nat.mul_lt_mul_of_pos_left hlt he1)
  have hnorm : normPoly (powFrob p k u)
      = (u.A ^ e) ^ 3 + D * (D ^ q * u.B ^ e) ^ 3
        + D ^ 2 * (D ^ (2 * q) * u.C ^ e) ^ 3
        - 3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e) := rfl
  have h123 : ((u.A ^ e) ^ 3 + D * (D ^ q * u.B ^ e) ^ 3
      + D ^ 2 * (D ^ (2 * q) * u.C ^ e) ^ 3).natDegree ≤ e * M := by
    have h12 : ((u.A ^ e) ^ 3 + D * (D ^ q * u.B ^ e) ^ 3).natDegree ≤ e * M :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h12 ht3)
  rw [poleOrder, hnorm]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le h123 hs)

end Frobenius

end CFunc3

end FormalDerivativeRiemann
