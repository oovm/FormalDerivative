import FormalDerivativeRiemann.KummerCubicBombieriAlg

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的 Frobenius 扭幂（逻辑块 S8b-2c）

对 `#F` 的特征 `p`、`e = p^k`、`q = (e−1)/3`（要求 `3 ∣ e−1`），定义扭幂

`powFrob p k u = (A^e, D^q·B^e, D^{2q}·C^e)`，

即在曲线上实现 `u ↦ u^{p^k}`：

* `eval_powFrob`：在曲线点 `(x,y)`（`y³ = D(x)`）处，
  `eval (powFrob p k u) x y = (eval u x y)^{p^k}`；
* `poleOrder_powFrob_le`：`poleOrder (powFrob p k u) ≤ p^k · poleOrder u`。

两者都是 Bombieri 辅助函数 `W = Σ c_i s_i^{p^{2μ}}` 的次数与消失预算的代数输入。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- Frobenius 扭：`u ↦ u^(p^k)`，按 `y^(p^k) = y·D^((p^k−1)/3)` 化简。 -/
noncomputable def powFrob (p k : ℕ) (u : CFunc3 D) : CFunc3 D :=
  ⟨u.A ^ (p ^ k), D ^ ((p ^ k - 1) / 3) * u.B ^ (p ^ k),
   D ^ (2 * ((p ^ k - 1) / 3)) * u.C ^ (p ^ k)⟩

@[simp] theorem powFrob_A (p k : ℕ) (u : CFunc3 D) :
    (powFrob p k u).A = u.A ^ (p ^ k) := rfl

@[simp] theorem powFrob_B (p k : ℕ) (u : CFunc3 D) :
    (powFrob p k u).B = D ^ ((p ^ k - 1) / 3) * u.B ^ (p ^ k) := rfl

@[simp] theorem powFrob_C (p k : ℕ) (u : CFunc3 D) :
    (powFrob p k u).C = D ^ (2 * ((p ^ k - 1) / 3)) * u.C ^ (p ^ k) := rfl

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- **扭幂的曲线读数**：`eval (powFrob p k u) x y = (eval u x y)^(p^k)`。 -/
theorem eval_powFrob {k : ℕ} (he1 : 0 < p ^ k) (h3 : 3 ∣ p ^ k - 1)
    (u : CFunc3 D) (x y : F) (hy : y ^ 3 = D.eval x) :
    eval (powFrob p k u) x y = (eval u x y) ^ (p ^ k) := by
  set e := p ^ k with he
  set q := (e - 1) / 3 with hq
  have heq : e = 3 * q + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  have hpow : (eval u x y) ^ e
      = u.A.eval x ^ e + (y * u.B.eval x) ^ e + (y ^ 2 * u.C.eval x) ^ e := by
    simp only [eval]
    rw [add_pow_char_pow, add_pow_char_pow]
  rw [hpow]
  unfold powFrob eval
  simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  have hye : y ^ e = y * D.eval x ^ q := by
    rw [heq, pow_add, pow_mul, pow_one, hy]
    ring
  have hy2e : y ^ (2 * e) = y ^ 2 * D.eval x ^ (2 * q) := by
    rw [heq]
    have h2 : 2 * (3 * q + 1) = 3 * (2 * q) + 2 := by ring
    rw [h2, pow_add, pow_mul, hy]
    ring
  rw [mul_pow, mul_pow]
  rw [show (y ^ 2) ^ e = y ^ (2 * e) from by rw [pow_mul]]
  rw [hye, hy2e]
  ring

/-- **扭幂的极点阶上界**：`poleOrder (powFrob p k u) ≤ p^k · poleOrder u`。 -/
theorem poleOrder_powFrob_le (hD : D.natDegree = 4) {k : ℕ} (he1 : 0 < p ^ k)
    (h3 : 3 ∣ p ^ k - 1) (u : CFunc3 D) :
    poleOrder (powFrob p k u) ≤ p ^ k * poleOrder u := by
  set e := p ^ k with he
  set q := (e - 1) / 3 with hq
  have heq : e = 3 * q + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  set M := poleOrder u with hM
  have huB : u.B = 0 ∨ 4 + 3 * u.B.natDegree ≤ M := by
    by_cases h : u.B = 0
    · exact Or.inl h
    · exact Or.inr (four_add_three_mul_natDegree_le_poleOrder hD h)
  have huC : u.C = 0 ∨ 8 + 3 * u.C.natDegree ≤ M := by
    by_cases h : u.C = 0
    · exact Or.inl h
    · exact Or.inr (eight_add_three_mul_natDegree_le_poleOrder hD h)
  have ht1 : ((u.A ^ e) ^ 3).natDegree ≤ e * M := by
    have h2 : (u.A ^ e).natDegree ≤ e * u.A.natDegree := Polynomial.natDegree_pow_le
    calc ((u.A ^ e) ^ 3).natDegree ≤ 3 * (u.A ^ e).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ 3 * (e * u.A.natDegree) := Nat.mul_le_mul_left 3 h2
      _ = e * (3 * u.A.natDegree) := by ring
      _ ≤ e * M := Nat.mul_le_mul_left e (three_mul_natDegree_le_poleOrder hD u)
  have ht2 : (D * (D ^ q * u.B ^ e) ^ 3).natDegree ≤ e * M := by
    rcases huB with hB0 | hB
    · simp [hB0, he1.ne']
    · calc (D * (D ^ q * u.B ^ e) ^ 3).natDegree
          ≤ D.natDegree + ((D ^ q * u.B ^ e) ^ 3).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 4 + 3 * (D ^ q * u.B ^ e).natDegree := by
            have h := Polynomial.natDegree_pow_le (p := D ^ q * u.B ^ e) (n := 3)
            omega
        _ ≤ 4 + 3 * (4 * q + e * u.B.natDegree) := by
            have h1 : (D ^ q * u.B ^ e).natDegree ≤ 4 * q + e * u.B.natDegree := by
              have h2 := Polynomial.natDegree_mul_le (p := D ^ q) (q := u.B ^ e)
              have hDq : (D ^ q).natDegree ≤ 4 * q := by
                calc (D ^ q).natDegree ≤ q * D.natDegree := Polynomial.natDegree_pow_le
                  _ = 4 * q := by rw [hD]; ring
              have hBe : (u.B ^ e).natDegree ≤ e * u.B.natDegree :=
                Polynomial.natDegree_pow_le
              omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) 4
        _ = e * (4 + 3 * u.B.natDegree) := by rw [heq]; ring
        _ ≤ e * M := Nat.mul_le_mul_left e hB
  have ht3 : (D ^ 2 * (D ^ (2 * q) * u.C ^ e) ^ 3).natDegree ≤ e * M := by
    rcases huC with hC0 | hC
    · simp [hC0, he1.ne']
    · calc (D ^ 2 * (D ^ (2 * q) * u.C ^ e) ^ 3).natDegree
          ≤ (D ^ 2).natDegree + ((D ^ (2 * q) * u.C ^ e) ^ 3).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 8 + 3 * (D ^ (2 * q) * u.C ^ e).natDegree := by
            have hD2 : (D ^ 2).natDegree ≤ 2 * D.natDegree := Polynomial.natDegree_pow_le
            have h := Polynomial.natDegree_pow_le (p := D ^ (2 * q) * u.C ^ e) (n := 3)
            omega
        _ ≤ 8 + 3 * (8 * q + e * u.C.natDegree) := by
            have h1 : (D ^ (2 * q) * u.C ^ e).natDegree ≤ 8 * q + e * u.C.natDegree := by
              have h2 := Polynomial.natDegree_mul_le (p := D ^ (2 * q)) (q := u.C ^ e)
              have hDq : (D ^ (2 * q)).natDegree ≤ 8 * q := by
                calc (D ^ (2 * q)).natDegree ≤ (2 * q) * D.natDegree :=
                      Polynomial.natDegree_pow_le
                  _ = 8 * q := by rw [hD]; ring
              have hCe : (u.C ^ e).natDegree ≤ e * u.C.natDegree :=
                Polynomial.natDegree_pow_le
              omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) 8
        _ = e * (8 + 3 * u.C.natDegree) := by rw [heq]; ring
        _ ≤ e * M := Nat.mul_le_mul_left e hC
  have hs : (3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e)).natDegree
      ≤ e * M := by
    have hAe : (u.A ^ e).natDegree ≤ e * u.A.natDegree := Polynomial.natDegree_pow_le
    have hqB : (D ^ q * u.B ^ e).natDegree ≤ 4 * q + e * u.B.natDegree := by
      have h := Polynomial.natDegree_mul_le (p := D ^ q) (q := u.B ^ e)
      have hDq : (D ^ q).natDegree ≤ 4 * q := by
        calc (D ^ q).natDegree ≤ q * D.natDegree := Polynomial.natDegree_pow_le
          _ = 4 * q := by rw [hD]; ring
      have hBe : (u.B ^ e).natDegree ≤ e * u.B.natDegree := Polynomial.natDegree_pow_le
      omega
    have hqC : (D ^ (2 * q) * u.C ^ e).natDegree ≤ 8 * q + e * u.C.natDegree := by
      have h := Polynomial.natDegree_mul_le (p := D ^ (2 * q)) (q := u.C ^ e)
      have hDq : (D ^ (2 * q)).natDegree ≤ 8 * q := by
        calc (D ^ (2 * q)).natDegree ≤ (2 * q) * D.natDegree := Polynomial.natDegree_pow_le
          _ = 8 * q := by rw [hD]; ring
      have hCe : (u.C ^ e).natDegree ≤ e * u.C.natDegree := Polynomial.natDegree_pow_le
      omega
    have h3' : (3 * D * u.A ^ e).natDegree ≤ 4 + e * u.A.natDegree := by
      calc (3 * D * u.A ^ e).natDegree
          ≤ ((3 : F[X]) * D).natDegree + (u.A ^ e).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 4 + e * u.A.natDegree := Nat.add_le_add (natDegree_three_mul_D_le hD) hAe
    have hdeg : (3 * D * u.A ^ e * (D ^ q * u.B ^ e)
          * (D ^ (2 * q) * u.C ^ e)).natDegree
        ≤ 4 + e * u.A.natDegree + (4 * q + e * u.B.natDegree)
          + (8 * q + e * u.C.natDegree) := by
      calc (3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e)).natDegree
          ≤ (3 * D * u.A ^ e * (D ^ q * u.B ^ e)).natDegree
            + (D ^ (2 * q) * u.C ^ e).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((3 * D * u.A ^ e).natDegree + (D ^ q * u.B ^ e).natDegree)
              + (D ^ (2 * q) * u.C ^ e).natDegree := by
            exact Nat.add_le_add_right
              (Polynomial.natDegree_mul_le (p := 3 * D * u.A ^ e)
                (q := D ^ q * u.B ^ e)) _
        _ ≤ ((4 + e * u.A.natDegree) + (4 * q + e * u.B.natDegree))
              + (8 * q + e * u.C.natDegree) :=
            Nat.add_le_add (Nat.add_le_add h3' hqB) hqC
        _ = 4 + e * u.A.natDegree + (4 * q + e * u.B.natDegree)
              + (8 * q + e * u.C.natDegree) := rfl
    have harith : 4 + e * u.A.natDegree + (4 * q + e * u.B.natDegree)
        + (8 * q + e * u.C.natDegree)
        = e * (4 + u.A.natDegree + u.B.natDegree + u.C.natDegree) := by
      rw [heq]; ring
    by_cases hz : u.A = 0 ∨ u.B = 0 ∨ u.C = 0
    · rcases hz with hA0 | hB0 | hC0
      · simp [hA0, he1.ne']
      · simp [hB0, he1.ne']
      · simp [hC0, he1.ne']
    · have hA : u.A ≠ 0 := fun h => hz (Or.inl h)
      have hB : u.B ≠ 0 := fun h => hz (Or.inr (Or.inl h))
      have hC : u.C ≠ 0 := fun h => hz (Or.inr (Or.inr h))
      have hlt : 4 + u.A.natDegree + u.B.natDegree + u.C.natDegree < M := by
        rw [hM, poleOrder_eq_max_of_ne hD hA hB hC]
        exact cross_degree_lt _ _ _
      calc (3 * D * u.A ^ e * (D ^ q * u.B ^ e) * (D ^ (2 * q) * u.C ^ e)).natDegree
          ≤ 4 + e * u.A.natDegree + (4 * q + e * u.B.natDegree)
            + (8 * q + e * u.C.natDegree) := hdeg
        _ = e * (4 + u.A.natDegree + u.B.natDegree + u.C.natDegree) := harith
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
