import FormalDerivativeRiemann.KummerCubicBombieriBasis

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 极点阶工具箱与单项式扭幂（逻辑块 S8b-3c1）

* `normPoly_neg`、`poleOrder_neg`：取负保持极点阶；
* `poleOrder_zero`：零函数极点阶 `0`；
* `poleOrder_mul_eq`：两个范数非零时 `poleOrder(uv) = poleOrder u + poleOrder v`；
* `poleOrder_sum_le_of_forall_le`：有限和的极点阶上界；
* `poleOrder_powFrob_monoA/B/C` 与 `poleOrder_powFrob_smono3`：
  单项式扭幂的极点阶**精确**等于 `p^k · smonoWeight i`
  （单项式无抵消；`e = 3q+1` 使 `1+3q = e`、`2+6q = 2e`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-! ## 加法群结构（逐分量） -/

@[ext] theorem ext {u v : CFunc3 D} (hA : u.A = v.A) (hB : u.B = v.B)
    (hC : u.C = v.C) : u = v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  simp only at hA hB hC
  rw [hA, hB, hC]

noncomputable instance : Zero (CFunc3 D) := ⟨⟨0, 0, 0⟩⟩

noncomputable instance : Add (CFunc3 D) := ⟨add⟩

noncomputable instance : Neg (CFunc3 D) := ⟨neg⟩

noncomputable instance : Sub (CFunc3 D) :=
  ⟨fun u v => ⟨u.A - v.A, u.B - v.B, u.C - v.C⟩⟩

noncomputable instance : SMul ℕ (CFunc3 D) :=
  ⟨fun n u => ⟨n • u.A, n • u.B, n • u.C⟩⟩

noncomputable instance : SMul ℤ (CFunc3 D) :=
  ⟨fun n u => ⟨n • u.A, n • u.B, n • u.C⟩⟩

@[simp] theorem zero_A : (0 : CFunc3 D).A = 0 := rfl
@[simp] theorem zero_B : (0 : CFunc3 D).B = 0 := rfl
@[simp] theorem zero_C : (0 : CFunc3 D).C = 0 := rfl
@[simp] theorem add_A' (u v : CFunc3 D) : (u + v).A = u.A + v.A := rfl
@[simp] theorem add_B' (u v : CFunc3 D) : (u + v).B = u.B + v.B := rfl
@[simp] theorem add_C' (u v : CFunc3 D) : (u + v).C = u.C + v.C := rfl
@[simp] theorem neg_A' (u : CFunc3 D) : (-u).A = -u.A := rfl
@[simp] theorem neg_B' (u : CFunc3 D) : (-u).B = -u.B := rfl
@[simp] theorem neg_C' (u : CFunc3 D) : (-u).C = -u.C := rfl
@[simp] theorem sub_A' (u v : CFunc3 D) : (u - v).A = u.A - v.A := rfl
@[simp] theorem sub_B' (u v : CFunc3 D) : (u - v).B = u.B - v.B := rfl
@[simp] theorem sub_C' (u v : CFunc3 D) : (u - v).C = u.C - v.C := rfl
@[simp] theorem nsmul_A (n : ℕ) (u : CFunc3 D) : (n • u).A = n • u.A := rfl
@[simp] theorem nsmul_B (n : ℕ) (u : CFunc3 D) : (n • u).B = n • u.B := rfl
@[simp] theorem nsmul_C (n : ℕ) (u : CFunc3 D) : (n • u).C = n • u.C := rfl
@[simp] theorem zsmul_A (n : ℤ) (u : CFunc3 D) : (n • u).A = n • u.A := rfl
@[simp] theorem zsmul_B (n : ℤ) (u : CFunc3 D) : (n • u).B = n • u.B := rfl
@[simp] theorem zsmul_C (n : ℤ) (u : CFunc3 D) : (n • u).C = n • u.C := rfl

noncomputable instance : AddCommGroup (CFunc3 D) :=
  Function.Injective.addCommGroup (M₁ := CFunc3 D) (M₂ := F[X] × F[X] × F[X])
    (fun u => (u.A, (u.B, u.C)))
    (by
      intro u v h
      have h1 : u.A = v.A := congrArg Prod.fst h
      have h23 := congrArg Prod.snd h
      have h2 : u.B = v.B := congrArg Prod.fst h23
      have h3 : u.C = v.C := congrArg Prod.snd h23
      exact ext h1 h2 h3)
    rfl (fun u v => rfl) (fun u => rfl) (fun u v => rfl)
    (fun n u => rfl) (fun n u => rfl)

/-- 取负对范数：`Norm(-u) = -Norm(u)`。 -/
theorem normPoly_neg (u : CFunc3 D) : normPoly (neg u) = -normPoly u := by
  unfold normPoly neg
  ring

/-- 取负保持极点阶。 -/
theorem poleOrder_neg (u : CFunc3 D) : poleOrder (neg u) = poleOrder u := by
  rw [poleOrder, normPoly_neg, poleOrder, Polynomial.natDegree_neg]

/-- 零函数的极点阶为 `0`。 -/
theorem poleOrder_zero : poleOrder (0 : CFunc3 D) = 0 := by
  unfold poleOrder normPoly
  simp

/-- **极点阶的乘法等式**：范数非零时极点阶严格相加。 -/
theorem poleOrder_mul_eq {u v : CFunc3 D} (hu : normPoly u ≠ 0)
    (hv : normPoly v ≠ 0) :
    poleOrder (mul u v) = poleOrder u + poleOrder v := by
  rw [poleOrder, normPoly_mul, Polynomial.natDegree_mul hu hv, poleOrder, poleOrder]

/-- **有限和的极点阶上界**。 -/
theorem poleOrder_sum_le_of_forall_le {ι : Type*} (hD : D.natDegree = 4) (s : Finset ι)
    (u : ι → CFunc3 D) {M : ℕ} (h : ∀ i ∈ s, poleOrder (u i) ≤ M) :
    poleOrder (∑ i ∈ s, u i) ≤ M := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      exact (poleOrder_zero (D := D)).trans_le (Nat.zero_le _)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (poleOrder_add_le hD _ _).trans (max_le ?_ ?_)
      · exact h a (Finset.mem_insert_self a s)
      · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## 单项式扭幂的精确极点阶 -/

/-- 标量指数运算：`4 + 3·(4q + b·e) = e·(4+3b)`（`e = 3q+1`）。 -/
theorem arith_B (e q b : ℕ) (he : e = 3 * q + 1) :
    4 + 3 * (4 * q + b * e) = e * (4 + 3 * b) := by
  rw [he]; ring

/-- 标量指数运算：`8 + 3·(8q + c·e) = e·(8+3c)`（`e = 3q+1`）。 -/
theorem arith_C (e q c : ℕ) (he : e = 3 * q + 1) :
    8 + 3 * (8 * q + c * e) = e * (8 + 3 * c) := by
  rw [he]; ring

section Monomial

variable {p k : ℕ} [Fact p.Prime]

/-- `A` 型单项式扭幂：`x^a ↦ x^{a·p^k}`，极点阶 `p^k·3a`。 -/
theorem poleOrder_powFrob_monoA (a : ℕ) :
    poleOrder (powFrob p k (⟨X ^ a, 0, 0⟩ : CFunc3 D)) = p ^ k * (3 * a) := by
  have he1 : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hpow : powFrob p k (⟨X ^ a, 0, 0⟩ : CFunc3 D) = ⟨X ^ (a * p ^ k), 0, 0⟩ := by
    unfold powFrob
    simp only [zero_pow he1, mul_zero]
    rw [← pow_mul]
  rw [hpow, poleOrder_monoA]
  ring

/-- `B` 型单项式扭幂：`y·x^b ↦ D^q·x^{b·p^k}`，极点阶 `p^k·(4+3b)`。 -/
theorem poleOrder_powFrob_monoB (hD : D.natDegree = 4) (he1 : 0 < p ^ k)
    (h3 : 3 ∣ p ^ k - 1) (b : ℕ) :
    poleOrder (powFrob p k (⟨0, X ^ b, 0⟩ : CFunc3 D)) = p ^ k * (4 + 3 * b) := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have he1' : p ^ k ≠ 0 := he1.ne'
  have hpk : p ^ k = 3 * ((p ^ k - 1) / 3) + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  have hpow : powFrob p k (⟨0, X ^ b, 0⟩ : CFunc3 D)
      = ⟨0, D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k), 0⟩ := by
    unfold powFrob
    simp only [zero_pow he1', mul_zero]
    rw [← pow_mul]
  rw [hpow]
  have hTne : (D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero)
  have hnorm : normPoly (⟨0, D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k), 0⟩ : CFunc3 D)
      = D * (D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k)) ^ 3 := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add, add_zero, sub_zero]
  have hTdeg : (D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k)).natDegree
      = 4 * ((p ^ k - 1) / 3) + b * p ^ k := by
    have hDq : (D ^ ((p ^ k - 1) / 3)).natDegree = 4 * ((p ^ k - 1) / 3) := by
      rw [Polynomial.natDegree_pow'
        (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
      ring
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero),
      hDq, Polynomial.natDegree_X_pow]
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD0 (pow_ne_zero 3 hTne),
    Polynomial.natDegree_pow'
      (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hTne)), hTdeg, hD]
  exact arith_B (p ^ k) ((p ^ k - 1) / 3) b hpk

/-- `C` 型单项式扭幂：`y²·x^c ↦ D^{2q}·x^{c·p^k}`，极点阶 `p^k·(8+3c)`。 -/
theorem poleOrder_powFrob_monoC (hD : D.natDegree = 4) (he1 : 0 < p ^ k)
    (h3 : 3 ∣ p ^ k - 1) (c : ℕ) :
    poleOrder (powFrob p k (⟨0, 0, X ^ c⟩ : CFunc3 D)) = p ^ k * (8 + 3 * c) := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have he1' : p ^ k ≠ 0 := he1.ne'
  have hpk : p ^ k = 3 * ((p ^ k - 1) / 3) + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  have hpow : powFrob p k (⟨0, 0, X ^ c⟩ : CFunc3 D)
      = ⟨0, 0, D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)⟩ := by
    unfold powFrob
    simp only [zero_pow he1', mul_zero]
    rw [← pow_mul]
  rw [hpow]
  have hTne : (D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero)
  have hnorm : normPoly (⟨0, 0, D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)⟩ : CFunc3 D)
      = D ^ 2 * (D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)) ^ 3 := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add, add_zero, sub_zero]
  have hTdeg : (D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)).natDegree
      = 8 * ((p ^ k - 1) / 3) + c * p ^ k := by
    have hDq : (D ^ (2 * ((p ^ k - 1) / 3))).natDegree = 4 * (2 * ((p ^ k - 1) / 3)) := by
      rw [Polynomial.natDegree_pow'
        (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
      ring
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero),
      hDq, Polynomial.natDegree_X_pow]
    rw [show 4 * (2 * ((p ^ k - 1) / 3)) = 8 * ((p ^ k - 1) / 3) by ring]
  have hDsq : (D ^ 2).natDegree = 8 := by
    rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD2 (pow_ne_zero 3 hTne),
    Polynomial.natDegree_pow'
      (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hTne)), hTdeg, hDsq]
  exact arith_C (p ^ k) ((p ^ k - 1) / 3) c hpk

/-- **单项式基扭幂的极点阶**：`poleOrder (powFrob p k (smono3 i)) = p^k · smonoWeight i`。 -/
theorem poleOrder_powFrob_smono3 (hD : D.natDegree = 4) {k : ℕ} (he1 : 0 < p ^ k)
    (h3 : 3 ∣ p ^ k - 1) (i : ℕ) :
    poleOrder (powFrob p k (smono3 (D := D) i)) = p ^ k * smonoWeight i := by
  rcases lt_or_ge i 3 with hi | hi
  · interval_cases i
    · have h : smono3 (D := D) 0 = ⟨X ^ 0, 0, 0⟩ := by
        unfold smono3
        rw [smonoWeight_zero]
        norm_num
      rw [h, poleOrder_powFrob_monoA, smonoWeight_zero]
    · have h : smono3 (D := D) 1 = ⟨X ^ 1, 0, 0⟩ := by
        unfold smono3
        rw [smonoWeight_one]
        norm_num
      rw [h, poleOrder_powFrob_monoA, smonoWeight_one]
    · have h : smono3 (D := D) 2 = ⟨0, X ^ 0, 0⟩ := by
        unfold smono3
        rw [smonoWeight_two]
        norm_num
      rw [h, poleOrder_powFrob_monoB hD he1 h3, smonoWeight_two]
  · unfold smono3
    rw [smonoWeight_ge_three hi]
    have hdiv := Nat.div_add_mod (i + 3) 3
    split
    · rw [poleOrder_powFrob_monoA]
      have h3q : 3 * ((i + 3) / 3) = i + 3 := by omega
      rw [h3q]
    · split
      · rw [poleOrder_powFrob_monoB hD he1 h3]
        have hdvd : 3 ∣ (i + 3 - 4) := by
          obtain ⟨q, hq⟩ : ∃ q, i + 3 = 3 * q + 1 := ⟨(i + 3) / 3, by omega⟩
          exact ⟨q - 1, by omega⟩
        rw [Nat.mul_div_cancel' hdvd]
        congr 1
        omega
      · rw [poleOrder_powFrob_monoC hD he1 h3]
        have hdvd : 3 ∣ (i + 3 - 8) := by
          obtain ⟨q, hq⟩ : ∃ q, i + 3 = 3 * q + 2 := ⟨(i + 3) / 3, by omega⟩
          exact ⟨q - 2, by omega⟩
        rw [Nat.mul_div_cancel' hdvd]
        congr 1
        omega

end Monomial

end CFunc3

end FormalDerivativeRiemann
