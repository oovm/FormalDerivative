import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# 模 p² 第一层：费马商的二项式核

记 R = ℤ/p²，L_p(T)=∑_{k=1}^{p−1} T^k/k ∈ ℤ/p[T]。本文件形式化判据所需的
二项式核心：对奇素数 p，

`1 − T^p − (1 − T)^p ≡ p · L_p(T)  (mod p²)`。

证明分三步：
* `choose_pred_eq_neg_one`：`C(p−1,k) ≡ (−1)^k (mod p)`；
* `choose_congruence`：`(−1)^{k+1} C(p,k) ≡ p/k (mod p²)`；
* `fermat_poly_identity` / `fermat_eval_identity`：逐项求和得到上式。

文件末给出两个方向的验收样例：p=3 的模 9 排除，与 p=7 的模 49 单位解。
-/

open Polynomial Finset
open scoped BigOperators

namespace FormalDerivative

/-- `C(p−1,k) ≡ (−1)^k (mod p)`。 -/
lemma choose_pred_eq_neg_one {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ≤ p - 1) :
    ((Nat.choose (p - 1) k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      haveI : Fact p.Prime := ⟨hp⟩
      have hk' : k ≤ p - 1 := by omega
      have ihk := ih hk'
      have hchoose : Nat.choose (p - 1) (k + 1) * (k + 1) = Nat.choose (p - 1) k * (p - 1 - k) :=
        Nat.choose_succ_right_eq (p - 1) k
      have h := congrArg (fun n : ℕ => (n : ZMod p)) hchoose
      push_cast at h
      rw [ihk] at h
      have hpk : ((p - 1 - k : ℕ) : ZMod p) = -(k + 1 : ZMod p) := by
        have hsum : (p - 1 - k) + (k + 1) = p := by omega
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hsum
        push_cast at hcast
        rw [show ((p : ℕ) : ZMod p) = 0 by simp] at hcast
        linear_combination hcast
      rw [hpk] at h
      have hunit : (↑k + 1 : ZMod p) ≠ 0 := by
        have hk1 : ((k + 1 : ℕ) : ZMod p) = (↑k + 1 : ZMod p) := by push_cast; ring
        rw [← hk1]
        intro hzero
        rw [ZMod.natCast_eq_zero_iff] at hzero
        have hlt : k + 1 < p := by omega
        have hpos : 0 < k + 1 := Nat.succ_pos k
        exact absurd (Nat.le_of_dvd hpos hzero) (by omega)
      rw [pow_succ]
      apply mul_right_cancel₀ hunit
      calc Nat.choose (p - 1) (k + 1) * (↑k + 1)
          = ((-1 : ZMod p) ^ k) * (-(↑k + 1)) := h
        _ = ((-1 : ZMod p) ^ k * (-1)) * (↑k + 1) := by ring

/-- `(−1)^{k+1} C(p,k) ≡ p/k (mod p²)`。 -/
lemma choose_congruence {p : ℕ} (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    ((-1 : ZMod (p ^ 2)) ^ (k + 1) * (Nat.choose p k : ZMod (p ^ 2))) =
      (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hkp : Nat.Coprime k p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact absurd (Nat.le_of_dvd (by omega : 0 < k) hdvd) (by omega))
  have hcop : Nat.Coprime k (p ^ 2) := hkp.pow_right 2
  have hkunit : (k : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) = 1 :=
    ZMod.coe_mul_inv_eq_one k hcop
  have halt := choose_pred_eq_neg_one hp (k - 1) (by omega)
  have hCint : ((Nat.choose (p - 1) (k - 1) : ℕ) : ℤ) ≡ (-1 : ℤ) ^ (k - 1) [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact halt
  have hmul : (p : ℤ) * ((Nat.choose (p - 1) (k - 1) : ℕ) : ℤ) ≡
      (p : ℤ) * (-1 : ℤ) ^ (k - 1) [ZMOD (p : ℤ) * (p : ℤ)] := hCint.mul_left'
  have hz : (p : ZMod (p ^ 2)) * ((Nat.choose (p - 1) (k - 1) : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (k - 1)) := by
    have hmul' : (p : ℤ) * ((Nat.choose (p - 1) (k - 1) : ℕ) : ℤ) ≡
        (p : ℤ) * (-1 : ℤ) ^ (k - 1) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      simpa [pow_two] using hmul
    have hcast := (ZMod.intCast_eq_intCast_iff
      ((p : ℤ) * ((Nat.choose (p - 1) (k - 1) : ℕ) : ℤ))
      ((p : ℤ) * (-1 : ℤ) ^ (k - 1)) (p ^ 2)).mpr hmul'
    push_cast at hcast
    exact hcast
  have hchoose : p * Nat.choose (p - 1) (k - 1) = Nat.choose p k * k := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel hk1] using h
  have hchoose_z : (p : ZMod (p ^ 2)) * ((Nat.choose (p - 1) (k - 1) : ℕ) : ZMod (p ^ 2)) =
      (Nat.choose p k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hchoose
    push_cast at this
    exact this
  have hCk : (Nat.choose p k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (k - 1)) := by
    rw [← hchoose_z, hz]
  have hC : (Nat.choose p k : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (k - 1)) * (k : ZMod (p ^ 2))⁻¹ := by
    calc (Nat.choose p k : ZMod (p ^ 2))
        = (Nat.choose p k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by
          rw [mul_assoc, hkunit, mul_one]
      _ = ((p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (k - 1))) * (k : ZMod (p ^ 2))⁻¹ := by
          rw [hCk]
  rw [hC]
  have hsign : (-1 : ZMod (p ^ 2)) ^ (k + 1) * (-1 : ZMod (p ^ 2)) ^ (k - 1) = 1 := by
    rw [← pow_add]
    have hexp : k + 1 + (k - 1) = 2 * k := by omega
    rw [hexp, pow_mul]
    norm_num
  calc (-1 : ZMod (p ^ 2)) ^ (k + 1) * ((p : ZMod (p ^ 2)) * (-1) ^ (k - 1) * (k : ZMod (p ^ 2))⁻¹)
      = (p : ZMod (p ^ 2)) * (((-1 : ZMod (p ^ 2)) ^ (k + 1) * (-1) ^ (k - 1))) * (k : ZMod (p ^ 2))⁻¹ := by ring
    _ = (p : ZMod (p ^ 2)) * 1 * (k : ZMod (p ^ 2))⁻¹ := by rw [hsign]
    _ = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by ring

/-- `(1−X)^p` 的 `X^k` 系数为 `(−1)^k C(p,k)`（`k ≤ p`）。 -/
lemma coeff_one_sub_X_pow {p : ℕ} (hpodd : Odd p) {k : ℕ} (hk_le : k ≤ p) :
    (((1 - X) ^ p : (ZMod (p ^ 2))[X]).coeff k) =
      (-1 : ZMod (p ^ 2)) ^ k * (Nat.choose p k : ZMod (p ^ 2)) := by
  let R := (ZMod (p ^ 2))[X]
  have h1 : (1 - X : R) = -(X + C (-1) : R) := by
    rw [map_neg, map_one]
    ring
  rw [h1, neg_pow, hpodd.neg_one_pow]
  have hmul : ((-1 : R) * (X + C (-1) : R) ^ p) = -((X + C (-1) : R) ^ p) := by ring
  rw [hmul, Polynomial.coeff_neg, Polynomial.coeff_X_add_C_pow]
  rcases Nat.even_or_odd k with hk | hk
  · have hpk : Odd (p - k) := Nat.Odd.sub_even hk_le hpodd hk
    rw [hk.neg_one_pow, hpk.neg_one_pow]
    ring
  · have hpk : Even (p - k) := Nat.Odd.sub_odd hpodd hk
    rw [hk.neg_one_pow, hpk.neg_one_pow]
    ring

/-- 清分母多项式 `∑_{k=1}^{p−1} X^k/k`（在 `(ℤ/p²)[X]` 中）。 -/
noncomputable def LpPoly (p : ℕ) : (ZMod (p ^ 2))[X] :=
  ∑ k ∈ Finset.range p, C ((k : ZMod (p ^ 2))⁻¹) * X ^ k

lemma coeff_LpPoly (p k : ℕ) :
    (LpPoly p).coeff k = if h : k < p then ((k : ZMod (p ^ 2))⁻¹) else 0 := by
  unfold LpPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p
  · rw [dif_pos hk]
    rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro i hi hik
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hik), mul_zero]
    · intro hknot
      exact absurd (Finset.mem_range.mpr hk) hknot
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≠ k := by
      intro h
      subst h
      exact hk (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hik), mul_zero]

/-- 核心二项式恒等式：`1 − X^p − (1−X)^p = p · L_p(X)` 于 `(ℤ/p²)[X]`。 -/
lemma fermat_poly_identity {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (1 - X ^ p - (1 - X) ^ p : (ZMod (p ^ 2))[X]) = C (p : ZMod (p ^ 2)) * LpPoly p := by
  ext k
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    coeff_LpPoly]
  by_cases hk : k < p
  · rw [dif_pos hk, Polynomial.coeff_X_pow, if_neg (by omega : k ≠ p)]
    rw [coeff_one_sub_X_pow (hp.odd_of_ne_two hp2) (le_of_lt hk)]
    by_cases hk0 : k = 0
    · subst hk0
      simp
      rw [ZMod.inv_zero, mul_zero]
    · rw [if_neg hk0]
      have hk1 : 1 ≤ k := by omega
      rw [show (-1 : ZMod (p ^ 2)) ^ k * (Nat.choose p k : ZMod (p ^ 2)) =
          -((-1 : ZMod (p ^ 2)) ^ (k + 1) * (Nat.choose p k : ZMod (p ^ 2))) by
        rw [show (-1 : ZMod (p ^ 2)) ^ k = -(-1) ^ (k + 1) by rw [pow_succ]; ring]
        ring]
      rw [choose_congruence hp k hk1 (by omega)]
      ring
  · rw [dif_neg hk, mul_zero]
    have hkge : p ≤ k := by omega
    rcases eq_or_lt_of_le hkge with rfl | hlt
    · rw [Polynomial.coeff_X_pow, if_pos rfl]
      rw [coeff_one_sub_X_pow (hp.odd_of_ne_two hp2) (le_refl p)]
      rw [Nat.choose_self, Nat.cast_one, (hp.odd_of_ne_two hp2).neg_one_pow]
      rw [if_neg hp.ne_zero]
      ring
    · rw [Polynomial.coeff_X_pow, if_neg (by omega : k ≠ p)]
      have hdeg : ((1 - X) ^ p : (ZMod (p ^ 2))[X]).natDegree < k := by
        have h1 : ((1 - X : (ZMod (p ^ 2))[X]).natDegree) ≤ 1 := by
          have hX : (X : (ZMod (p ^ 2))[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
          exact (Polynomial.natDegree_sub_le (1 : (ZMod (p ^ 2))[X]) X).trans
            (max_le (by simp) hX)
        have h2 : ((1 - X) ^ p : (ZMod (p ^ 2))[X]).natDegree ≤
            p * (1 - X : (ZMod (p ^ 2))[X]).natDegree := Polynomial.natDegree_pow_le
        have h3 : p * (1 - X : (ZMod (p ^ 2))[X]).natDegree ≤ p := by
          simpa using Nat.mul_le_mul_left p h1
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
      rw [if_neg (by omega : ¬ k = 0)]
      ring

/-- 求值形式：对任意 `T : ℤ/p²`，`1 − T^p − (1−T)^p = p · ∑ T^k/k`。 -/
lemma fermat_eval_identity {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (T : ZMod (p ^ 2)) :
    1 - T ^ p - (1 - T) ^ p =
      (p : ZMod (p ^ 2)) * ∑ k ∈ Finset.range p, T ^ k * (k : ZMod (p ^ 2))⁻¹ := by
  have h := congrArg (Polynomial.eval T) (fermat_poly_identity hp hp2)
  simp only [LpPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

-- 验收样例一：p = 3，模 9 无单位解。
example : ¬ ∃ x y z : (ZMod 9)ˣ, (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 = (z : ZMod 9) ^ 3 := by
  decide

-- 验收样例二：p = 7，3^7 + (−2)^7 = 1 (mod 49)。
example : (3 : ZMod 49) ^ 7 + (-2 : ZMod 49) ^ 7 = 1 := by
  decide

end FormalDerivative
