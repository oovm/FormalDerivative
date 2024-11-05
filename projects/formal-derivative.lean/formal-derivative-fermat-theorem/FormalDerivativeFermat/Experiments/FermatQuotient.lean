import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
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

/-- 模 p 的费马商核 `L_p(t) = ∑_{k=1}^{p−1} t^k/k`。 -/
noncomputable def Lp (p : ℕ) (t : ZMod p) : ZMod p :=
  ∑ k ∈ Finset.range p, t ^ k * (k : ZMod p)⁻¹

/-- 系数约化：清分母和式在模 p 下逐项落在 `L_p`。 -/
lemma cast_sum_Lp {p : ℕ} (hp : p.Prime) (T : ZMod (p ^ 2)) :
    (ZMod.cast (∑ k ∈ Finset.range p, T ^ k * (k : ZMod (p ^ 2))⁻¹) : ZMod p) =
      Lp p (ZMod.cast T) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  let f : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hdiv (ZMod p)
  change f (∑ k ∈ Finset.range p, T ^ k * (k : ZMod (p ^ 2))⁻¹) = Lp p (f T)
  rw [map_sum]
  unfold Lp
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hinv : f ((k : ZMod (p ^ 2))⁻¹) = (k : ZMod p)⁻¹ := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp [ZMod.inv_zero]
    · have hklt : k < p := Finset.mem_range.mp hk
      have hkp : Nat.Coprime k p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (by
          intro hd
          exact absurd (Nat.le_of_dvd hkpos hd) (by omega))
      have hcop : Nat.Coprime k (p ^ 2) := hkp.pow_right 2
      have hkunit : (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one k hcop
      have hmul : (k : ZMod p) * f ((k : ZMod (p ^ 2))⁻¹) = 1 := by
        have h := congrArg f hkunit
        rw [map_mul, map_one, map_natCast] at h
        exact h
      have hkne : (k : ZMod p) ≠ 0 := by
        intro hzero
        rw [ZMod.natCast_eq_zero_iff] at hzero
        exact absurd (Nat.le_of_dvd hkpos hzero) (by omega)
      have h2 : (k : ZMod p) * (k : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hkne
      exact mul_left_cancel₀ hkne (hmul.trans h2.symm)
  rw [map_mul, map_pow, hinv]

/-- 在 `ℤ/p²` 中，`p·A = 0` 等价于约化 `Ā = 0`。 -/
lemma p_mul_eq_zero_iff_cast_eq_zero {p : ℕ} (hp : p.Prime) (A : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * A = 0 ↔ (ZMod.cast A : ZMod p) = 0 := by
  haveI : NeZero (p ^ 2) := ⟨Nat.ne_of_gt (pow_pos hp.pos 2)⟩
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val A]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [← ZMod.natCast_zmod_val A]
  rw [ZMod.cast_natCast hdiv, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h' : p * p ∣ p * A.val := by
      simpa [pow_two] using h
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h'
  · intro h
    have h' := mul_dvd_mul_left p h
    simpa [pow_two] using h'

/-- 模 p 同余的两个提升，其 p 次幂模 p² 相同。 -/
lemma pow_eq_of_modEq {p : ℕ} (hp : p.Prime) {a b : ZMod (p ^ 2)}
    (hab : (ZMod.cast a : ZMod p) = (ZMod.cast b : ZMod p)) : a ^ p = b ^ p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨Nat.ne_of_gt (pow_pos hp.pos 2)⟩
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hcast : (a.val : ZMod p) = (b.val : ZMod p) := by
    have h1 : (ZMod.cast a : ZMod p) = (a.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      exact ZMod.cast_natCast hdiv a.val
    have h2 : (ZMod.cast b : ZMod p) = (b.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val b]
      exact ZMod.cast_natCast hdiv b.val
    rw [← h1, ← h2]
    exact hab
  have hAB : ((a.val : ℤ) ≡ (b.val : ℤ) [ZMOD (p : ℤ)]) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact hcast
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hAB
  have hAc : (a.val : ℤ) = (b.val : ℤ) + (p : ℤ) * (-k) := by linarith
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  conv_rhs => rw [← ZMod.natCast_zmod_val b]
  have hAc' : ((a.val : ℕ) : ZMod (p ^ 2)) =
      ((b.val : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (-((k : ℤ) : ZMod (p ^ 2))) := by
    have h := congrArg (fun n : ℤ => (n : ZMod (p ^ 2))) hAc
    push_cast at h
    exact h
  rw [hAc', add_pow]
  rw [Finset.sum_eq_single p]
  · simp
  · intro j hj hjp
    have hjlt : j < p := by
      have := Finset.mem_range.mp hj
      omega
    have hterm : ((b.val : ℕ) : ZMod (p ^ 2)) ^ j *
        ((p : ZMod (p ^ 2)) * (-((k : ℤ) : ZMod (p ^ 2)))) ^ (p - j) *
        (Nat.choose p j : ZMod (p ^ 2)) = 0 := by
      by_cases hjm : j = p - 1
      · subst hjm
        have hsub : p - (p - 1) = 1 := by omega
        have hchoose : Nat.choose p (p - 1) = p := by
          have h := Nat.choose_succ_self_right (p - 1)
          rwa [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h
        rw [hsub, pow_one, hchoose]
        have hpp : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          rw [← Nat.cast_mul, show p * p = p ^ 2 by ring, ZMod.natCast_self]
        calc ((b.val : ℕ) : ZMod (p ^ 2)) ^ (p - 1) *
              ((p : ZMod (p ^ 2)) * (-((k : ℤ) : ZMod (p ^ 2)))) * (p : ZMod (p ^ 2))
            = ((b.val : ℕ) : ZMod (p ^ 2)) ^ (p - 1) * (-((k : ℤ) : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
          _ = 0 := by rw [hpp, mul_zero]
      · have hj2 : 2 ≤ p - j := by omega
        have hpzero : (p : ZMod (p ^ 2)) ^ (p - j) = 0 :=
          ZMod.natCast_pow_eq_zero_of_le p hj2
        rw [mul_pow, hpzero]
        simp
    exact hterm
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) hmem

/-- 约化非零的模 p² 元素是单位。 -/
lemma isUnit_of_cast_ne_zero {p : ℕ} (hp : p.Prime) {A : ZMod (p ^ 2)}
    (h : (ZMod.cast A : ZMod p) ≠ 0) : IsUnit A := by
  haveI : NeZero (p ^ 2) := ⟨Nat.ne_of_gt (pow_pos hp.pos 2)⟩
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hval : (ZMod.cast A : ZMod p) = (A.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val A]
    exact ZMod.cast_natCast hdiv A.val
  have hnot : ¬ p ∣ A.val := by
    intro hd
    apply h
    rw [hval, ZMod.natCast_eq_zero_iff]
    exact hd
  rw [← ZMod.natCast_zmod_val A, ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right 2

/-- 不被 p 整除的整数在模 p² 下是单位。 -/
lemma isUnit_intCast_of_not_dvd {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsUnit (x : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  have hx' : ¬ (p : ℤ).natAbs ∣ x.natAbs := by
    rwa [Int.natAbs_dvd_natAbs]
  have hx'' : ¬ p ∣ x.natAbs := by simpa using hx'
  have hcop : Nat.Coprime p x.natAbs := hp.coprime_iff_not_dvd.mpr hx''
  have hcop' : IsCoprime ((p : ℕ) : ℤ) x := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hcop
  have h2 : IsCoprime (((p : ℕ) : ℤ) ^ 2) x := IsCoprime.pow_left (m := 2) hcop'
  simpa [Nat.cast_pow] using h2

/-- 判定定理：模 p² 的单位费马解存在当且仅当 `L_p` 有非平凡零点。 -/
theorem fermat_unit_iff_exists_Lp_root {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ x y z : (ZMod (p ^ 2))ˣ,
        (x : ZMod (p ^ 2)) ^ p + (y : ZMod (p ^ 2)) ^ p = (z : ZMod (p ^ 2)) ^ p)
      ↔ ∃ t : ZMod p, t ≠ 0 ∧ t ≠ 1 ∧ Lp p t = 0 := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
    let R := ZMod (p ^ 2)
    let u : Rˣ := x * z⁻¹
    let v : Rˣ := y * z⁻¹
    have hzz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := by
      simp
    have hzpow : (z : R) ^ p * (((z⁻¹ : Rˣ) : R)) ^ p = 1 := by
      rw [← mul_pow, hzz, one_pow]
    have huv : (u : R) ^ p + (v : R) ^ p = 1 := by
      have h := congrArg (fun w : R => w * (((z⁻¹ : Rˣ) : R)) ^ p) hxyz
      rw [add_mul, hzpow, ← mul_pow, ← mul_pow] at h
      simpa [u, v, Units.val_mul] using h
    have hsum : (ZMod.cast (u : R) : ZMod p) + (ZMod.cast (v : R) : ZMod p) = 1 := by
      have h := congrArg (fun w : R => (ZMod.cast w : ZMod p)) huv
      rw [ZMod.cast_add hdiv, ZMod.cast_pow hdiv, ZMod.cast_pow hdiv,
          ZMod.cast_one hdiv, ZMod.pow_card, ZMod.pow_card] at h
      exact h
    let t : ZMod p := ZMod.cast (u : R)
    have ht0 : t ≠ 0 := by
      have hmap : IsUnit (ZMod.cast (u : R) : ZMod p) := by
        have h := IsUnit.map (ZMod.castHom hdiv (ZMod p)) (Units.isUnit u)
        simpa using h
      exact hmap.ne_zero
    have hv0 : (ZMod.cast (v : R) : ZMod p) ≠ 0 := by
      have hmap : IsUnit (ZMod.cast (v : R) : ZMod p) := by
        have h := IsUnit.map (ZMod.castHom hdiv (ZMod p)) (Units.isUnit v)
        simpa using h
      exact hmap.ne_zero
    have ht1 : t ≠ 1 := by
      intro ht
      apply hv0
      have hs : t + (ZMod.cast (v : R) : ZMod p) = 1 := hsum
      rw [ht] at hs
      linear_combination hs
    let S : R := ∑ k ∈ Finset.range p, (u : R) ^ k * (k : R)⁻¹
    have hS : (p : R) * S = 0 := by
      have heval := fermat_eval_identity hp hp2 (u : R)
      have hzero : 1 - (u : R) ^ p - (1 - (u : R)) ^ p = 0 := by
        have hmod : (ZMod.cast (v : R) : ZMod p) =
            (ZMod.cast (1 - (u : R)) : ZMod p) := by
          rw [ZMod.cast_sub hdiv, ZMod.cast_one hdiv]
          linear_combination hsum
        have hpow : (v : R) ^ p = (1 - (u : R)) ^ p := pow_eq_of_modEq hp hmod
        rw [← hpow]
        linear_combination -huv
      rw [← heval]
      exact hzero
    have hcastS : (ZMod.cast S : ZMod p) = 0 :=
      (p_mul_eq_zero_iff_cast_eq_zero hp S).mp hS
    have hLp : Lp p t = 0 := by
      have h1 := cast_sum_Lp hp (u : R)
      have h2 : Lp p t = (ZMod.cast S : ZMod p) := h1.symm
      rw [h2]
      exact hcastS
    exact ⟨t, ht0, ht1, hLp⟩
  · rintro ⟨t, ht0, ht1, hLp⟩
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
    let R := ZMod (p ^ 2)
    let T : R := (t.val : R)
    have hTcast : (ZMod.cast T : ZMod p) = t := by
      have h : (ZMod.cast ((t.val : ℕ) : ZMod (p ^ 2)) : ZMod p) = (t.val : ZMod p) :=
        ZMod.cast_natCast hdiv t.val
      exact h.trans (ZMod.natCast_zmod_val t)
    have hTunit : IsUnit T := isUnit_of_cast_ne_zero hp (by rw [hTcast]; exact ht0)
    have hYcast : (ZMod.cast (1 - T) : ZMod p) = 1 - t := by
      rw [ZMod.cast_sub hdiv, ZMod.cast_one hdiv, hTcast]
    have hYne : (ZMod.cast (1 - T) : ZMod p) ≠ 0 := by
      rw [hYcast]
      intro h
      exact ht1 (by linear_combination -h)
    have hYunit : IsUnit (1 - T) := isUnit_of_cast_ne_zero hp hYne
    let S : R := ∑ k ∈ Finset.range p, T ^ k * (k : R)⁻¹
    have hcastS : (ZMod.cast S : ZMod p) = 0 := by
      have h1 := cast_sum_Lp hp T
      rw [h1, hTcast]
      exact hLp
    have hpS : (p : R) * S = 0 := (p_mul_eq_zero_iff_cast_eq_zero hp S).mpr hcastS
    have hfinal : T ^ p + (1 - T) ^ p = 1 := by
      have h := fermat_eval_identity hp hp2 T
      rw [hpS] at h
      linear_combination -h
    obtain ⟨xu, hxu⟩ := hTunit
    obtain ⟨yu, hyu⟩ := hYunit
    refine ⟨xu, yu, 1, ?_⟩
    rw [hxu, hyu]
    simpa using hfinal

/-- 整数推论：若 `L_p` 只有平凡零点以外的零点不存在，则整数费马解被 p 整除。 -/
theorem prime_dvd_prod_of_fermat_int {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hroot : ¬ ∃ t : ZMod p, t ≠ 0 ∧ t ≠ 1 ∧ Lp p t = 0)
    {x y z : ℤ} (h : x ^ p + y ^ p = z ^ p) : (p : ℤ) ∣ x * y * z := by
  by_contra hnot
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro hd
    exact hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd y) z)
  have hpy : ¬ (p : ℤ) ∣ y := by
    intro hd
    exact hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd x) z)
  have hpz : ¬ (p : ℤ) ∣ z := by
    intro hd
    exact hnot (dvd_mul_of_dvd_right hd (x * y))
  obtain ⟨xu, hxu⟩ := isUnit_intCast_of_not_dvd hp hpx
  obtain ⟨yu, hyu⟩ := isUnit_intCast_of_not_dvd hp hpy
  obtain ⟨zu, hzu⟩ := isUnit_intCast_of_not_dvd hp hpz
  have hmod : (xu : ZMod (p ^ 2)) ^ p + (yu : ZMod (p ^ 2)) ^ p =
      (zu : ZMod (p ^ 2)) ^ p := by
    rw [hxu, hyu, hzu]
    have h' := congrArg (fun n : ℤ => (n : ZMod (p ^ 2))) h
    push_cast at h'
    exact h'
  exact hroot ((fermat_unit_iff_exists_Lp_root hp hp2).mp ⟨xu, yu, zu, hmod⟩)

/-- 整族构造：当 `p ≡ 1 (mod 6)` 时，模 p² 存在单位解。 -/
theorem exists_unit_solution_of_mod_six_eq_one {p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 1) :
    ∃ x y z : (ZMod (p ^ 2))ˣ,
      (x : ZMod (p ^ 2)) ^ p + (y : ZMod (p ^ 2)) ^ p = (z : ZMod (p ^ 2)) ^ p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp6
    norm_num at hp6
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hpdecomp : p = 6 * (p / 6) + 1 := by
    conv_lhs => rw [← Nat.div_add_mod p 6]
    rw [hp6]
  have h6 : 6 ∣ p - 1 := ⟨p / 6, by
    conv_lhs => rw [hpdecomp, Nat.add_sub_cancel]⟩
  have hp2le : 2 ≤ p := hp.two_le
  have hp4 : 4 ≤ p := by
    have h3 : p ≠ 3 := by
      intro h
      rw [h] at hp6
      norm_num at hp6
    omega
  have h3le : 3 ≤ p - 1 := by omega
  have h3 : 3 ∣ p - 1 := dvd_trans (by norm_num : 3 ∣ 6) h6
  obtain ⟨g, hg⟩ := (ZMod.isCyclic_units_prime hp).exists_ofOrder_eq_natCard
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hg' : orderOf g = p - 1 := by rw [hg, hcard]
  let ζ : (ZMod p)ˣ := g ^ ((p - 1) / 3)
  have hζ3u : ζ ^ 3 = 1 := by
    have hexp : (p - 1) / 3 * 3 = p - 1 := Nat.div_mul_cancel h3
    calc ζ ^ 3 = g ^ ((p - 1) / 3 * 3) := by rw [← pow_mul]
      _ = g ^ (p - 1) := by rw [hexp]
      _ = 1 := by rw [← hg']; exact pow_orderOf_eq_one g
  have hζ3 : (ζ : ZMod p) ^ 3 = 1 := by
    simpa using congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hζ3u
  have hζne : ζ ≠ 1 := by
    intro hζ
    have hdvd : orderOf g ∣ (p - 1) / 3 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      simpa [ζ] using hζ
    rw [hg'] at hdvd
    have hlt : (p - 1) / 3 < p - 1 :=
      Nat.div_lt_self (Nat.sub_pos_of_lt hp.one_lt) (by norm_num)
    have hposdiv : 0 < (p - 1) / 3 := Nat.div_pos h3le (by norm_num)
    have hle : p - 1 ≤ (p - 1) / 3 := Nat.le_of_dvd hposdiv hdvd
    omega
  let a : ZMod p := -(ζ : ZMod p)
  have ha3 : a ^ 3 = -1 := by
    show (-(ζ : ZMod p)) ^ 3 = -1
    rw [neg_pow, hζ3]
    norm_num
  have ha6 : a ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by norm_num, pow_mul, ha3]
    norm_num
  have hane : a ≠ -1 := by
    intro h
    apply hζne
    apply Units.ext
    exact neg_injective h
  have hap1 : a ^ (p - 1) = 1 := by
    have hexp : p - 1 = 6 * ((p - 1) / 6) := by
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel h6).symm
    rw [hexp, pow_mul, ha6, one_pow]
  have hap : a ^ p = a := by
    have h1 : a ^ p = a ^ (p - 1 + 1) := by
      congr 1
      omega
    rw [h1, pow_add, hap1, one_mul, pow_one]
  let A : ZMod (p ^ 2) := (a.val : ZMod (p ^ 2))
  have hAcast : (ZMod.cast A : ZMod p) = a := by
    have h : (ZMod.cast ((a.val : ℕ) : ZMod (p ^ 2)) : ZMod p) = (a.val : ZMod p) :=
      ZMod.cast_natCast hdiv a.val
    exact h.trans (ZMod.natCast_zmod_val a)
  let T : ZMod (p ^ 2) := A ^ p
  have hT3 : T ^ 3 = -1 := by
    have hcastA3 : (ZMod.cast (A ^ 3) : ZMod p) =
        (ZMod.cast (-1 : ZMod (p ^ 2)) : ZMod p) := by
      rw [ZMod.cast_pow hdiv, hAcast, ZMod.cast_neg hdiv, ZMod.cast_one hdiv, ha3]
    have hpow := pow_eq_of_modEq hp hcastA3
    have hneg : (-1 : ZMod (p ^ 2)) ^ p = -1 := (hp.odd_of_ne_two hp2).neg_one_pow
    calc T ^ 3 = (A ^ 3) ^ p := by
          simp only [T]
          rw [← pow_mul, ← pow_mul, Nat.mul_comm p 3]
      _ = (-1 : ZMod (p ^ 2)) ^ p := hpow
      _ = -1 := hneg
  have hTcast : (ZMod.cast T : ZMod p) = a := by
    rw [ZMod.cast_pow hdiv, hAcast, hap]
  have hT1ne : (ZMod.cast (T + 1) : ZMod p) ≠ 0 := by
    rw [ZMod.cast_add hdiv, ZMod.cast_one hdiv, hTcast]
    intro h
    exact hane (by linear_combination h)
  have hT1unit : IsUnit (T + 1) := isUnit_of_cast_ne_zero hp hT1ne
  have hfac : (T + 1) * (T ^ 2 - T + 1) = 0 := by
    have h : T ^ 3 + 1 = 0 := by rw [hT3]; ring
    calc (T + 1) * (T ^ 2 - T + 1) = T ^ 3 + 1 := by ring
      _ = 0 := h
  have hquad : T ^ 2 - T + 1 = 0 := by
    have h0 : (T + 1) * (T ^ 2 - T + 1) = (T + 1) * 0 := by rw [hfac, mul_zero]
    exact hT1unit.mul_left_cancel h0
  have hTmul : T * (1 - T) = 1 := by
    linear_combination -hquad
  have hTunit : IsUnit T := IsUnit.of_mul_eq_one (1 - T) hTmul
  have hYunit : IsUnit (1 - T) := IsUnit.of_mul_eq_one T (by rw [mul_comm]; exact hTmul)
  have hT6 : T ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by norm_num, pow_mul, hT3]
    norm_num
  have hTp1 : T ^ (p - 1) = 1 := by
    have hexp : p - 1 = 6 * ((p - 1) / 6) := by
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel h6).symm
    rw [hexp, pow_mul, hT6, one_pow]
  have hTp : T ^ p = T := by
    have h1 : T ^ p = T ^ (p - 1 + 1) := by
      congr 1
      omega
    rw [h1, pow_add, hTp1, one_mul, pow_one]
  have hYp : (1 - T) ^ p = 1 - T := by
    have h1 : (1 - T) ^ p * T = 1 := by
      have h2 : (1 - T) ^ p * T ^ p = 1 := by
        rw [← mul_pow, mul_comm (1 - T) T, hTmul, one_pow]
      rwa [hTp] at h2
    have h3 : (1 - T) * T = 1 := by rw [mul_comm]; exact hTmul
    exact hTunit.mul_right_cancel (h1.trans h3.symm)
  have hfinal : T ^ p + (1 - T) ^ p = 1 := by
    rw [hTp, hYp]
    ring
  obtain ⟨xu, hxu⟩ := hTunit
  obtain ⟨yu, hyu⟩ := hYunit
  refine ⟨xu, yu, 1, ?_⟩
  rw [hxu, hyu]
  simpa using hfinal

-- 验收样例一：p = 3，模 9 无单位解。
example : ¬ ∃ x y z : (ZMod 9)ˣ, (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 = (z : ZMod 9) ^ 3 := by
  decide

-- 验收样例二：p = 7，3^7 + (−2)^7 = 1 (mod 49)。
example : (3 : ZMod 49) ^ 7 + (-2 : ZMod 49) ^ 7 = 1 := by
  decide

end FormalDerivative
