import FormalDerivativeRiemann.OddCharPointCount
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Perfect

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般基域上的三点特征与范数读数

把 `F5Exact` 的「逐元素等式」从基域 `𝔽₅` 推广到任意奇特征有限域 `k`。
对有限扩张 `K/k`（`#K = (#k)^n`）与 `x : K`，令 `P = minpoly k x`、`d = deg P`：

* `chiQ`：三点特征 `χ(P) = η(-1)^{deg P} ∏_{t∈{0,1,2}} η(P(t))`，且完全乘法；
* `quadraticChar_norm`：`η_K(z) = η_k(N_{K/k} z)`；
* `quadraticChar_M_eq_chiQ`：`η_K(M(x)) = χ(P)^{n/d}`，`M = X(X-1)(X-2)`。

这是把点集接回基域 Euler 系数的「读数」半边。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial IntermediateField

/-- 一般基域上的三点特征：`χ(P) = η(-1)^{deg P} · η(P(0))η(P(1))η(P(2))`。 -/
noncomputable def chiQ (k : Type*) [Field k] [Fintype k] [DecidableEq k] (P : k[X]) : ℤ :=
  quadraticChar k (-1) ^ P.natDegree
    * (quadraticChar k (P.eval 0) * quadraticChar k (P.eval 1) * quadraticChar k (P.eval 2))

theorem chiQ_mul {k : Type*} [Field k] [Fintype k] [DecidableEq k] (P Q : k[X]) :
    chiQ k (P * Q) = chiQ k P * chiQ k Q := by
  classical
  by_cases hP : P = 0
  · subst hP
    simp [chiQ]
  by_cases hQ : Q = 0
  · subst hQ
    simp [chiQ]
  unfold chiQ
  rw [natDegree_mul hP hQ, eval_mul, eval_mul, eval_mul, map_mul, map_mul, map_mul, pow_add]
  ring

/-- `q - 1` 整除 `q ^ n - 1`。 -/
theorem sub_one_dvd_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : q - 1 ∣ q ^ n - 1 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q hq
      have hstep : q ^ (m + 1) - 1 = q * (q ^ m - 1) + (q - 1) := by
        have hle : q ≤ q * q ^ m := Nat.le_mul_of_pos_right q (by positivity)
        have hX : q * q ^ m - q + q = q * q ^ m := Nat.sub_add_cancel hle
        calc q ^ (m + 1) - 1 = q * q ^ m - 1 := by rw [pow_succ, mul_comm]
          _ = (q * q ^ m - q) + q - 1 := by rw [hX]
          _ = (q * q ^ m - q) + (q - 1) := by rw [Nat.add_sub_assoc hq]
          _ = q * (q ^ m - 1) + (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih q) dvd_rfl

section NormChar

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **范数读二次特征**：`η_K(z) = η_k(N_{K/k} z)`。 -/
theorem quadraticChar_norm (hk : ringChar k ≠ 2) (n : ℕ) (hn : 1 ≤ n)
    (hcard : Fintype.card K = Fintype.card k ^ n) (z : K) :
    quadraticChar K z = quadraticChar k (Algebra.norm k z) := by
  classical
  have hkK : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq k K]; exact hk
  have hcardk : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have hqk1 : 0 < Fintype.card k - 1 := by omega
  by_cases hz : z = 0
  · subst hz
    rw [MulChar.map_zero, Algebra.norm_zero, MulChar.map_zero]
  -- 范数的幂公式
  have hncard : (Nat.card K - 1) / (Nat.card k - 1) = (Fintype.card K - 1) / (Fintype.card k - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hnormpow : algebraMap k K (Algebra.norm k z)
      = z ^ ((Fintype.card K - 1) / (Fintype.card k - 1)) := by
    rw [FiniteField.algebraMap_norm_eq_pow, hncard]
  have hMpos : 0 < (Fintype.card K - 1) / (Fintype.card k - 1) := by
    apply Nat.div_pos
    · have : Fintype.card k ≤ Fintype.card K := by
        rw [hcard]
        calc Fintype.card k = Fintype.card k ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card k ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    · exact hqk1
  have hNz : Algebra.norm k z ≠ 0 := by
    intro h
    apply hz
    have h1 : z ^ ((Fintype.card K - 1) / (Fintype.card k - 1)) = 0 := by
      rw [← hnormpow, h, map_zero]
    exact (pow_eq_zero_iff hMpos.ne').mp h1
  -- 指数算术
  have hqodd := FiniteField.odd_card_of_char_ne_two hk
  have hKodd := FiniteField.odd_card_of_char_ne_two hkK
  have hdvd : Fintype.card k - 1 ∣ Fintype.card K - 1 := by
    rw [hcard]
    exact sub_one_dvd_pow_sub_one (by omega) n
  have hMexp : (Fintype.card K - 1) / (Fintype.card k - 1) * (Fintype.card k / 2)
      = Fintype.card K / 2 := by
    have h1 : 2 * (Fintype.card k / 2) = Fintype.card k - 1 :=
      Nat.two_mul_odd_div_two hqodd
    have h2 : 2 * (Fintype.card K / 2) = Fintype.card K - 1 :=
      Nat.two_mul_odd_div_two hKodd
    have hMq : (Fintype.card K - 1) / (Fintype.card k - 1) * (Fintype.card k - 1)
        = Fintype.card K - 1 := Nat.div_mul_cancel hdvd
    have key : 2 * ((Fintype.card K - 1) / (Fintype.card k - 1) * (Fintype.card k / 2))
        = 2 * (Fintype.card K / 2) := by
      calc 2 * ((Fintype.card K - 1) / (Fintype.card k - 1) * (Fintype.card k / 2))
          = (Fintype.card K - 1) / (Fintype.card k - 1) * (2 * (Fintype.card k / 2)) := by ring
        _ = (Fintype.card K - 1) / (Fintype.card k - 1) * (Fintype.card k - 1) := by rw [h1]
        _ = Fintype.card K - 1 := hMq
        _ = 2 * (Fintype.card K / 2) := h2.symm
    exact Nat.mul_left_cancel (by norm_num) key
  -- 两侧的整数像相等
  have hkey : ((quadraticChar k (Algebra.norm k z) : ℤ) : K) = ((quadraticChar K z : ℤ) : K) := by
    have h1 : ((quadraticChar k (Algebra.norm k z) : ℤ) : K)
        = algebraMap k K ((quadraticChar k (Algebra.norm k z) : ℤ) : k) := by
      rw [map_intCast]
    rw [h1, quadraticChar_eq_pow_of_char_ne_two' hk, map_pow, hnormpow, ← pow_mul, hMexp,
      quadraticChar_eq_pow_of_char_ne_two' hkK]
  rcases quadraticChar_dichotomy hz with h | h
  · rcases quadraticChar_dichotomy hNz with h' | h'
    · rw [h, h']
    · exfalso
      rw [h, h'] at hkey
      push_cast at hkey
      exact Ring.neg_one_ne_one_of_char_ne_two hkK hkey
  · rcases quadraticChar_dichotomy hNz with h' | h'
    · exfalso
      rw [h, h'] at hkey
      push_cast at hkey
      exact Ring.neg_one_ne_one_of_char_ne_two hkK hkey.symm
    · rw [h, h']

end NormChar

/-! ## 范数读出的逐元素等式 -/

section NormEval

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- `t - x` 的范数等于极小多项式在 `t` 的取值 `n/d` 次幂。 -/
theorem norm_algebraMap_sub_gen (n : ℕ) (hfin : Module.finrank k K = n) (x : K) (t : k) :
    Algebra.norm k (algebraMap k K t - x)
      = (minpoly k x).eval t ^ (n / (minpoly k x).natDegree) := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hdl : Module.finrank k (k⟮x⟯) = (minpoly k x).natDegree :=
    IntermediateField.adjoin.finrank hx
  have htower : Module.finrank k (k⟮x⟯) * Module.finrank (k⟮x⟯) K = Module.finrank k K :=
    Module.finrank_mul_finrank k (k⟮x⟯) K
  have hm : Module.finrank (k⟮x⟯) K = n / (minpoly k x).natDegree := by
    have hdpos : (minpoly k x).natDegree ≠ 0 := (minpoly.natDegree_pos hx).ne'
    rw [hdl, hfin] at htower
    exact Nat.eq_div_of_mul_eq_right hdpos htower
  have hgen : algebraMap (k⟮x⟯) K (IntermediateField.AdjoinSimple.gen k x) = x :=
    IntermediateField.AdjoinSimple.algebraMap_gen k x
  have hst : algebraMap k K t
      = algebraMap (k⟮x⟯) K (algebraMap k (k⟮x⟯) t) :=
    (IsScalarTower.algebraMap_apply k (k⟮x⟯) K t).symm
  have hfactor : algebraMap k K t - x
      = algebraMap (k⟮x⟯) K (algebraMap k (k⟮x⟯) t -
          IntermediateField.AdjoinSimple.gen k x) := by
    rw [map_sub, hgen, ← hst]
  rw [hfactor, ← Algebra.norm_norm (R := k) (S := k⟮x⟯) (A := K),
    Algebra.norm_algebraMap, map_pow, hm]
  congr 1
  have h := norm_powerBasis_sub (IntermediateField.adjoin.powerBasis hx) t
  rw [IntermediateField.adjoin.powerBasis_gen] at h
  rw [h, IntermediateField.minpoly_gen]

/-- `x - t` 的范数：多出 `(-1)^n` 符号。 -/
theorem norm_sub_algebraMap_gen (n : ℕ) (hfin : Module.finrank k K = n) (x : K) (t : k) :
    Algebra.norm k (x - algebraMap k K t)
      = (-1) ^ n * (minpoly k x).eval t ^ (n / (minpoly k x).natDegree) := by
  have hneg1 : Algebra.norm k (-1 : K) = (-1) ^ Module.finrank k K := by
    rw [show (-1 : K) = algebraMap k K (-1) by simp, Algebra.norm_algebraMap]
  rw [show x - algebraMap k K t = (-1 : K) * (algebraMap k K t - x) by ring, map_mul, hneg1,
    norm_algebraMap_sub_gen n hfin x t, hfin]

/-- `M(x) = x(x-1)(x-2)` 的范数。 -/
theorem norm_M_gen (n : ℕ) (hfin : Module.finrank k K = n) (x : K) :
    Algebra.norm k (x * (x - 1) * (x - 2))
      = (-1) ^ n * ((minpoly k x).eval 0 * (minpoly k x).eval 1 * (minpoly k x).eval 2)
          ^ (n / (minpoly k x).natDegree) := by
  have hM : x * (x - 1) * (x - 2)
      = (x - algebraMap k K 0) * (x - algebraMap k K 1) * (x - algebraMap k K 2) := by
    simp only [map_zero, map_one, map_ofNat]
    ring
  rw [hM, map_mul, map_mul, norm_sub_algebraMap_gen n hfin x 0,
    norm_sub_algebraMap_gen n hfin x 1, norm_sub_algebraMap_gen n hfin x 2]
  rw [mul_pow, mul_pow]
  have h2 : ((-1 : k) ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨n, by ring⟩
  have h3 : ((-1 : k) ^ n) ^ 3 = (-1 : k) ^ n := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, h2, one_mul]
  generalize (minpoly k x).eval 0 ^ (n / (minpoly k x).natDegree) = A
  generalize (minpoly k x).eval 1 ^ (n / (minpoly k x).natDegree) = B
  generalize (minpoly k x).eval 2 ^ (n / (minpoly k x).natDegree) = C
  calc ((-1 : k) ^ n * A) * ((-1 : k) ^ n * B) * ((-1 : k) ^ n * C)
      = ((-1 : k) ^ n) ^ 3 * (A * B * C) := by ring
    _ = (-1 : k) ^ n * (A * B * C) := by rw [h3]

/-- 极小多项式次数整除扩张次数。 -/
theorem minpoly_natDegree_dvd_gen (n : ℕ) (hcard : Fintype.card K = Fintype.card k ^ n)
    (x : K) : (minpoly k x).natDegree ∣ n := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  refine (minpoly.irreducible hx).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X ?_
  have h1 : Nat.card k ^ n = Fintype.card K := by rw [Nat.card_eq_fintype_card, hcard]
  rw [h1, minpoly.dvd_iff, map_sub, map_pow, aeval_X, FiniteField.pow_card, sub_self]

/-- **逐元素等式**：`η_K(M(x)) = χ(P)^{n/d}`。 -/
theorem quadraticChar_M_eq_chiQ (hk : ringChar k ≠ 2) (n : ℕ) (hn : 1 ≤ n)
    (hcard : Fintype.card K = Fintype.card k ^ n) (hfin : Module.finrank k K = n) (x : K) :
    quadraticChar K (x * (x - 1) * (x - 2))
      = chiQ k (minpoly k x) ^ (n / (minpoly k x).natDegree) := by
  classical
  have hddvd : (minpoly k x).natDegree ∣ n := minpoly_natDegree_dvd_gen n hcard x
  have hdm : (minpoly k x).natDegree * (n / (minpoly k x).natDegree) = n :=
    Nat.mul_div_cancel' hddvd
  have hχ : quadraticChar k ((minpoly k x).eval 0 * (minpoly k x).eval 1
        * (minpoly k x).eval 2)
      = quadraticChar k ((minpoly k x).eval 0) * quadraticChar k ((minpoly k x).eval 1)
        * quadraticChar k ((minpoly k x).eval 2) := by
    rw [map_mul, map_mul]
  have hlhs : quadraticChar k ((-1) ^ n * ((minpoly k x).eval 0 * (minpoly k x).eval 1
        * (minpoly k x).eval 2) ^ (n / (minpoly k x).natDegree))
      = quadraticChar k (-1) ^ n * (quadraticChar k ((minpoly k x).eval 0)
        * quadraticChar k ((minpoly k x).eval 1)
        * quadraticChar k ((minpoly k x).eval 2)) ^ (n / (minpoly k x).natDegree) := by
    simp only [map_mul, map_pow, hχ]
  have hrhs : chiQ k (minpoly k x) ^ (n / (minpoly k x).natDegree)
      = quadraticChar k (-1) ^ n * (quadraticChar k ((minpoly k x).eval 0)
        * quadraticChar k ((minpoly k x).eval 1)
        * quadraticChar k ((minpoly k x).eval 2)) ^ (n / (minpoly k x).natDegree) := by
    unfold chiQ
    rw [mul_pow, ← pow_mul, hdm]
  rw [quadraticChar_norm hk n hn hcard, norm_M_gen n hfin x, hlhs, hrhs]

end NormEval
