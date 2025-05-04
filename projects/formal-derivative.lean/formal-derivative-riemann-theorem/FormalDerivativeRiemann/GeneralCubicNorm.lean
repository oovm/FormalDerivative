import FormalDerivativeRiemann.GeneralCubicL

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般分裂三次模的范数读数与扩域点数

把 `OddCharNormReading` 的逐元素等式从 `M=X(X-1)(X-2)` 推广到任意
`a,b,c ∈ k`。对有限扩张 `K/k`（`#K=(#k)^n`）与 `x : K`，令
`P = minpoly k x`、`d = deg P`：

* `norm_fabc_gen`：`N_{K/k}((x-a)(x-b)(x-c))
   = (-1)^n · (P(a)P(b)P(c))^{n/d}`；
* `quadraticChar_fabc_eq_chiQabc`：
  `η_K((x-a)(x-b)(x-c)) = χ_f(P)^{n/d}`；
* `sum_quadraticChar_f_eq_BQ`：
  `Σ_{x∈K} η_K((x-a)(x-b)(x-c)) = B_j`（`#K=(#k)^j`）。

这给出一般分裂三次曲线 `y²=(x-a)(x-b)(x-c)` 的点数偏差与 Euler 对数导数
系数 `B_j` 的逐层识别，是 `Sq_eq_BQ` 的一般化。注意本文件的等式不要求
`a,b,c` 互异；互异性只在 `GeneralCubicL` 的 L 多项式闭合中使用。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial IntermediateField
open scoped BigOperators

section NormFabc

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- `(x-a)(x-b)(x-c)` 的范数。 -/
theorem norm_fabc_gen (a b c : k) (n : ℕ) (hfin : Module.finrank k K = n) (x : K) :
    Algebra.norm k ((x - algebraMap k K a) * (x - algebraMap k K b) * (x - algebraMap k K c))
      = (-1) ^ n * (((minpoly k x).eval a * (minpoly k x).eval b
          * (minpoly k x).eval c) ^ (n / (minpoly k x).natDegree)) := by
  rw [map_mul, map_mul, norm_sub_algebraMap_gen n hfin x a,
    norm_sub_algebraMap_gen n hfin x b, norm_sub_algebraMap_gen n hfin x c]
  rw [mul_pow, mul_pow]
  have h2 : ((-1 : k) ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨n, by ring⟩
  have h3 : ((-1 : k) ^ n) ^ 3 = (-1 : k) ^ n := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, h2, one_mul]
  generalize (minpoly k x).eval a ^ (n / (minpoly k x).natDegree) = A
  generalize (minpoly k x).eval b ^ (n / (minpoly k x).natDegree) = B
  generalize (minpoly k x).eval c ^ (n / (minpoly k x).natDegree) = C
  calc ((-1 : k) ^ n * A) * ((-1 : k) ^ n * B) * ((-1 : k) ^ n * C)
      = ((-1 : k) ^ n) ^ 3 * (A * B * C) := by ring
    _ = (-1 : k) ^ n * (A * B * C) := by rw [h3]

/-- **逐元素等式**：`η_K((x-a)(x-b)(x-c)) = χ_f(P)^{n/d}`。 -/
theorem quadraticChar_fabc_eq_chiQabc (a b c : k) (hk : ringChar k ≠ 2) (n : ℕ)
    (hn : 1 ≤ n) (hcard : Fintype.card K = Fintype.card k ^ n)
    (hfin : Module.finrank k K = n) (x : K) :
    quadraticChar K ((x - algebraMap k K a) * (x - algebraMap k K b)
        * (x - algebraMap k K c))
      = chiQabc a b c (minpoly k x) ^ (n / (minpoly k x).natDegree) := by
  classical
  have hddvd : (minpoly k x).natDegree ∣ n := minpoly_natDegree_dvd_gen n hcard x
  have hdm : (minpoly k x).natDegree * (n / (minpoly k x).natDegree) = n :=
    Nat.mul_div_cancel' hddvd
  have hχ : quadraticChar k ((minpoly k x).eval a * (minpoly k x).eval b
        * (minpoly k x).eval c)
      = quadraticChar k ((minpoly k x).eval a) * quadraticChar k ((minpoly k x).eval b)
        * quadraticChar k ((minpoly k x).eval c) := by
    rw [map_mul, map_mul]
  have hlhs : quadraticChar k ((-1) ^ n * ((minpoly k x).eval a * (minpoly k x).eval b
        * (minpoly k x).eval c) ^ (n / (minpoly k x).natDegree))
      = quadraticChar k (-1) ^ n * (quadraticChar k ((minpoly k x).eval a)
        * quadraticChar k ((minpoly k x).eval b)
        * quadraticChar k ((minpoly k x).eval c)) ^ (n / (minpoly k x).natDegree) := by
    simp only [map_mul, map_pow, hχ]
  have hrhs : chiQabc a b c (minpoly k x) ^ (n / (minpoly k x).natDegree)
      = quadraticChar k (-1) ^ n * (quadraticChar k ((minpoly k x).eval a)
        * quadraticChar k ((minpoly k x).eval b)
        * quadraticChar k ((minpoly k x).eval c)) ^ (n / (minpoly k x).natDegree) := by
    unfold chiQabc
    rw [mul_pow, ← pow_mul, hdm]
  rw [quadraticChar_norm hk n hn hcard, norm_fabc_gen a b c n hfin x, hlhs, hrhs]

/-- **点数偏差按极小多项式分组**：`Σ_x η_K((x-a)(x-b)(x-c)) = B_j`。 -/
theorem sum_quadraticChar_f_eq_BQ (a b c : k) (j : ℕ) (hj : 1 ≤ j)
    (hk : ringChar k ≠ 2) (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((∑ x : K, quadraticChar K ((x - algebraMap k K a) * (x - algebraMap k K b)
        * (x - algebraMap k K c)) : ℤ) : ℂ) = BQ (chiQCabc a b c) j := by
  classical
  have hfin : Module.finrank k K = j := finrank_eq_of_card_pow hcard
  push_cast
  have hstep : ∀ x : K, (quadraticChar K ((x - algebraMap k K a) * (x - algebraMap k K b)
        * (x - algebraMap k K c)) : ℂ)
      = ∑ P ∈ irrMonicFinsetLEQ (k := k) j,
          (if minpoly k x = P then chiQCabc a b c P ^ (j / P.natDegree) else 0) := by
    intro x
    have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have hmem : minpoly k x ∈ irrMonicFinsetLEQ (k := k) j := by
      rw [mem_irrMonicFinsetLEQ]
      exact ⟨minpoly.monic hx, minpoly.irreducible hx,
        Nat.le_of_dvd (by omega) (minpoly_natDegree_dvd_gen j hcard x)⟩
    rw [quadraticChar_fabc_eq_chiQabc a b c hk j hj hcard hfin x]
    push_cast
    unfold chiQCabc
    rw [Finset.sum_eq_single (minpoly k x)]
    · rw [if_pos rfl]
    · intro P _ hP
      rw [if_neg (fun h => hP h.symm)]
    · exact fun hnot => absurd hmem hnot
  rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
  have hinner : ∀ P ∈ irrMonicFinsetLEQ (k := k) j,
      (∑ x : K, (if minpoly k x = P then chiQCabc a b c P ^ (j / P.natDegree) else 0))
        = (if P.natDegree ∣ j
            then (P.natDegree : ℂ) * chiQCabc a b c P ^ (j / P.natDegree)
            else 0) := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLEQ.mp hP
    have hcard' := card_minpoly_fiber_gen j hcard hPm hPi
    rw [← Finset.sum_filter, Finset.sum_const, hcard', nsmul_eq_mul]
    by_cases hdj : P.natDegree ∣ j
    · rw [if_pos hdj, if_pos hdj]
    · rw [if_neg hdj, if_neg hdj, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_irrMonicFinsetLEQ_BQ (chiQCabc a b c) j hj

/-- 一般分裂三次曲线在 `K` 上的仿射点数。 -/
theorem card_pts_fabc (a b c : k) (hk : ringChar k ≠ 2) :
    ((univ.filter (fun p : K × K => p.2 ^ 2
        = (p.1 - algebraMap k K a) * (p.1 - algebraMap k K b)
          * (p.1 - algebraMap k K c))).card : ℤ)
      = Fintype.card K + ∑ x : K, quadraticChar K ((x - algebraMap k K a)
          * (x - algebraMap k K b) * (x - algebraMap k K c)) := by
  have hkK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
  exact card_pts_eq (K := K) hkK
    (fun x : K => (x - algebraMap k K a) * (x - algebraMap k K b) * (x - algebraMap k K c))

/-- **仿射点数偏差 = Euler 系数**：`N_aff(K) - #K = B_j`。 -/
theorem Naff_fabc_sub_card_eq_BQ (a b c : k) (j : ℕ) (hj : 1 ≤ j)
    (hk : ringChar k ≠ 2) (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((((univ.filter (fun p : K × K => p.2 ^ 2
        = (p.1 - algebraMap k K a) * (p.1 - algebraMap k K b)
          * (p.1 - algebraMap k K c))).card : ℤ) - Fintype.card K : ℤ) : ℂ)
      = BQ (chiQCabc a b c) j := by
  classical
  have hkK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
  have h2 : ((univ.filter (fun p : K × K => p.2 ^ 2
        = (p.1 - algebraMap k K a) * (p.1 - algebraMap k K b)
          * (p.1 - algebraMap k K c))).card : ℤ) - Fintype.card K
      = ∑ x : K, quadraticChar K ((x - algebraMap k K a) * (x - algebraMap k K b)
          * (x - algebraMap k K c)) := by
    rw [card_pts_fabc a b c hk]
    ring
  rw [h2]
  exact sum_quadraticChar_f_eq_BQ a b c j hj hk hcard

/-! ## Euler 系数的一阶、二阶读数与递推 -/

/-- `B_1 = S_f`。 -/
theorem BQabc_one (a b c : k) :
    BQ (chiQCabc a b c) 1 = (Sf a b c : ℂ) := by
  have h := double_countingQ (chiQCabc_one a b c) (chiQCabc_mul a b c) 1 le_rfl
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, AQabc_zero, AQabc_one] at h
  simp only [Nat.cast_one, one_mul, mul_one] at h
  exact h.symm

/-- `B_2 = 2q - S_f²`。 -/
theorem BQabc_two {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    BQ (chiQCabc a b c) 2 = 2 * (Fintype.card k : ℂ) - (Sf a b c : ℂ) ^ 2 := by
  have h := double_countingQ (chiQCabc_one a b c) (chiQCabc_mul a b c) 2 (by norm_num)
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_singleton,
    show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl] at h
  rw [AQabc_two hab hac hbc hk, AQabc_one, AQabc_zero, BQabc_one, mul_one] at h
  linear_combination -h

/-- **二阶递推**：`B_{n+2} = -S_f B_{n+1} - q B_n`。 -/
theorem BQabc_recurrence {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    BQ (chiQCabc a b c) (n + 2)
      = -(Sf a b c : ℂ) * BQ (chiQCabc a b c) (n + 1)
        - (Fintype.card k : ℂ) * BQ (chiQCabc a b c) n := by
  have h := double_countingQ (chiQCabc_one a b c) (chiQCabc_mul a b c) (n + 2) (by omega)
  have hsub : ({n, n + 1, n + 2} : Finset ℕ) ⊆ Finset.Icc 1 (n + 2) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    rcases hj with rfl | rfl | rfl <;> omega
  have hzero : ∀ j ∈ Finset.Icc 1 (n + 2), j ∉ ({n, n + 1, n + 2} : Finset ℕ) →
      BQ (chiQCabc a b c) j * AQ (chiQCabc a b c) (n + 2 - j) = 0 := by
    intro j hj hjn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjn
    have hj2 : j ≤ n + 2 := (Finset.mem_Icc.mp hj).2
    have hge : 3 ≤ n + 2 - j := by
      rcases Nat.lt_or_ge j (n + 2) with hlt | hge
      · have h1 : j ≠ n := fun hh => hjn (Or.inl hh)
        have h2 : j ≠ n + 1 := fun hh => hjn (Or.inr (Or.inl hh))
        omega
      · have h3 : j = n + 2 := by omega
        exact absurd h3 (fun hh => hjn (Or.inr (Or.inr hh)))
    rw [AQabc_eq_zero hab hac hbc hk (n + 2 - j) hge, mul_zero]
  have h3 : (∑ j ∈ ({n, n + 1, n + 2} : Finset ℕ),
        BQ (chiQCabc a b c) j * AQ (chiQCabc a b c) (n + 2 - j))
      = BQ (chiQCabc a b c) n * (Fintype.card k : ℂ)
        + BQ (chiQCabc a b c) (n + 1) * (Sf a b c : ℂ)
        + BQ (chiQCabc a b c) (n + 2) := by
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_singleton,
      show n + 2 - n = 2 from by omega, show n + 2 - (n + 1) = 1 from by omega,
      show n + 2 - (n + 2) = 0 from by omega,
      AQabc_two hab hac hbc hk, AQabc_one, AQabc_zero, mul_one]
    ring
  rw [← Finset.sum_subset hsub hzero, h3, AQabc_eq_zero hab hac hbc hk (n + 2) (by omega),
    mul_zero] at h
  linear_combination -h

end NormFabc

end FormalDerivativeRiemann
