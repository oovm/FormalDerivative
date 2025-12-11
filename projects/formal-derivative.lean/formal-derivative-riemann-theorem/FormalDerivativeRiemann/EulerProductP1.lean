import FormalDerivativeRiemann.OddCharSplittingBias

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 有理函数域 `P¹` 的 Euler 乘积（逻辑块 E1）

ζ 函数的素位形式 `ζ(u) = ∏_{P} (1 − u^{deg P})^{-1}` 在系数层面等价于：
第 `j` 个 Euler 系数 `B_j` 等于 `q^j`（首一 `j` 次多项式的个数）。

* `AQ_one_eq`：`AQ 1 n = q^n`（首一多项式计数）；
* **`BQ_one_eq`**：`j ≥ 1` 时 `BQ 1 j = q^j`（由 `double_countingQ` 归纳）；
* **`sum_divisors_irrMonic_card`**：`Σ_{d | j} d·I_q(d) = q^j`，其中 `I_q(d)` 是
  `d` 次首一不可约多项式的个数——这就是 `P¹` 的 Euler 乘积
  `∏_P (1 − u^{deg P})^{-1} = 1/(1−qu)` 的对数导数系数形式。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- `AQ 1 n = q^n`。 -/
theorem AQ_one_eq (n : ℕ) :
    AQ (fun _ : k[X] => (1 : ℂ)) n = (Fintype.card k : ℂ) ^ n := by
  classical
  unfold AQ
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_monicFinsetQ, Nat.cast_pow]

/-- **`P¹` 的 Euler 系数**：`BQ 1 j = q^j`（`j ≥ 1`）。 -/
theorem BQ_one_eq {j : ℕ} (hj : 1 ≤ j) :
    BQ (fun _ : k[X] => (1 : ℂ)) j = (Fintype.card k : ℂ) ^ j := by
  classical
  have hχ1 : (fun _ : k[X] => (1 : ℂ)) (1 : k[X]) = 1 := rfl
  have hχmul : ∀ P Q : k[X],
      (fun _ : k[X] => (1 : ℂ)) (P * Q)
        = (fun _ : k[X] => (1 : ℂ)) P * (fun _ : k[X] => (1 : ℂ)) Q :=
    fun P Q => by simp
  have hA : ∀ n : ℕ, AQ (fun _ : k[X] => (1 : ℂ)) n = (Fintype.card k : ℂ) ^ n :=
    AQ_one_eq
  have hA0 : AQ (fun _ : k[X] => (1 : ℂ)) 0 = 1 := by rw [hA]; norm_num
  -- 强归纳：已知所有 `1 ≤ i < m` 的 `B_i` 时求 `B_m`
  revert hj
  refine Nat.strong_induction_on j ?_
  intro m ih hm
  have hrec := double_countingQ (χ := fun _ : k[X] => (1 : ℂ)) hχ1 hχmul m (by omega)
  rw [hA m] at hrec
  have hmem : m ∈ Finset.Icc 1 m := by
    rw [Finset.mem_Icc]
    exact ⟨hm, le_rfl⟩
  rw [← Finset.add_sum_erase (Finset.Icc 1 m)
    (fun i => BQ (fun _ : k[X] => (1 : ℂ)) i
      * AQ (fun _ : k[X] => (1 : ℂ)) (m - i)) hmem] at hrec
  have hrest : (∑ i ∈ (Finset.Icc 1 m).erase m,
      BQ (fun _ : k[X] => (1 : ℂ)) i
        * AQ (fun _ : k[X] => (1 : ℂ)) (m - i))
      = ((m - 1 : ℕ) : ℂ) * (Fintype.card k : ℂ) ^ m := by
    rw [show (∑ i ∈ (Finset.Icc 1 m).erase m,
        BQ (fun _ : k[X] => (1 : ℂ)) i
          * AQ (fun _ : k[X] => (1 : ℂ)) (m - i))
        = ∑ i ∈ (Finset.Icc 1 m).erase m,
            (Fintype.card k : ℂ) ^ m from by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_erase, Finset.mem_Icc] at hi
      obtain ⟨him, h1i, hile⟩ := hi
      rw [ih i (by omega) (by omega), hA (m - i), ← pow_add,
        show i + (m - i) = m from by omega]]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.card_erase_of_mem hmem,
      show (Finset.Icc 1 m).card = m from by rw [Nat.card_Icc]; omega]
  rw [hrest] at hrec
  rw [show m - m = 0 from Nat.sub_self m, hA0, mul_one] at hrec
  have hcast : ((m : ℕ) : ℂ) - ((m - 1 : ℕ) : ℂ) = 1 := by
    have h1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have h2 : ((m - 1 : ℕ) : ℂ) + 1 = ((m : ℕ) : ℂ) := by
      have h3 := congrArg (fun t : ℕ => (t : ℂ)) h1
      simpa using h3
    rw [← h2]
    ring
  have hB : BQ (fun _ : k[X] => (1 : ℂ)) m
      = ((m : ℕ) : ℂ) * (Fintype.card k : ℂ) ^ m
        - ((m - 1 : ℕ) : ℂ) * (Fintype.card k : ℂ) ^ m := by
    rw [hrec]
    ring
  rw [hB, ← sub_mul, hcast, one_mul]

/-- **`P¹` 的 Euler 乘积（对偶形式）**：`Σ_{d | j} d·I_q(d) = q^j`。 -/
theorem sum_divisors_irrMonic_card {j : ℕ} (hj : 1 ≤ j) :
    ∑ d ∈ j.divisors, d * (irrMonicFinsetQ (k := k) d).card = Fintype.card k ^ j := by
  classical
  have h := BQ_one_eq (k := k) hj
  have hB : BQ (fun _ : k[X] => (1 : ℂ)) j
      = ∑ d ∈ j.divisors, (d : ℂ) * ((irrMonicFinsetQ (k := k) d).card : ℂ) := by
    unfold BQ
    refine Finset.sum_congr rfl (fun d _ => ?_)
    congr 1
    rw [show (∑ P ∈ irrMonicFinsetQ (k := k) d,
          (fun _ : k[X] => (1 : ℂ)) P ^ (j / d))
        = ∑ P ∈ irrMonicFinsetQ (k := k) d, (1 : ℂ) from by
      refine Finset.sum_congr rfl (fun P _ => ?_)
      simp]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hB] at h
  have h' : ((∑ d ∈ j.divisors, d * (irrMonicFinsetQ (k := k) d).card : ℕ) : ℂ)
      = (Fintype.card k : ℂ) ^ j := by
    push_cast
    exact h
  exact_mod_cast h'

end FormalDerivativeRiemann
