import FormalDerivativeRiemann.KummerCubicBombieriCount

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 参数选取的算术（逻辑块 S8b-5a）

取 `q = p^{6k}`、`n = p^{3k}`、`m = p^{3k−1} + 1`、`E = 3k + 1`、`j = 3k − 1`
（`E + j = 6k`）。本文件给出全部数值条件：

* `prime_mod_three_eq_one_ge_seven`：`p % 3 = 1`、`p` 素数 ⇒ `7 ≤ p`；
* `three_dvd_pow_sub_one`：`3 ∣ p^e − 1`；
* `pow_three_k_ge_eight`、`pow_three_k_lt_succ`：`8 ≤ n`、`n < p^E`；
* **`collision_params`**：`p^{3k−1}·p^{3k} < (p^{3k−1}+1)(p^{3k}−3)`
  （即 `m(n−3) > p^j·n`，鸽巢碰撞条件）；
* **`poleOrder_bound_arith`**：`n + p^E(m+2) = q + (3p+1)·n`
  （极点阶上界与最终 `q + O(√q)` 的算术核心）。
-/

namespace FormalDerivativeRiemann

/-- `p % 3 = 1` 且 `p` 素数 ⇒ `7 ≤ p`。 -/
theorem prime_mod_three_eq_one_ge_seven {p : ℕ} (hp : p % 3 = 1) (hpp : p.Prime) :
    7 ≤ p := by
  have hdiv : p = 3 * (p / 3) + 1 := by
    have h := Nat.div_add_mod p 3
    rw [hp] at h
    simpa [Nat.mul_comm] using h.symm
  have hq2 : 2 ≤ p / 3 := by
    by_contra h
    push_neg at h
    have hcases : p / 3 = 0 ∨ p / 3 = 1 := by omega
    rcases hcases with h0 | h1
    · have hp1 : p = 1 := by omega
      rw [hp1] at hpp
      norm_num at hpp
    · have hp4 : p = 4 := by omega
      rw [hp4] at hpp
      norm_num at hpp
  have hsix : 6 ≤ 3 * (p / 3) := Nat.mul_le_mul_left 3 hq2
  omega

/-- `p % 3 = 1` ⇒ `3 ∣ p^e − 1`。 -/
theorem three_dvd_pow_sub_one {p : ℕ} (hp : p % 3 = 1) (e : ℕ) :
    3 ∣ p ^ e - 1 := by
  have hmod : p ^ e % 3 = 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
        rw [pow_succ, Nat.mul_mod, ih, hp]
  have hdiv : p ^ e = 3 * (p ^ e / 3) + 1 := by
    have h := Nat.div_add_mod (p ^ e) 3
    rw [hmod] at h
    simpa [Nat.mul_comm] using h.symm
  exact ⟨p ^ e / 3, by omega⟩

/-- `p^{3k} ≥ 8`（`p ≥ 7`）。 -/
theorem pow_three_k_ge_eight {p k : ℕ} (hp : p % 3 = 1) (hpp : p.Prime) (hk : 1 ≤ k) :
    8 ≤ p ^ (3 * k) := by
  have hp7 := prime_mod_three_eq_one_ge_seven hp hpp
  have hp3 : 8 ≤ p ^ 3 := by
    have h1 : p ^ 3 = p * p * p := by ring
    rw [h1]
    nlinarith [hp7]
  calc 8 ≤ p ^ 3 := hp3
    _ ≤ p ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)

/-- `p^{3k} < p^{3k+1}`（`p ≥ 2`）。 -/
theorem pow_three_k_lt_succ {p k : ℕ} (hpp : p.Prime) (hk : 1 ≤ k) :
    p ^ (3 * k) < p ^ (3 * k + 1) := by
  have hp2 : 2 ≤ p := hpp.two_le
  calc p ^ (3 * k) < p ^ (3 * k) * p := by
        have hpos : 0 < p ^ (3 * k) := pow_pos (by omega) _
        nlinarith
    _ = p ^ (3 * k + 1) := (pow_succ _ _).symm

/-- **碰撞条件**：`p^{3k−1}·p^{3k} < (p^{3k−1}+1)(p^{3k}−3)`。 -/
theorem collision_params {p k : ℕ} (hp : p % 3 = 1) (hpp : p.Prime) (hk : 1 ≤ k) :
    p ^ (3 * k - 1) * p ^ (3 * k) < (p ^ (3 * k - 1) + 1) * (p ^ (3 * k) - 3) := by
  have hp7 : 7 ≤ p := prime_mod_three_eq_one_ge_seven hp hpp
  have h3k : 3 * k - 1 + 1 = 3 * k := by omega
  set a := p ^ (3 * k - 1) with ha_def
  have hpow : p ^ (3 * k) = a * p := by
    rw [ha_def, ← pow_succ, h3k]
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
  have hsub : a * p - 3 + 3 = a * p := Nat.sub_add_cancel (by nlinarith)
  have ht : 3 * a < a * p - 3 := by nlinarith
  rw [hpow]
  have h1 : (a + 1) * (a * p - 3) = a * (a * p - 3) + (a * p - 3) := by
    rw [Nat.add_mul, one_mul]
  have h2 : a * (a * p) = a * (a * p - 3) + 3 * a := by
    calc a * (a * p) = a * ((a * p - 3) + 3) := by rw [hsub]
      _ = a * (a * p - 3) + a * 3 := by rw [mul_add]
      _ = a * (a * p - 3) + 3 * a := by rw [mul_comm a 3]
  rw [h1, h2]
  omega

/-- **极点阶算术**：`n + p^E(m+2) = q + (3p+1)·n`
（`n = p^{3k}`、`m = p^{3k−1}+1`、`E = 3k+1`、`q = p^{6k}`）。 -/
theorem poleOrder_bound_arith {p k : ℕ} (hpp : p.Prime) (hk : 1 ≤ k) :
    p ^ (3 * k) + p ^ (3 * k + 1) * (p ^ (3 * k - 1) + 1 + 2)
      = p ^ (6 * k) + (3 * p + 1) * p ^ (3 * k) := by
  have h6 : 3 * k + 1 + (3 * k - 1) = 6 * k := by omega
  have hsum : p ^ (3 * k + 1) * p ^ (3 * k - 1) = p ^ (6 * k) := by
    rw [← pow_add, h6]
  have hadd : p ^ (3 * k - 1) + 1 + 2 = p ^ (3 * k - 1) + 3 := by omega
  have heq : p ^ (3 * k + 1) * (p ^ (3 * k - 1) + 1 + 2)
      = p ^ (6 * k) + 3 * p ^ (3 * k + 1) := by
    rw [hadd, mul_add, hsum]
    ring
  have hps : p ^ (3 * k + 1) = p * p ^ (3 * k) := by
    rw [pow_succ']
  have hrhs : (3 * p + 1) * p ^ (3 * k) = 3 * p ^ (3 * k + 1) + p ^ (3 * k) := by
    rw [add_mul, one_mul, hps]
    ring
  rw [heq, hrhs]
  ring

end FormalDerivativeRiemann
