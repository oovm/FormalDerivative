import FormalDerivativeRiemann.DiagonalRH
import FormalDerivativeRiemann.DiagonalQuadBound
import FormalDerivativeRiemann.DiagonalThreeNotDvd

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `−1` 平方性与 `4 ∣ q − 1`，奇特征下的统一 Weil 界（逻辑块 F2-g）

两个桥接引理（均设 `(2 : F) ≠ 0`）：

* `four_dvd_of_isSquare_neg_one`：`∃ r, r² = −1` 时 `r` 的阶为 `4`
  （`r⁴ = 1`、`r² ≠ 1`、`r ≠ 1`），故 `4 ∣ #Fˣ = q − 1`；
* `isSquare_neg_one_of_four_dvd`：`4 ∣ q − 1` 时取生成元 `g` 与 `m = (q−1)/4`，
  `(g^m)²` 是阶 `2` 的元素，故 `= −1`。

于是 F2-c4/F2-e2b/F2-f 三块覆盖全部情形，得到奇特征下的统一界

`‖N_proj − (q + 1)‖ ≤ 6√q`。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `−1` 是平方 ⟹ `4 ∣ q − 1`（`(2 : F) ≠ 0`）。 -/
theorem four_dvd_of_isSquare_neg_one (h2 : (2 : F) ≠ 0) (h : IsSquare (-1 : F)) :
    (4 : ℕ) ∣ Fintype.card F - 1 := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact absurd hr (by norm_num)
  have hr2 : r ^ 2 = -1 := by rw [pow_two]; exact hr.symm
  have hr4 : r ^ 4 = 1 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    norm_num
  have hne : r ^ 2 ≠ 1 := by
    intro h1
    rw [hr2] at h1
    exact Ring.neg_one_ne_one_of_char_ne_two (ringChar_ne_two_of_two_ne_zero h2) h1
  have hd : orderOf r ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hr4
  have hord : orderOf r = 4 := by
    obtain ⟨k, hk, hk4⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf r ∣ 2 ^ 2 from by simpa using hd)
    interval_cases k
    · rw [pow_zero] at hk4
      have h1 : r = 1 := orderOf_eq_one_iff.mp hk4
      rw [h1] at hne
      norm_num at hne
    · rw [pow_one] at hk4
      have h1 : r ^ 2 = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hk4]
      exact absurd h1 hne
    · rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hk4
      exact hk4
  have hw : r ^ (Fintype.card F - 1) = 1 := by
    have hu : (Units.mk0 r hr0) ^ (Fintype.card F - 1) = 1 := by
      rw [← Fintype.card_units]
      exact pow_card_eq_one
    have h1 := congrArg (fun u : Fˣ => (u : F)) hu
    simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using h1
  have hdvd : orderOf r ∣ Fintype.card F - 1 := orderOf_dvd_iff_pow_eq_one.mpr hw
  rwa [hord] at hdvd

/-- `4 ∣ q − 1` ⟹ `−1` 是平方（`(2 : F) ≠ 0`）。 -/
theorem isSquare_neg_one_of_four_dvd (h2 : (2 : F) ≠ 0)
    (h4 : (4 : ℕ) ∣ Fintype.card F - 1) : IsSquare (-1 : F) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨m, hm⟩ := h4
  have hz4 : (g ^ m : Fˣ) ^ 4 = 1 := by
    rw [← pow_mul, show m * 4 = 4 * m by omega, ← hm, ← hord, pow_orderOf_eq_one]
  have hz2ne : (g ^ m : Fˣ) ^ 2 ≠ 1 := by
    intro h
    have hpow : g ^ (m * 2) = 1 := by
      rw [pow_mul]
      exact h
    have hd : orderOf g ∣ m * 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hord, hm] at hd
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exfalso
        rw [h0, mul_zero] at hm
        have hlt := Fintype.one_lt_card (α := F)
        omega
      · exact h0
    have hd' : 4 * m ∣ 2 * m := by rwa [Nat.mul_comm m 2] at hd
    have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by positivity) hd'
    have h42 : 4 ≤ 2 := Nat.le_of_mul_le_mul_right hle hmpos
    omega
  have hw4 : ((g ^ m : Fˣ) : F) ^ 4 = 1 := by
    have h1 := congrArg (fun u : Fˣ => (u : F)) hz4
    simpa [Units.val_pow_eq_pow_val] using h1
  have hw2ne : ((g ^ m : Fˣ) : F) ^ 2 ≠ 1 := by
    intro h
    apply hz2ne
    exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using h)
  have hw2sq : (((g ^ m : Fˣ) : F) ^ 2) ^ 2 = 1 := by
    rw [show (((g ^ m : Fˣ) : F) ^ 2) ^ 2 = ((g ^ m : Fˣ) : F) ^ 4 by ring]
    exact hw4
  rcases sq_eq_one_iff.mp hw2sq with h | h
  · exact absurd h hw2ne
  · exact ⟨((g ^ m : Fˣ) : F), by rw [← h]; ring⟩

/-- `(2 : F) ≠ 0` 时 `−1` 平方 ⟺ `4 ∣ q − 1`。 -/
theorem isSquare_neg_one_iff_four_dvd (h2 : (2 : F) ≠ 0) :
    IsSquare (-1 : F) ↔ (4 : ℕ) ∣ Fintype.card F - 1 :=
  ⟨four_dvd_of_isSquare_neg_one h2, isSquare_neg_one_of_four_dvd h2⟩

/-- **奇特征下的统一 Weil 界**：`‖N_proj − (q + 1)‖ ≤ 6√q`。 -/
theorem diagonal_projective_bound_odd_char (h2 : (2 : F) ≠ 0) :
    ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
        - ((Fintype.card F : ℂ) + 1)‖ ≤ 6 * Real.sqrt (Fintype.card F) := by
  by_cases h3 : (3 : ℕ) ∣ Fintype.card F - 1
  · by_cases h4 : (4 : ℕ) ∣ Fintype.card F - 1
    · have h12 : (12 : ℕ) ∣ Fintype.card F - 1 := by
        have hlcm : Nat.lcm 3 4 ∣ Fintype.card F - 1 := Nat.lcm_dvd h3 h4
        have hc : Nat.lcm 3 4 = 12 := by decide
        rwa [hc] at hlcm
      obtain ⟨χ, ψ, hχ, hψ, hb⟩ := exists_diagonal_bound h12
      exact hb
    · have hnsq : ¬ IsSquare (-1 : F) := fun h => h4 (four_dvd_of_isSquare_neg_one h2 h)
      obtain ⟨χ, hχ⟩ := exists_cubic_char h3
      have hquad := diagonal_affine_bound_quad hχ h2 hnsq
      have hsq : (0 : ℝ) ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
      calc ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
            - ((Fintype.card F : ℂ) + 1)‖
          = ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ))
              - (Fintype.card F : ℂ)‖ := by
            rw [show (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
                - ((Fintype.card F : ℂ) + 1)
                = (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ))
                  - (Fintype.card F : ℂ) by ring]
        _ ≤ 2 * Real.sqrt (Fintype.card F) := hquad
        _ ≤ 6 * Real.sqrt (Fintype.card F) := by linarith
  · exact diagonal_projective_bound_of_three_not_dvd h3

end Diagonal
end FormalDerivativeRiemann
