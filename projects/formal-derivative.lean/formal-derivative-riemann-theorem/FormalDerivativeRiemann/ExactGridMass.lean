import FormalDerivativeRiemann.BalancedMoebiusGrid

/-!
# 精确匹配前缀强制的素数权重与绝对质量下界
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {d : ι → ℕ} {a : ℝ}

theorem gridValue_jump (w : ι → ℂ) (d : ι → ℕ) (n : ℕ) :
    gridValue w d (n+1) - gridValue w d n = ∑ i, if d i ∣ n+1 then w i else 0 := by
  rw [gridValue, gridValue, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.succ_div, Nat.cast_add, mul_add]
  split <;> simp

theorem exact_grid_prime_weight {N p : ℕ} (hp : p.Prime) (hle : p ≤ N)
    (h : ∀ n, 1 ≤ n → n ≤ N → gridValue w d n = 1) :
    (∑ i, if d i = p then w i else 0) = -1 := by
  have h2 := hp.two_le
  have h1 := gridValue_jump w d 0
  have h0 : gridValue w d 0 = 0 := by simp [gridValue]
  rw [h 1 le_rfl (by omega), h0, sub_zero] at h1
  simp only [zero_add, Nat.dvd_one] at h1
  have hh := gridValue_jump w d (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), h p (by omega) hle, h (p-1) (by omega)
    (by omega), sub_self] at hh
  have he (i : ι) : (if d i ∣ p then w i else 0) =
      (if d i = 1 then w i else 0) + (if d i = p then w i else 0) := by
    simp only [Nat.dvd_prime hp]
    by_cases hfirst : d i = 1
    · simp [hfirst, hp.ne_one.symm]
    · simp [hfirst]
  simp_rw [he] at hh
  rw [sum_add_distrib, ← h1] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

theorem exact_grid_weight_lower {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → gridValue w d n = 1) :
    (Nat.primeCounting N : ℝ) ≤ ∑ i, ‖w i‖ := by
  calc
    (Nat.primeCounting N : ℝ) = ∑ _p ∈ Nat.primesLE N, (1 : ℝ) := by
      simp [Nat.primesLE_card_eq_primeCounting]
    _ ≤ ∑ p ∈ Nat.primesLE N, ∑ i, ‖if d i = p then w i else 0‖ := by
      refine sum_le_sum fun p hp => ?_
      have hp' := Nat.mem_primesLE.mp hp
      have he := exact_grid_prime_weight hp'.2 hp'.1 h
      simpa only [he, norm_neg, norm_one] using
        norm_sum_le (univ : Finset ι) (fun i => if d i = p then w i else 0)
    _ ≤ ∑ i, ‖w i‖ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      simp only [apply_ite norm, norm_zero, sum_ite_eq]
      split <;> simp

theorem balancedMu_prefix (N : ℕ) (a : ℝ) :
    gridPrefix a (balancedMu N) gridDivisor N = 0 := by
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  rw [balancedMu_exact hl hu, sub_self, norm_zero, mul_zero]

end FormalDerivativeRiemann.ClassicalZeta
