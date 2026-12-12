import FormalDerivativeRiemann.GridErrorBudget

/-!
# 乘法反演强制的前缀权重及末项平衡修正
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


def gridDivisor {N : ℕ} (i : Fin N) := i.val + 1

theorem gridDivisor_pos {N : ℕ} (i : Fin N) : 0 < gridDivisor i := Nat.succ_pos _

theorem grid_sum_shift (f : ℕ → ℂ) (N : ℕ) :
    (∑ i : Fin N, f (gridDivisor i)) = ∑ d ∈ Icc 1 N, f d := by
  have hi : Icc 1 N = Ico 1 (N+1) := by ext; simp
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [gridDivisor, Nat.add_comm 1] using
    Fin.sum_univ_eq_sum_range (fun i => f (i+1)) N

noncomputable def gridMu (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℂ)

theorem gridMu_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, gridMu d = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa [gridMu, apply_ite] using congrArg (Int.cast : ℤ → ℂ) h

theorem gridValue_succ (f : ℕ → ℂ) {n N : ℕ} (hn : n+1 ≤ N) :
    gridValue (fun i : Fin N => f (gridDivisor i)) gridDivisor (n+1) =
      gridValue (fun i : Fin N => f (gridDivisor i)) gridDivisor n +
        ∑ d ∈ (n+1).divisors, f d := by
  have hd : (Icc 1 N).filter (fun d => d ∣ n+1) = (n+1).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun h => h.2, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),
      (Nat.le_of_dvd (by omega) h).trans hn⟩, h⟩⟩
  have he (d : ℕ) : f d * (((n+1)/d : ℕ) : ℂ) =
      f d * ((n/d : ℕ) : ℂ) + if d ∣ n+1 then f d else 0 := by
    rw [Nat.succ_div, Nat.cast_add, mul_add]
    split <;> simp
  unfold gridValue
  simp_rw [he, sum_add_distrib]
  rw [grid_sum_shift (fun d => if d ∣ n+1 then f d else 0), ← sum_filter, hd]

theorem gridMu_exact {n N : ℕ} (hn : 1 ≤ n) (hl : n ≤ N) :
    gridValue (fun i : Fin N => gridMu (gridDivisor i)) gridDivisor n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gridValue_succ _ hl, gridMu_divisors]
    by_cases h : n = 0
    · subst n; simp [gridValue]
    rw [ih (by omega) (by omega), ite_eq_right (by omega), add_zero]

noncomputable def gridCorrection (N : ℕ) : ℂ :=
  (N+1 : ℂ) * ∑ i : Fin (N+1), gridMu (gridDivisor i) * (recipScale gridDivisor i : ℂ)

noncomputable def balancedMu (N : ℕ) (i : Fin (N+1)) : ℂ :=
  gridMu (gridDivisor i) - if i = Fin.last N then gridCorrection N else 0

theorem balancedMu_balanced (N : ℕ) :
    ∑ i, balancedMu N i * (recipScale gridDivisor i : ℂ) = 0 := by
  simp only [balancedMu, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
    ite_eq_left (mem_univ _), sub_eq_zero]
  have he : (recipScale gridDivisor (Fin.last N) : ℂ) = (N+1 : ℂ)⁻¹ := by
    simp [recipScale, gridDivisor]
  rw [he, gridCorrection, mul_comm (N+1 : ℂ), mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero N)), mul_one]

theorem balancedMu_value (N n : ℕ) :
    gridValue (balancedMu N) gridDivisor n =
      gridValue (fun i : Fin (N+1) => gridMu (gridDivisor i)) gridDivisor n -
        gridCorrection N * ((n/(N+1) : ℕ) : ℂ) := by
  simp [gridValue, balancedMu, sub_mul, ite_mul, sum_sub_distrib, gridDivisor]

theorem balancedMu_exact {n N : ℕ} (hn : 1 ≤ n) (hl : n ≤ N) :
    gridValue (balancedMu N) gridDivisor n = 1 := by
  rw [balancedMu_value, gridMu_exact hn (by omega), Nat.div_eq_of_lt (by omega : n < N+1)]
  simp

theorem balancedMu_first_miss (N : ℕ) :
    1 - gridValue (balancedMu N) gridDivisor (N+1) = gridCorrection N := by
  rw [balancedMu_value, gridMu_exact (by omega) le_rfl, Nat.div_self (by omega : 0 < N+1)]
  simp

end FormalDerivativeRiemann.ClassicalZeta
