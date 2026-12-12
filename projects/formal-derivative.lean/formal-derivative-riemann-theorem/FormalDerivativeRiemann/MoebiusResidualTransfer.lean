import FormalDerivativeRiemann.MoebiusSquareWindow

/-!
# 相邻截断的精确传递与有符号残差
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def muResidual (N n : ℕ) : ℂ :=
  1 - gridValue (balancedMu N) gridDivisor n

theorem muResidual_formula (N n : ℕ) :
    muResidual N n = 1 - (∑ d ∈ Icc 1 (N+1), gridMu d * ((n/d : ℕ) : ℂ)) +
      gridCorrection N * ((n/(N+1) : ℕ) : ℂ) := by
  rw [muResidual, balancedMu_value, ← grid_sum_shift, gridValue]
  ring

theorem muResidual_signed {N n : ℕ} (hn : N+1 ≤ n) :
    muResidual N n = gridCorrection N * ((n/(N+1) : ℕ) : ℂ) +
      ∑ d ∈ Ioc (N+1) n, gridMu d * ((n/d : ℕ) : ℂ) := by
  have he : Icc 1 (N+1) ∪ Ioc (N+1) n = Icc 1 n := by
    ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 (N+1)) (Ioc (N+1) n) := by
    exact disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Icc.mp h1).2 (mem_Ioc.mp h2).1
  have h := gridMu_floor_sum (n := n) (by omega)
  rw [← he, sum_union hd] at h
  rw [muResidual_formula, ← h]
  ring

theorem gridCorrection_step (N : ℕ) :
    gridCorrection (N+1) = gridCorrection N + muHarmonic (N+1) + gridMu (N+2) := by
  rw [gridCorrection_harmonic, gridCorrection_harmonic, muHarmonic,
    sum_Icc_succ_top (by omega : 1 ≤ N+1+1), muHarmonic]
  have ht : ((N+1+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, mul_add, mul_div_cancel₀ _ ht]
  push_cast
  ring

/-- 新的 μ 值在差中精确消失。只剩旧的有符号调和和，乘以两个余数之差。 -/
theorem muResidual_step (N n : ℕ) :
    muResidual (N+1) n - muResidual N n =
      muHarmonic (N+1) * (((n%(N+1) : ℕ) : ℂ) - ((n%(N+2) : ℕ) : ℂ)) := by
  rw [muResidual_formula, muResidual_formula, gridCorrection_step, gridCorrection_harmonic,
    sum_Icc_succ_top (by omega : 1 ≤ N+1+1)]
  have h (d : ℕ) : ((n%d : ℕ) : ℂ) = (n : ℂ) - d * ((n/d : ℕ) : ℂ) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast Nat.div_add_mod n d
  rw [h, h]
  push_cast
  ring

theorem muResidual_telescope {N n : ℕ} (hn : N ≤ n) (hp : 1 ≤ n) :
    muResidual N n = ∑ j ∈ Ico N n,
      muHarmonic (j+1) * (((n%(j+2) : ℕ) : ℂ) - ((n%(j+1) : ℕ) : ℂ)) := by
  have h (j : ℕ) : muHarmonic (j+1) * (((n%(j+2) : ℕ) : ℂ) - ((n%(j+1) : ℕ) : ℂ)) =
      muResidual j n - muResidual (j+1) n := by
    rw [← neg_sub (muResidual (j+1) n), muResidual_step]
    ring
  simp_rw [h]
  have ht (m : ℕ) (hm : N ≤ m) : ∑ j ∈ Ico N m, (muResidual j n - muResidual (j+1) n) =
      muResidual N n - muResidual m n := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm, ih]
      ring
  rw [ht n hn, show muResidual n n = 0 by rw [muResidual, balancedMu_exact hp le_rfl, sub_self],
    sub_zero]

end FormalDerivativeRiemann.ClassicalZeta
