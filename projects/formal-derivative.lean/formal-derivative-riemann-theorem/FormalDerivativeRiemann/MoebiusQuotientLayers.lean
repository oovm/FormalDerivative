import FormalDerivativeRiemann.MoebiusResidualTransfer

/-!
# 按整除商分组并保留 Möbius 符号
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def muPartial (n : ℕ) : ℂ := ∑ d ∈ Icc 1 n, gridMu d

/-- 每个分母 d 在恰好 ⌊n/d⌋ 个商层中出现。 -/
theorem muResidual_quotients {N n : ℕ} (hn : N+1 ≤ n) :
    muResidual N n = ∑ k ∈ Icc 1 (n/(N+1)),
      (gridCorrection N + (muPartial (n/k) - muPartial (N+1))) := by
  let L := N+1
  have hl : 0 < L := Nat.succ_pos _
  have hrow (d) (hd : d ∈ Ioc L n) :
      gridMu d * ((n/d : ℕ) : ℂ) = ∑ k ∈ Icc 1 (n/L), if d ≤ n/k then gridMu d else 0 := by
    have hdl := (mem_Ioc.mp hd).1
    have hd0 := hl.trans hdl
    have he : (Icc 1 (n/L)).filter (fun k => d ≤ n/k) = Icc 1 (n/d) := by
      ext k
      simp only [mem_filter, mem_Icc]
      by_cases hk : 1 ≤ k
      · have hkd : d ≤ n/k ↔ k ≤ n/d := by
          rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hd0, Nat.mul_comm]
        have hm : n/d ≤ n/L := Nat.div_le_div_left hdl.le hl
        omega
      · simp [hk]
    rw [← sum_filter, he, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp [mul_comm]
  have hcol (k) (hk : k ∈ Icc 1 (n/L)) :
      (∑ d ∈ Ioc L n, if d ≤ n/k then gridMu d else 0) =
        muPartial (n/k) - muPartial L := by
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have hkl : L ≤ n/k := by
      rw [Nat.le_div_iff_mul_le hk1, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hl).mp hk2
    have hb : (Ioc L n).filter (fun d => d ≤ n/k) = Ioc L (n/k) := by
      have := Nat.div_le_self n k
      ext d; simp only [mem_filter, mem_Ioc]; omega
    have hu : Icc 1 L ∪ Ioc L (n/k) = Icc 1 (n/k) := by
      ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    have hd : Disjoint (Icc 1 L) (Ioc L (n/k)) :=
      disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Icc.mp h1).2 (mem_Ioc.mp h2).1
    rw [← sum_filter, hb, muPartial, muPartial, ← hu, sum_union hd, add_sub_cancel_left]
  rw [muResidual_signed hn, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, mul_comm (gridCorrection N)]
  congr 1
  rw [sum_congr rfl hrow, sum_comm]
  exact sum_congr rfl hcol

theorem muResidual_first_band {N n : ℕ} (hn : N+1 ≤ n) (hu : n < 2*(N+1)) :
    muResidual N n = gridCorrection N + (muPartial n - muPartial (N+1)) := by
  have hh : n/(N+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [muResidual_quotients hn, hh]
  simp

end FormalDerivativeRiemann.ClassicalZeta
