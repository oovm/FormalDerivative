import FormalDerivativeRiemann.MoebiusQuotientLayers

/-!
# 先对每个分母取绝对值时的不可消去项
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def unsignedMuRow (N n : ℕ) : ℝ :=
  ‖gridCorrection N * ((n/(N+1) : ℕ) : ℂ)‖ +
    ∑ d ∈ Ioc (N+1) n, ‖gridMu d * ((n/d : ℕ) : ℂ)‖

theorem muResidual_le_unsigned {N n : ℕ} (hn : N+1 ≤ n) :
    ‖muResidual N n‖ ≤ unsignedMuRow N n := by
  rw [muResidual_signed hn, unsignedMuRow]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

theorem unsignedMuRow_prime_lower (N n : ℕ) :
    (Nat.primeCounting n : ℝ) ≤ (N+1 : ℝ) + unsignedMuRow N n := by
  let P := (Nat.primesLE n).filter (fun p => N+1 < p)
  have hp : Nat.primesLE n ⊆ Icc 1 (N+1) ∪ P := by
    intro p h
    by_cases hl : N+1 < p
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hl⟩)
    exact mem_union_left _ (mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos, le_of_not_gt hl⟩)
  have hc := (card_le_card hp).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hs : P ⊆ Ioc (N+1) n := by
    intro p h
    exact mem_Ioc.mpr ⟨(mem_filter.mp h).2, (Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩
  have ht : (P.card : ℝ) ≤ ∑ d ∈ Ioc (N+1) n, ‖gridMu d * ((n/d : ℕ) : ℂ)‖ := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _))
    have he : (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by simp
    rw [he]
    apply sum_le_sum
    intro p h
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp h).1
    have hh : 1 ≤ n/p := (Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa using hl)
    rw [norm_mul, gridMu, ArithmeticFunction.moebius_apply_prime hp']
    simp only [Int.cast_neg, Int.cast_one, norm_neg, norm_one, one_mul, Complex.norm_natCast]
    exact_mod_cast hh
  have hc' : (Nat.primeCounting n : ℝ) ≤ (N+1 : ℝ) + P.card := by exact_mod_cast hc
  exact hc'.trans (add_le_add_right (ht.trans (le_add_of_nonneg_left (norm_nonneg _))) _)

theorem primeCounting_dominates_power {a : ℝ} (ha : a < 1) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^a ≤ (Nat.primeCounting n : ℝ) := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (by linarith : 0 < 1-a)).bound
    (div_pos h2 (by linarith : 0 < C+1))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop 4] with n hl hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := Real.log_pos hn'
  have h0 : 0 < (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity)] at hl
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hn)
  rw [le_div_iff₀ hp]
  calc
    _ ≤ (C+1) * (n : ℝ)^a * (Real.log 2 / (C+1) * (n : ℝ)^(1-a)) := by gcongr; linarith
    _ = (n : ℝ)^a * (n : ℝ)^(1-a) * Real.log 2 := by field_simp
    _ = _ := by rw [← Real.rpow_add h0, show a+(1-a) = 1 by ring, Real.rpow_one]

theorem unsignedMuRow_large {a : ℝ} (ha : 1/2 ≤ a) (hu : a < 1) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (N+1)^2 ≤ 4*n → C * (n : ℝ)^a ≤ unsignedMuRow N n := by
  filter_upwards [primeCounting_dominates_power hu (C+2) (by positivity),
    eventually_ge_atTop 1] with n hn hn1
  intro N hN
  have hs : (N+1 : ℝ)^2 ≤ 4 * (n : ℝ) := by exact_mod_cast hN
  have ht : (N+1 : ℝ) ≤ 2 * (n : ℝ)^a := by
    apply le_trans (b := 2 * Real.sqrt n)
    · nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ha)
      (by norm_num)
  linarith [unsignedMuRow_prime_lower N n]

end FormalDerivativeRiemann.ClassicalZeta
