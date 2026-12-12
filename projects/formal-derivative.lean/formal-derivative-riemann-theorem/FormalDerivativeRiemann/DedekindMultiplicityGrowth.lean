import FormalDerivativeRiemann.DedekindDivisorWeight

/-!
# 由形式对数导数递推得到任意数域理想重数的次幂界
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset ArithmeticFunction NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normCount_log_le (n : ℕ) (hn : 1 < n) :
    Real.log n * ‖normCount K n‖ ≤
      ∑ d ∈ n.divisors, ‖normMangoldt K d‖ * ‖normCount K (n / d)‖ := by
  have he : ‖Complex.log n‖ = Real.log n := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn.le))]
  rw [← he, ← norm_mul, ← normMangoldt_divisor_sum,
    Nat.sum_divisorsAntidiagonal (fun i j => normMangoldt K i * normCount K j)]
  simpa only [norm_mul] using norm_sum_le n.divisors
    (fun d => normMangoldt K d * normCount K (n / d))

theorem normCount_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖normCount K n‖ ≤ C * (n : ℝ)^ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((mangoldt_divisor_eventual K hε).and
    (eventually_gt_atTop 1))
  let C := ∑ n ∈ range N, ‖normCount K n‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · by_cases hn0 : n = 0
      · simp [hn0, Real.zero_rpow hε.ne']
      have he : ‖normCount K n‖ ≤ C := single_le_sum (f := fun j => ‖normCount K j‖)
        (fun _ _ => norm_nonneg _) (mem_range.mpr hn)
      exact he.trans (le_mul_of_one_le_right hC
        (Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) hε.le))
    obtain ⟨hw,h1⟩ := hN n (le_of_not_gt hn)
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h1)
    apply le_of_mul_le_mul_left _ hl
    refine (normCount_log_le K n h1).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw
      (show 0 ≤ C * (n : ℝ)^ε by positivity))
    rw [Finset.sum_mul]
    refine sum_le_sum fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    by_cases hd1 : d = 1
    · have hz : ‖normMangoldt K 1‖ = 0 :=
        le_antisymm (by simpa using normMangoldt_le_vonMangoldt K 1) (norm_nonneg _)
      simp [hd1,hz]
    have hi := ih (n/d) (Nat.div_lt_self (by omega) (by omega))
    have hdε : (d : ℝ)^ε ≠ 0 := by positivity
    have hprod : (n : ℝ)^ε = (d : ℝ)^ε * ((n / d : ℕ) : ℝ)^ε := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    refine (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hprod]
    field_simp

end FormalDerivativeRiemann.Dedekind
