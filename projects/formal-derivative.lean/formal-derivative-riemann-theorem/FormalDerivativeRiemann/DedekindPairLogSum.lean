import FormalDerivativeRiemann.DedekindPairLogWeight
import FormalDerivativeElementary.MangoldtCubic

/-! The positive part of the ideal-count discrepancy after subtracting
half the ordered pair count is a lower test. Its error relative to the
full logarithmic derivative begins beyond the square-root scale. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def pairLogSum (b X : ℝ) : ℝ :=
  ∑ n ∈ normInterval b X, pairLogWeight K n / n

theorem pairLogSum_sandwich (b X : ℝ) :
    degreeOneSum K b X ≤ pairLogSum K b X ∧ pairLogSum K b X ≤ mangoldtSum K b X := by
  unfold degreeOneSum pairLogSum mangoldtSum
  constructor
  · rw [← normInterval_primes]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (normInterval b X))
      (fun n hn _ => div_nonneg (pairLogWeight_nonneg K (mem_normInterval.mp hn).1)
        (Nat.cast_nonneg n)))
    apply le_of_eq
    refine sum_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    rw [pairLogWeight_prime K h,normMangoldt_at_prime K h]
  · exact sum_le_sum fun n hn => div_le_div_of_nonneg_right
      (pairLogWeight_bound K (mem_normInterval.mp hn).1) (Nat.cast_nonneg n)

theorem pairLogSum_cubic_error :
    ∃ C : ℝ, 0 < C ∧ ∀ b X : ℝ, 0 ≤ X →
      mangoldtSum K b X - pairLogSum K b X ≤ C * Real.exp (b-2*X/3) := by
  obtain ⟨c,hc,hψ⟩ := psi_after_squares
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let w := fun n => ‖normMangoldt K n‖ - pairLogWeight K n
  have hw (n : ℕ) (hn : 1 ≤ n) : 0 ≤ w n := sub_nonneg.mpr (pairLogWeight_bound K hn)
  have hle (n : ℕ) (hn : 1 ≤ n) : w n ≤ d * ArithmeticFunction.vonMangoldt n :=
    (sub_le_self _ (pairLogWeight_nonneg K hn)).trans (normMangoldt_le_vonMangoldt K n)
  have hp (p : ℕ) (h : p.Prime) : w p = 0 := sub_eq_zero.mpr (pairLogWeight_prime K h).symm
  have hs (p : ℕ) (h : p.Prime) : w (p^2) = 0 := sub_eq_zero.mpr (pairLogWeight_square K h).symm
  refine ⟨d*c+1,by positivity,fun b X hX => ?_⟩
  have hx := Real.one_le_exp_iff.mpr hX
  have hpart : (∑ n ∈ normInterval b X, w n) ≤ d*c * Real.exp (X/3) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n hn _ => hw n (mem_Icc.mp hn).1)).trans
      ((mangoldt_remainder_bound w hd hle hp hs hx).trans ?_)
    refine (mul_le_mul_of_nonneg_left (hψ _ hx) hd).trans_eq ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← mul_assoc,one_div,div_eq_mul_inv]
  rw [mangoldtSum,pairLogSum,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ normInterval b X, w n * Real.exp (b-X) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn',hl,_⟩ := mem_normInterval.mp hn
      rw [← sub_div,div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (hw n hn')
      have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
      rw [← Real.exp_log hpos,← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ d*c * Real.exp (X/3) * Real.exp (b-X) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hpart (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc (d*c),← Real.exp_add,show X/3+(b-X) = b-2*X/3 by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end FormalDerivativeRiemann.Dedekind
