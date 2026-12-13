import FormalDerivativeRiemann.DedekindEarlierFactors
import FormalDerivativeElementary.NonunitPairCount

/-! A prime-free lower estimate for the logarithmic derivative. Count
ordered pairs of nonunits, divide by two even on the diagonal, and keep
the positive part. At prime and prime-square norms there is no loss. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def pairLogWeight (n : ℕ) : ℝ :=
  Real.log n * max (‖normCount K n‖ -
    nonunitPairCount (fun j => ‖normCount K j‖) n / 2) 0

theorem pairLogWeight_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ pairLogWeight K n :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (le_max_right _ _)

theorem pairLogWeight_bound {n : ℕ} (hn : 1 ≤ n) :
    pairLogWeight K n ≤ ‖normMangoldt K n‖ := by
  have hcost : earlierMass K n ≤
      Real.log n * nonunitPairCount (fun j => ‖normCount K j‖) n / 2 := by
    rw [← nonunitPairCount_log,earlierMass]
    refine sum_le_sum fun d hd => ?_
    have hpos := (earlierFactors_delay hd).1
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [normCount_log_split K hpos.le]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [pairLogWeight,mul_max_of_nonneg _ _ hlog,mul_zero,mul_sub,← mul_div_assoc]
  exact max_le (by linarith only [hcost,normCount_log_split K hn]) (norm_nonneg _)

theorem pairLogWeight_exact {n : ℕ} (hn : 1 ≤ n)
    (hp : ∀ d ∈ earlierFactors n, d.Prime) :
    pairLogWeight K n = ‖normMangoldt K n‖ := by
  have hcost : earlierMass K n =
      Real.log n * nonunitPairCount (fun j => ‖normCount K j‖) n / 2 := by
    rw [← nonunitPairCount_log,earlierMass]
    refine sum_congr rfl fun d hd => ?_
    have hprime := hp d hd
    have hempty : earlierFactors d = ∅ := by
      rw [earlierFactors,Nat.properDivisors_eq_singleton_one_iff_prime.mpr hprime]
      simp
    rw [normCount_log_split K hprime.one_le,earlierMass,hempty,sum_empty,add_zero]
  refine le_antisymm (pairLogWeight_bound K hn) ?_
  unfold pairLogWeight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))))
  linarith only [hcost,normCount_log_split K hn]

theorem pairLogWeight_prime {p : ℕ} (hp : p.Prime) :
    pairLogWeight K p = ‖normMangoldt K p‖ := by
  apply pairLogWeight_exact K hp.one_le
  simp [earlierFactors,Nat.properDivisors_eq_singleton_one_iff_prime.mpr hp]

theorem pairLogWeight_square {p : ℕ} (hp : p.Prime) :
    pairLogWeight K (p^2) = ‖normMangoldt K (p^2)‖ := by
  refine pairLogWeight_exact K (Nat.one_le_pow _ _ hp.pos) ?_
  intro d hd
  obtain ⟨h,h1⟩ := mem_filter.mp hd
  obtain ⟨i,hi,rfl⟩ := (Nat.mem_properDivisors_prime_pow hp 2).mp h
  interval_cases i
  · simp at h1
  · simpa using hp

end FormalDerivativeRiemann.Dedekind
