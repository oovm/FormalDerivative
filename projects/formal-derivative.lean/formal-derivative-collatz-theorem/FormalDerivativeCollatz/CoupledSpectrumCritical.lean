import FormalDerivativeCollatz.CoupledSpectrumDerivative

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- Including every realization, normalized at its actual first entry.
At zero the term is set to zero. -/
noncomputable def rankDerivative (S : Set ℕ) (a z : ℕ → ℕ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else
    h ((earlierSources S i (a i) (z i)).card+1) * exp (gain i (a i) - log (z i))

theorem rank_derivative_iff {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i, 0 < i → FirstEntry S i (a i) (z i))
    {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) (hm : Antitone h) :
    Summable (rankDerivative S a z h) ↔ Summable (fun r : ℕ => h (2^r)) := by
  rw [← all_rank_iff hs he hn hm]
  constructor
  · intro ht
    refine Summable.of_nonneg_of_le (fun i => div_nonneg (hn _) (Nat.cast_nonneg i))
      ?_ (ht.mul_left (exp (joinError 0)))
    intro i
    by_cases hi : i = 0
    · simp [hi, rankTerm, rankDerivative]
    rw [rankTerm, rankDerivative, ite_eq_right hi, div_eq_mul_inv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((he i (Nat.pos_of_ne_zero hi)).derivative_bounds
      (Nat.pos_of_ne_zero hi)).2 (hn _)
  · intro ht
    refine Summable.of_nonneg_of_le ?_ ?_ ht
    · intro i
      unfold rankDerivative
      split
      · exact le_rfl
      exact mul_nonneg (hn _) (exp_pos _).le
    intro i
    by_cases hi : i = 0
    · simp [hi, rankTerm, rankDerivative]
    rw [rankTerm, rankDerivative, ite_eq_right hi, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((he i (Nat.pos_of_ne_zero hi)).derivative_bounds
      (Nat.pos_of_ne_zero hi)).1 (hn _)

noncomputable def logRankWeight (p : ℝ) (k : ℕ) : ℝ :=
  1 / ((↑(Nat.log 2 k + 1) : ℝ) ^ p)

/-- The exact logarithmic threshold for the full first-entry derivative
series, with every integer counted separately. -/
theorem log_rank_threshold {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i, 0 < i → FirstEntry S i (a i) (z i))
    {p : ℝ} (hp : 0 ≤ p) :
    Summable (rankDerivative S a z (logRankWeight p)) ↔ 1 < p := by
  have hn (k : ℕ) : 0 ≤ logRankWeight p k := by unfold logRankWeight; positivity
  have hm : Antitone (logRankWeight p) := by
    intro i j hij
    unfold logRankWeight
    have hl := Nat.log_mono_right (b := 2) hij
    gcongr
  rw [rank_derivative_iff hs he hn hm]
  simp only [logRankWeight, Nat.log_pow (by decide : 1 < 2)]
  exact (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ)^p)) 1).trans
    Real.summable_one_div_nat_rpow

end FormalDerivativeCollatz.Coupling
