import FormalDerivativeCollatz.CoupledMoments

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem centered_count (k b : ℕ) (z : ℝ) :
    (∑ n ∈ range (2^k), (z - oddSteps k (b+n))^2) =
      (2:ℝ)^k * ((z-k/2)^2+k/4) := by
  induction k generalizing z with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib]
    have h (n : ℕ) :
        (z - oddSteps (k+1) (b+n))^2 + (z - oddSteps (k+1) (b+(2^k+n)))^2 =
        (z - oddSteps k (b+n))^2 + ((z-1) - oddSteps k (b+n))^2 := by
      rw [show b+(2^k+n) = 2^k+(b+n) by omega]
      rcases complementary_lifts k (b+n) with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
        rw [hx,hy] <;> push_cast <;> ring
    simp_rw [h]
    rw [sum_add_distrib,ih,ih,pow_succ,Nat.cast_succ]
    ring

/-- Averaging over any consecutive 2^r offsets makes the two low words
independent exactly at depth r. Higher bits are still shared. -/
theorem square_total (r b : ℕ) :
    (∑ i ∈ range (2^r), squareMass r (b+i)) = (2:ℝ)^r * 2^r * (r/2) := by
  unfold squareMass separation
  simp only [sq_abs]
  rw [sum_comm]
  have aux (n : ℕ) :
      (∑ i ∈ range (2^r), ((oddSteps r n:ℝ) - oddSteps r (n+(b+i)))^2) =
        (2:ℝ)^r * (((r:ℝ)/2 - oddSteps r n)^2+r/4) := by
    simp only [← add_assoc]
    rw [centered_count,sub_sq_comm]
  simp_rw [aux]
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hh := centered_count r 0 ((r:ℝ)/2)
  simp only [zero_add] at hh
  rw [hh]
  push_cast
  ring

theorem square_le_mass (k h : ℕ) :
    squareMass k h ≤ Real.sqrt (3*k) * distanceMass k h := by
  by_cases hk : k = 0
  · subst k; simp [squareMass,separation,oddSteps]
  let R := Real.sqrt (3*k)
  have hp : 0 < R := by unfold R; positivity
  have he : R^2 = 3*k := Real.sq_sqrt (by positivity)
  have ha (n : ℕ) :
      2*R*(separation k n (n+h))^2 ≤ 2*(3*k)*separation k n (n+h) +
        defect k (separation k n (n+h)) := by
    have hn : 0 ≤ separation k n (n+h) := abs_nonneg _
    unfold defect
    linarith only [mul_nonneg hn (sq_nonneg (R-separation k n (n+h))),
      congrArg (· * separation k n (n+h)) he]
  have hh := sum_le_sum (s := range (2^k)) (fun n _ => ha n)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hh
  change 2*R*squareMass k h ≤ 2*(3*k)*distanceMass k h + _ at hh
  apply le_of_mul_le_mul_left _ hp
  change R * _ ≤ R * (R * _)
  rw [← mul_assoc,← sq,he]
  linarith only [hh,cubic_mass k h]

theorem mass_le_survival (k h : ℕ) :
    distanceMass k h ≤ Real.sqrt (3*k) * ((2:ℝ)^k * survival k (0,h)) := by
  by_cases hk : k = 0
  · subst k; simp [distanceMass,separation,oddSteps]
  let R := Real.sqrt (3*k)
  have hp : 0 < R := by unfold R; positivity
  have he : R^2 = 3*k := Real.sq_sqrt (by positivity)
  have ha (n : ℕ) :
      2*(3*k)*separation k n (n+h) ≤ 2*R^3 * failure k (0+n) (0+n+h) 0 0 +
        defect k (separation k n (n+h)) := by
    rw [zero_add,failure]
    split
    · next hy =>
        have hx := Nat.add_left_cancel hy.2
        simp [separation,hx,defect]
    · have hn : 0 ≤ separation k n (n+h) := abs_nonneg _
      unfold defect
      linarith only [mul_nonneg (sq_nonneg (R-separation k n (n+h)))
        (show 0 ≤ 2*R+separation k n (n+h) by linarith),
        congrArg (· * separation k n (n+h)) he]
  have hh := sum_le_sum (s := range (2^k)) (fun n _ => ha n)
  rw [← mul_sum,sum_add_distrib,← mul_sum,pair_exact] at hh
  change 2*(3*k)*distanceMass k h ≤ _ at hh
  rw [← he] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  change R^2 * _ ≤ R^2 * (R * _)
  linarith only [hh,cubic_mass k h]

end

end FormalDerivativeCollatz.Coupling
