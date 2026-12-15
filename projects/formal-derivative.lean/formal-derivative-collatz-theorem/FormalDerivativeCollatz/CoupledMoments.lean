import FormalDerivativeCollatz.CoupledShift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def separation (k x y : ℕ) : ℝ := |(oddSteps k x:ℝ) - oddSteps k y|

def distanceMass (k h : ℕ) := ∑ n ∈ range (2^k), separation k n (n+h)

def squareMass (k h : ℕ) := ∑ n ∈ range (2^k), (separation k n (n+h))^2

def defect (k : ℕ) (x : ℝ) := x^3 - 3*k*x

theorem complementary_lifts (k n : ℕ) :
    (oddSteps (k+1) n = oddSteps k n ∧
      oddSteps (k+1) (2^k+n) = oddSteps k n + 1) ∨
    (oddSteps (k+1) n = oddSteps k n + 1 ∧
      oddSteps (k+1) (2^k+n) = oddSteps k n) := by
  have hh := shortcut_lift k n 1
  rw [mul_one,mul_one,add_comm n] at hh
  have ho : (3 ^ oddSteps k n)%2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  rw [oddSteps_succ,oddSteps_succ,hh.1,hh.2]
  omega

private theorem absolute_step (k : ℕ) (a b : ℕ) :
    2*|(a:ℝ)-b| ≤ |(a:ℝ)+1-b| + |(a:ℝ)-(b+1)| ∧
    defect (k+1) (|(a:ℝ)+1-b|) + defect (k+1) (|(a:ℝ)-(b+1)|) ≤
      2*defect k (|(a:ℝ)-b|) := by
  unfold defect
  rw [Nat.cast_succ]
  rcases lt_trichotomy a b with h|h|h
  · have hb : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (a:ℝ)-b ≤ 0),
      abs_of_nonpos (by linarith : (a:ℝ)+1-b ≤ 0),
      abs_of_nonpos (by linarith : (a:ℝ)-(b+1) ≤ 0)]
    constructor <;> linarith
  · subst b
    simp only [sub_self,abs_zero,add_sub_cancel_left,abs_one,
      show (a:ℝ)-(a+1) = -1 by ring,abs_neg]
    constructor <;> linarith [Nat.cast_nonneg k (α := ℝ)]
  · have ha : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ (a:ℝ)-b),
      abs_of_nonneg (by linarith : 0 ≤ (a:ℝ)+1-b),
      abs_of_nonneg (by linarith : 0 ≤ (a:ℝ)-(b+1))]
    constructor <;> linarith

theorem separation_step (k x y : ℕ) :
    2*separation k x y ≤ separation (k+1) x y + separation (k+1) (2^k+x) (2^k+y) ∧
    defect (k+1) (separation (k+1) x y) +
      defect (k+1) (separation (k+1) (2^k+x) (2^k+y)) ≤ 2*defect k (separation k x y) := by
  have he := absolute_step k (oddSteps k x) (oddSteps k y)
  have hn : 0 ≤ |(oddSteps k x:ℝ)-oddSteps k y| := abs_nonneg _
  unfold separation
  rcases complementary_lifts k x with ⟨hx,hx'⟩|⟨hx,hx'⟩ <;>
    rcases complementary_lifts k y with ⟨hy,hy'⟩|⟨hy,hy'⟩ <;>
    rw [hx,hx',hy,hy'] <;>
    simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub] <;>
    first | exact he | exact ⟨by linarith only [he.1],by linarith only [he.2]⟩ |
      (unfold defect; rw [Nat.cast_succ]; constructor <;> linarith only [hn])

theorem mass_grows (k h : ℕ) : 2 * distanceMass k h ≤ distanceMass (k+1) h := by
  unfold distanceMass
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun n _ => by rw [add_assoc (2^k) n h]; exact (separation_step k n (n+h)).1

theorem cubic_mass (k h : ℕ) :
    ∑ n ∈ range (2^k), defect k (separation k n (n+h)) ≤ 0 := by
  induction k with
  | zero => simp [defect,separation,oddSteps]
  | succ k ih =>
    rw [pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib]
    refine le_trans ?_ (show 2 * (∑ n ∈ range (2^k), defect k (separation k n (n+h))) ≤ 0
      by linarith)
    rw [mul_sum]
    exact sum_le_sum fun n _ => by rw [add_assoc (2^k) n h]; exact (separation_step k n (n+h)).2

end

end FormalDerivativeCollatz.Coupling
