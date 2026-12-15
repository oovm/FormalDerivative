import FormalDerivativeCollatz.CoupledSurvival
import FormalDerivativeCollatz.OrdinaryResidue

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- A failed comparison records either a different endpoint or a different
number of odd inputs. The two counts already accumulated may differ. -/
def failure (k x y p q : ℕ) : ℝ :=
  if shortcut^[k] x = shortcut^[k] y ∧ p + oddSteps k x = q + oddSteps k y then 0 else 1

def rows (k x y p q : ℕ) : ℝ :=
  ∑ t ∈ range (2^k), failure k (x+3^p*t) (y+3^q*t) p q

theorem rows_symm (k x y p q : ℕ) : rows k x y p q = rows k y x q p := by
  unfold rows
  refine sum_congr rfl fun t _ => ?_
  unfold failure
  split <;> split <;> first | rfl | grind

private theorem odd_first (k x : ℕ) :
    oddSteps (k+1) x = x%2 + oddSteps k (shortcut x) := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih => rw [oddSteps_succ,ih,iterate_succ_apply,oddSteps_succ,add_assoc]

private theorem row_next (x p t : ℕ) :
    shortcut (x + 3^p*(2*t)) = shortcut x + 3^(p+x%2)*t ∧
    (x + 3^p*(2*t))%2 = x%2 := by
  rw [show 3^p*(2*t) = 2*(3^p*t) by ring,shortcut_add_pair,Nat.add_mul_mod_self_left,pow_add]
  exact ⟨by ring,rfl⟩

private theorem failure_next (k x y p q t : ℕ) :
    failure (k+1) (x+3^p*(2*t)) (y+3^q*(2*t)) p q =
    failure k (shortcut x + 3^(p+x%2)*t) (shortcut y + 3^(q+y%2)*t) (p+x%2) (q+y%2) := by
  unfold failure
  rw [odd_first,odd_first,iterate_succ_apply,iterate_succ_apply,
    (row_next x p t).1,(row_next y q t).1,(row_next x p t).2,(row_next y q t).2,
    ← add_assoc p,← add_assoc q]

private theorem split_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range (2*n), f t =
      (∑ t ∈ range n, f (2*t)) + ∑ t ∈ range n, f (2*t+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

def advance (k x y p q : ℕ) :=
  rows k (shortcut x) (shortcut y) (p+x%2) (q+y%2)

theorem rows_split (k x y p q : ℕ) :
    rows (k+1) x y p q = advance k x y p q + advance k (x+3^p) (y+3^q) p q := by
  unfold advance rows
  rw [pow_succ' 2 k,split_pairs]
  congr 1
  · exact sum_congr rfl fun t _ => failure_next k x y p q t
  · refine sum_congr rfl fun t _ => ?_
    rw [show x+3^p*(2*t+1) = x+3^p+3^p*(2*t) by ring,
      show y+3^q*(2*t+1) = y+3^q+3^q*(2*t) by ring]
    exact failure_next k _ _ _ _ _

end

end FormalDerivativeCollatz.Coupling
