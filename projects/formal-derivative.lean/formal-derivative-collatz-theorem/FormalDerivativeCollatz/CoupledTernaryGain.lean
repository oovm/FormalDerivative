import FormalDerivativeCollatz.CoupledTernaryBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- The normalized cost of an alternative odd run followed by b halvings. -/
noncomputable def sourceGain (a b : ℕ) : ℝ :=
  a*log 3 - ((a:ℝ)+b)*log 2

theorem LeastMiss.gain_height {x t b a : ℕ} (hx : LeastMiss x)
    (hd : 3^a ∣ 2^b*shortcut^[t] x+1) :
    sourceGain a b ≤ log ((shortcut^[t] x:ℝ)+1)-log ((x:ℝ)+1) := by
  have he := hx.ternary_height t b a hd
  have ht : 3^a*(x+1) ≤ 2^(a+b)*(shortcut^[t] x+1) := by
    rw [pow_add,mul_assoc]
    refine he.trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.mul_succ]
    have := Nat.two_pow_pos b
    omega
  have hl := log_le_log (by positivity : (0:ℝ) < 3^a*((x:ℝ)+1))
    (by exact_mod_cast ht : (3:ℝ)^a*((x:ℝ)+1) ≤ 2^(a+b)*((shortcut^[t] x:ℝ)+1))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_add] at hl
  unfold sourceGain
  linarith only [hl]

theorem LeastMiss.gain_clock {x t b a : ℕ} (hx : LeastMiss x)
    (hd : 3^a ∣ 2^b*shortcut^[t] x+1) :
    sourceGain a b + (t:ℝ)*log 2 ≤ (oddSteps t x:ℝ)*log 3 +
      min (((t:ℝ)-oddSteps t x)*log (((x:ℝ)+2)/(x+1))) (pathError x t) := by
  have he := hx.gain_height hd
  rw [min_def]
  split
  · linarith only [he,hx.shifted_budget t]
  have hp : 0 < x := hx.pos
  have hy : 0 < (shortcut^[t] x:ℝ) := by exact_mod_cast shortcut_pos_iterate hp t
  have h₁ : (x:ℝ) ≤ shortcut^[t] x := by exact_mod_cast hx.floor t
  have h₂ := log_le_log (by positivity : (0:ℝ) < ((shortcut^[t] x:ℝ)+1)*x)
    (by nlinarith : ((shortcut^[t] x:ℝ)+1)*x ≤ (shortcut^[t] x:ℝ)*(x+1))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h₂
  unfold pathError
  linarith only [he,h₂]

theorem LeastMiss.gain_simple {x t b a p : ℕ} (hx : LeastMiss x)
    (hd : 3^a ∣ 2^b*shortcut^[t] x+1) (hp : 32^p ≤ x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t)) :
    sourceGain a b + (t:ℝ)*log 2 ≤ (oddSteps t x:ℝ)*log 3 + joinError p := by
  refine (hx.gain_clock hd).trans (add_le_add_right ?_ _)
  exact (min_le_right _ _).trans (pathError_tail hx.pos hi (fun j _ => hp.trans (hx.floor j)))

end FormalDerivativeCollatz.Coupling
