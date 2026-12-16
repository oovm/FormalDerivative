import FormalDerivativeCollatz.CoupledWindowBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j b d : ℕ}

/-- No tie at an integral level: two odd inputs whose quotient
    is a power of two must be equal. -/
theorem window_no_tie (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hd : 0 < d) (i : ℕ) (k : ℤ) :
    lagLevel x i d ≠ (k:ℝ) := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  obtain ⟨s,hs,_⟩ := lag_common_lift h hp i d
  intro he
  let m := (s-k).toNat
  let n := (k-s).toNat
  have hm : (m:ℝ) - n = (s:ℝ) - k := by
    have : (m:ℤ) - n = s-k := by unfold m n; omega
    exact_mod_cast this
  have hv : binaryPhase (2^m*x (i+d)) = binaryPhase (2^n*x i) := by
    rw [lag_binary_scaled (hp _),lag_binary_scaled (hp _)]
    linarith only [he,hs,hm]
  have hu : 2^m*x (i+d) = 2^n*x i := by
    have h₁ := hp i
    have h₂ := hp (i+d)
    rcases lt_trichotomy (2^m*x (i+d)) (2^n*x i) with ht|ht|ht
    · exact (hv.not_lt ((lag_binary_lt (by positivity) (by positivity)).mpr ht)).elim
    · exact ht
    · exact (hv.not_gt ((lag_binary_lt (by positivity) (by positivity)).mpr ht)).elim
  have := hi (odd_successor_unique (ho _) (ho _) hu)
  omega

theorem window_level_bounds (hp : ∀ j, 0 < x j)
    (hs : Summable (fun j => lagError (x j))) (hb : lagTail x b < 1)
    (hi : b ≤ i) (hd : 0 < d) :
    d*binaryAngle < lagLevel x i d ∧ lagLevel x i d < d*binaryAngle+1 := by
  rw [lag_tail_level]
  have ha := lag_tail_decreases hp
  constructor
  · linarith only [ha (show i < i+d by omega)]
  · linarith only [hb,ha.antitone hi,lag_tail_nonneg hp hs (i+d)]

/-- The first crossing of a strict threshold on a finite interval. -/
theorem window_crossing (P : ℕ → Prop) (hij : i ≤ j) (hi : P i) (hj : ¬ P j) :
    ∃ t, i ≤ t ∧ t < j ∧ P t ∧ ¬ P (t+1) := by
  induction j, hij using Nat.le_induction with
  | base => exact (hj hi).elim
  | succ j hle ih =>
    by_cases hc : P j
    · exact ⟨j,hle,by omega,hc,hj⟩
    obtain ⟨t,ht,hu,hv,hw⟩ := ih hc
    exact ⟨t,ht,by omega,hv,hw⟩

end FormalDerivativeCollatz.Coupling
