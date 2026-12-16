import FormalDerivativeCollatz.CoupledLagTail

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The lag is fixed for the entire infinite tail in both orders. -/
def SingleLag (x : ℕ → ℕ) (b i d : ℕ) : Prop :=
  0 < d ∧ ∀ j, b ≤ j →
    (dyadLoss (x (j+d)) (x j) = 1 ↔ j = i) ∧ dyadLoss (x j) (x (j+d)) = 0

variable {x a : ℕ → ℕ} {b i d : ℕ}

/-- A cut strictly between two consecutive tails, with room for the
    lag error, distinguishes one row from every other row at once. -/
theorem lag_isolate (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (hp : ∀ j, 0 < x j)
    (hs : Summable (fun j => lagError (x j))) (hb : lagTail x b < 1)
    (hi : b ≤ i) (hd : 0 < d) (k : ℤ)
    (hl : lagTail x (i+1) < k - d*binaryAngle)
    (hu : k - d*binaryAngle + lagTail x d < lagTail x i) :
    SingleLag x b i d := by
  have hm := (lag_tail_decreases hp).antitone
  have hn := lag_tail_nonneg hp hs
  have ha : 0 < (k:ℝ) - d*binaryAngle := (hn _).trans_lt hl
  have hc : (k:ℝ) - d*binaryAngle < 1 := by linarith [hm hi, hn d]
  have bounds (j : ℕ) (hj : b ≤ j) :
      (k:ℝ)-1 < lagLevel x j d ∧ lagLevel x j d < (k:ℝ)+1 := by
    rw [lag_tail_level]
    constructor
    · linarith only [hc,hm (Nat.le_add_right j d)]
    · linarith only [ha,hb,hm hj,hn (j+d)]
  have above (j : ℕ) (hj : j ≤ i) : (k:ℝ) < lagLevel x j d := by
    rw [lag_tail_level]
    linarith only [hu,hm hj,hm (Nat.le_add_left d j)]
  have below (j : ℕ) (hj : i < j) : lagLevel x j d < (k:ℝ) := by
    rw [lag_tail_level]
    linarith only [hl,hm (show i+1 ≤ j by omega), hn (j+d)]
  refine ⟨hd,?_⟩
  intro j hj
  have hk (r : ℤ) (hlo : (k:ℝ)-1 < r) (hhi : (r:ℝ) < k+1) : r = k := by
    have : k-1 < r := by exact_mod_cast hlo
    have : r < k+1 := by exact_mod_cast hhi
    omega
  have h₁ := bounds j hj
  have h₂ := bounds (j+1) (by omega)
  constructor
  · rw [lag_down_iff h hp]
    constructor
    · rintro ⟨r,hr,hr'⟩
      obtain rfl := hk r (h₂.1.trans_le hr) (hr'.trans h₁.2)
      rcases lt_trichotomy j i with ht|ht|ht
      · exact False.elim ((not_lt_of_ge hr) (above _ ht))
      · exact ht
      exact False.elim ((not_lt_of_ge hr'.le) (below j ht))
    rintro rfl
    exact ⟨k,(below _ (by omega)).le,above _ le_rfl⟩
  have hz : dyadLoss (x j) (x (j+d)) ≠ 1 := by
    rw [ne_eq,lag_up_iff h hp]
    rintro ⟨r,hr,hr'⟩
    obtain rfl := hk r (h₁.1.trans hr) (hr'.trans_lt h₂.2)
    rcases le_or_gt j i with ht|ht
    · exact (not_lt_of_ge hr.le) (above j ht)
    exact (not_lt_of_ge hr') (below _ (by omega))
  have := dyad_loss_one (v := x j) (hp (j+d))
  omega

end FormalDerivativeCollatz.Coupling
