import FormalDerivativeCollatz.CoupledNetCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j k d L : ℕ}

/-- Integer part of the restored log growth, with the powers of two
    put back. Only finite pieces of the odd trajectory are used. -/
noncomputable def gainDigit (x : ℕ → ℕ) (i d : ℕ) : ℤ := ⌊lagLevel x i d⌋

/-- A later row wins if at its first difference, reading from L, it
    has the larger digit. Earlier weak comparisons suffice. -/
def GainWin (x : ℕ → ℕ) (L i j : ℕ) : Prop :=
  ∃ d ≥ L, gainDigit x i d < gainDigit x j d ∧
    ∀ c, L ≤ c → c < d → gainDigit x i c ≤ gainDigit x j c

theorem gain_win_trans (h₁ : GainWin x L i j) (h₂ : GainWin x L j k) :
    GainWin x L i k := by
  obtain ⟨d,hd,ha,hb⟩ := h₁
  obtain ⟨e,he,hc,hf⟩ := h₂
  refine ⟨min d e,le_min hd he,?_,?_⟩
  · rcases lt_trichotomy d e with h|h|h
    · rw [min_eq_left h.le]
      exact ha.trans_le (hf d hd h)
    · subst e
      rw [min_self]
      exact ha.trans hc
    rw [min_eq_right h.le]
    exact (hb e he h).trans_lt hc
  intro c hcl hcu
  exact (hb c hcl (lt_min_iff.mp hcu).1).trans (hf c hcl (lt_min_iff.mp hcu).2)

theorem gain_win_ne (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hw : GainWin x L i j) : x i ≠ x j := by
  intro he
  obtain ⟨d,_,hd,_⟩ := hw
  have hs : lagLevel x i d = lagLevel x j d := by
    unfold lagLevel
    congr 1
    exact sum_congr rfl (fun t _ => by rw [odd_repeat_shift h ho he t])
  exact hd.ne (congrArg (fun u : ℝ => ⌊u⌋) hs)

/-- Exact integer interpretation. The exponent on the left is a
    proposed digit threshold, not a branch chosen after the test. -/
theorem gain_digit_test (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (i d k : ℕ) :
    (k:ℤ) ≤ gainDigit x i d ↔ 2^k*x i ≤ 2^(∑ t ∈ range d, a (i+t))*x (i+d) := by
  have ht : lagLevel x i d = binaryPhase (x (i+d)) - binaryPhase (x i) +
      ((∑ t ∈ range d, a (i+t) : ℕ):ℝ) := by
    unfold lagLevel
    simp_rw [fun j => lag_error_step (hp (i+j+1)) (h (i+j))]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]
    have he := sum_range_sub (fun j => binaryPhase (x (i+j))) d
    simp only [Nat.add_zero, ← Nat.add_assoc] at he
    rw [he]
    ring
  have hi := hp i
  have hj := hp (i+d)
  rw [gainDigit,Int.le_floor,ht]
  conv_rhs => rw [← not_lt,← lag_binary_lt (by positivity) (by positivity),
    lag_binary_scaled hj,lag_binary_scaled hi,not_lt]
  push_cast
  constructor <;> intro hh <;> linarith only [hh]

end FormalDerivativeCollatz.Coupling
