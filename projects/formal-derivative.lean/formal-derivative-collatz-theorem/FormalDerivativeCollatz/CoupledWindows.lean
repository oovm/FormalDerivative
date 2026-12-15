import FormalDerivativeCollatz.CoupledShift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

/-- Cost before the right endpoint; the last selected interval may overhang by H. -/
def blockSum (w : ℕ → ℝ) (a n : ℕ) := ∑ t ∈ range n, w (a+t)

theorem block_add (w : ℕ → ℝ) (a n m : ℕ) :
    blockSum w a (n+m) = blockSum w a n + blockSum w (a+n) m := by
  simp only [blockSum,sum_range_add,add_assoc]

theorem block_mono {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (a : ℕ) {l m : ℕ} (hl : l ≤ m) :
    blockSum w a l ≤ blockSum w a m :=
  sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => hw _)

theorem block_head {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (a N : ℕ) :
    blockSum w (a+1) N ≤ blockSum w a (N+1) := by
  rw [Nat.add_comm N 1,block_add]
  exact le_add_of_nonneg_left (show 0 ≤ blockSum w a 1 by unfold blockSum; exact sum_nonneg fun _ _ => hw _)

/-- A finite one-sided maximal inequality. Each chosen interval is charged once. -/
theorem charge_windows {P : ℕ → Prop} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {H : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ n, ¬ P n → ∃ l : ℕ, 0 < l ∧ l ≤ H ∧ v*l ≤ blockSum w n l)
    (a N : ℕ) : v * misses P a N ≤ blockSum w a (N+H) := by
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases hN : N = 0
    · subst N
      simp only [misses,range_zero,filter_empty,card_empty,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun _ _ => hw _
    by_cases hp : P a
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      rw [show m.succ = 1+m by omega,misses_add,
        show misses P a 1 = 0 by simp [misses,hp],zero_add,
        show 1+m+H = m+H+1 by omega]
      exact (ih m (by omega) (a+1)).trans (block_head hw a _)
    obtain ⟨l,hl,hH,hb⟩ := h a hp
    by_cases he : N ≤ l
    · exact (mul_le_mul_of_nonneg_left ((misses_le P a N).trans
        (by exact_mod_cast he : (N:ℝ) ≤ l)) hv).trans (hb.trans (block_mono hw a (by omega)))
    have hr := ih (N-l) (by omega) (a+l)
    have hm := (mul_le_mul_of_nonneg_left (misses_le P a l) hv).trans hb
    conv_lhs => rw [show N = l + (N-l) by omega,misses_add,mul_add]
    conv_rhs => rw [show N+H = l+(N-l+H) by omega,block_add]
    exact add_le_add hm hr

end

end FormalDerivativeCollatz.Coupling
