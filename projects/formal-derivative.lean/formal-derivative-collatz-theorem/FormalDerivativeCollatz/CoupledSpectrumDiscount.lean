import FormalDerivativeCollatz.CoupledSpectrumSparse

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Weight every source by a decreasing function of its one-based
position among realizations of the very same entry derivative. -/
noncomputable def rankTerm (S : Set ℕ) (a z : ℕ → ℕ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  h ((earlierSources S i (a i) (z i)).card+1) / i

theorem high_rank_sum {A : Finset ℕ} {S : Set ℕ} {a z : ℕ → ℕ}
    (hp : ∀ i ∈ A, 0 < i) (hl : ∀ i ∈ A, ¬ LowRank S i (a i) (z i))
    {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) (hm : Antitone h)
    (ht : Summable (fun r : ℕ => h (2^r))) :
    ∑ i ∈ A, rankTerm S a z h i ≤ ∑' r : ℕ, (32:ℝ)^32 * h (2^r) := by
  have hb : 1 < (32:ℕ)^32 := by decide
  refine shell_sum_bound A id hb (ht.mul_left _) (fun r => mul_nonneg
    (by positivity) (hn _)) ?_ hp
  intro r C hc hu
  have hs : C ⊆ range ((32^32)^(r+1)) := fun i hi => mem_range.mpr (hu i hi).2
  have hh := card_le_card hs
  rw [card_range] at hh
  calc
    _ ≤ ∑ _i ∈ C, h (2^r) / (((32:ℝ)^32)^r) := by
      apply sum_le_sum
      intro i hi
      have hb' : (32^32)^r ≤ i := (hu i hi).1
      have hr := Nat.log_mono_right (b := 32^32) hb'
      rw [Nat.log_pow hb] at hr
      have hk := le_of_not_gt (show ¬ (earlierSources S i (a i) (z i)).card <
        2 ^ Nat.log (32^32) i from hl i (hc hi))
      unfold rankTerm
      have hd : 2^r ≤ (earlierSources S i (a i) (z i)).card+1 :=
        (Nat.pow_le_pow_right (by decide) hr).trans (hk.trans (Nat.le_succ _))
      apply (div_le_div_of_nonneg_right (hm hd) (Nat.cast_nonneg i)).trans
      apply div_le_div_of_nonneg_left (hn _) (by positivity)
      exact_mod_cast hb'
    _ = C.card * (h (2^r) / (((32:ℝ)^32)^r)) := by simp
    _ ≤ ((32:ℝ)^32)^(r+1) * (h (2^r) / (((32:ℝ)^32)^r)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (div_nonneg (hn _) (by positivity))
    _ = _ := by rw [pow_succ]; field_simp

end FormalDerivativeCollatz.Coupling
