import FormalDerivativeCollatz.CoupledTreeSpine

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- A single predecessor tree contributes its largest arrival derivative
divided by the height of its root. -/
noncomputable def treeWeight (w : ℕ) (q : ℝ) : ℝ :=
  exp (q * (bestGain w - log w))

theorem best_tree_source {w : ℕ} (hw : 0 < w) :
    ∃ v : ℕ, 0 < v ∧ shortcut^[(bestClocks w).1] v = w ∧
      bestGain w - log w ≤ -log v := by
  obtain ⟨v, hv, hm, hg⟩ := (bestGain_spec hw).1
  refine ⟨v, hv, hm, ?_⟩
  have he := (pathError_between hv (bestClocks w).1).1
  unfold pathError at he
  rw [hm] at he
  rw [← hg]
  unfold gain
  linarith

theorem treeWeight_shell {w v r : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (h : bestGain w - log w ≤ -log v) (hr : 32^r ≤ v) :
    treeWeight w q ≤ (exp (q * log 32)^r)⁻¹ := by
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 32^r)
    (by exact_mod_cast hr : (32:ℝ)^r ≤ v)
  rw [Real.log_pow] at hl
  rw [treeWeight, ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left (h.trans (neg_le_neg hl)) hq
  linarith

/-- Any one off-spine predecessor per distinct spine endpoint, optimized
over its entire inverse tree. The bound is independent of the spine. -/
theorem off_spine_sum {S : Set ℕ} (hs : ForwardSpine S)
    {A : Finset ℕ} {w z : ℕ → ℕ} (hz : Set.InjOn z A)
    (he : ∀ i ∈ A, 0 < w i ∧ w i ∉ S ∧ shortcut (w i) = z i ∧ z i ∈ S)
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    ∑ i ∈ A, treeWeight (w i) q ≤ 2139 / (1-31/exp (q * log 32)) := by
  classical
  have h (i : ℕ) : ∃ v : ℕ, i ∈ A → 0 < v ∧ shortcut^[(bestClocks (w i)).1] v = w i ∧
      bestGain (w i) - log (w i) ≤ -log v := by
    by_cases hi : i ∈ A
    · obtain ⟨v, hv⟩ := best_tree_source (he i hi).1
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun h' => (hi h').elim⟩
  choose v hv using h
  have ha (i : ℕ) (hi : i ∈ A) :
      FirstEntry S (v i) ((bestClocks (w i)).1+1) (z i) := by
    obtain ⟨_, hw, hm, hu⟩ := he i hi
    exact hs.first hw (hv i hi).2.1 hm hu
  have hh := entry_weight_tail hs hz (v := v) (a := fun i => (bestClocks (w i)).1+1)
    ha hb (f := fun i => treeWeight (w i) q)
    (fun i hi _ hr => treeWeight_shell hq (hv i hi).2.2 hr) 0
    (fun i hi => by rw [pow_zero]; exact (hv i hi).1)
  simpa only [pow_zero, mul_one] using hh

end FormalDerivativeCollatz.Coupling
