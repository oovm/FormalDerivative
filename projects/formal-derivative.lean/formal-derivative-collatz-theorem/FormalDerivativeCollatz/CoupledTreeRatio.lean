import FormalDerivativeCollatz.CoupledTreeCycle

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- The q-th power of the derivative ratio at the common endpoint.
Even input positions contribute zero. -/
noncomputable def forkMass (x t : ℕ) (q : ℝ) : ℝ :=
  if shortcut^[t] x % 2 = 1 then
    exp (q * (bestGain (3*shortcut^[t] x+1) - log 3 - gain x t))
  else 0

theorem forkMass_nonneg (x t : ℕ) (q : ℝ) : 0 ≤ forkMass x t q := by
  unfold forkMass
  split <;> positivity

/-- The main path's exact affine error controls the change from height
normalization to the relative derivative at the fork. -/
theorem forkMass_le {x t p : ℕ} (hx : 0 < x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t))
    (hf : ∀ j < t, 32^p ≤ shortcut^[j] x)
    {q : ℝ} (hq : 0 ≤ q) :
    forkMass x t q ≤ exp (q * (log x + joinError p + log 4 - log 3)) *
      treeWeight (3*shortcut^[t] x+1) q := by
  unfold forkMass treeWeight
  split
  · rw [← exp_add, exp_le_exp, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hq
    have hu := shortcut_pos_iterate hx t
    have hl := log_le_log (by positivity : (0:ℝ) < ↑(3*shortcut^[t] x+1 : ℕ))
      (by exact_mod_cast (show 3*shortcut^[t] x + 1 ≤ 4*shortcut^[t] x by omega) :
        (↑(3*shortcut^[t] x+1 : ℕ) : ℝ) ≤ 4 * ↑(shortcut^[t] x))
    rw [log_mul (by norm_num) (by positivity)] at hl
    have hh := pathError_tail hx hi hf
    unfold pathError at hh
    unfold gain
    linarith
  positivity

theorem forkMass_sum {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun t : ℕ => shortcut^[t] x))
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) (A : Finset ℕ) :
    ∑ i ∈ A, forkMass x i q ≤ exp (q * (log x + joinError 0 + log 4 - log 3)) *
      (2139 / (1-31/exp (q * log 32))) := by
  let B := A.filter fun i => shortcut^[i] x % 2 = 1
  have he : ∑ i ∈ A, forkMass x i q = ∑ i ∈ B, forkMass x i q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have hn : shortcut^[i] x % 2 ≠ 1 := fun ho => h (mem_filter.mpr ⟨hi, ho⟩)
    simp [forkMass, hn]
  rw [he]
  have h := escape_tree_sum hi B (fun _ hi => (mem_filter.mp hi).2) hq hb
  apply le_trans _ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun i _ => forkMass_le hx hi.injOn
    (fun j _ => by rw [pow_zero]; exact shortcut_pos_iterate hx j) hq

theorem forkMass_summable {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun t : ℕ => shortcut^[t] x))
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    Summable (fun t => forkMass x t q) :=
  summable_of_sum_le (fun t => forkMass_nonneg x t q) (forkMass_sum hx hi hq hb)

end FormalDerivativeCollatz.Coupling
