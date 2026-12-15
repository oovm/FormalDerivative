import FormalDerivativeCollatz.CoupledTreeWeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem odd_tree_sum {S : Set ℕ} (hs : ForwardSpine S)
    {A : Finset ℕ} {u : ℕ → ℕ} (hu : Set.InjOn u A)
    (hm : ∀ i ∈ A, u i ∈ S ∧ u i % 2 = 1)
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    ∑ i ∈ A, treeWeight (3*u i+1) q ≤ 2139 / (1-31/exp (q * log 32)) := by
  apply off_spine_sum hs (w := fun i => 3*u i+1) (z := fun i => shortcut (u i)) _ _ hq hb
  · intro i hi j hj he
    exact hu hi hj (hs.inj (hm i hi).1 (hm j hj).1 he)
  · intro i hi
    obtain ⟨ha, ho⟩ := hm i hi
    obtain ⟨hw, he⟩ := hs.odd_side ha ho
    exact ⟨by omega, hw, he, hs.step ha⟩

/-- One common budget over all odd positions of all cycles, with one
maximizer per off-cycle predecessor tree and no choice of cycle length. -/
theorem periodic_tree_summable {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    Summable (fun n : {n : ℕ // Returns n ∧ n%2 = 1} => treeWeight (3*n.val+1) q) := by
  refine summable_of_sum_le (c := 2139 / (1-31/exp (q * log 32)))
    (fun n => (exp_pos _).le) (fun A => ?_)
  let f := (Subtype.val : {n : ℕ // Returns n ∧ n%2 = 1} → ℕ)
  have hh := odd_tree_sum cycle_spine (A := A.image f) (u := id) (injective_id.injOn)
    (by
      intro i hi
      obtain ⟨n, _, rfl⟩ := mem_image.mp hi
      exact n.property) hq hb
  rw [sum_image (show Injective f from Subtype.val_injective).injOn] at hh
  exact hh

theorem escape_tree_sum {x : ℕ} (hi : Injective (fun t : ℕ => shortcut^[t] x))
    (A : Finset ℕ) (ho : ∀ i ∈ A, shortcut^[i] x % 2 = 1)
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    ∑ i ∈ A, treeWeight (3*shortcut^[i] x+1) q ≤ 2139 / (1-31/exp (q * log 32)) :=
  odd_tree_sum (escape_spine hi) hi.injOn (fun i h => ⟨⟨i, rfl⟩, ho i h⟩) hq hb

end FormalDerivativeCollatz.Coupling
