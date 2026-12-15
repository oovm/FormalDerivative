import FormalDerivativeCollatz.CoupledTreeLimit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A simultaneous shift retains both clocks once the odd count of the
discarded prefix is recorded. The paths may enter at the same point. -/
theorem FirstEntry.decode_clocks {S : Set ℕ} {u v a b x y k : ℕ} (hs : ForwardSpine S)
    (h : FirstEntry S u a x) (g : FirstEntry S v b y)
    (he : shortcut^[k] u = shortcut^[k] v) (hc : min a k = min b k)
    (ho : oddSteps k u = oddSteps k v) :
    x = y ∧ a = b ∧ oddSteps a u = oddSteps b v := by
  have hz := h.decode hs g he hc
  refine ⟨hz, ?_⟩
  by_cases ha : k ≤ a
  · have hb : k ≤ b := by omega
    have h' := h.shift ha
    rw [he] at h'
    have hd := (h'.unique (g.shift hb)).1
    have hab : a = b := by omega
    subst b
    refine ⟨rfl, ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [oddSteps_concat, oddSteps_concat, he, ho]
  have hab : a = b := by omega
  subst b
  refine ⟨rfl, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ha)
  rw [oddSteps_concat, oddSteps_concat, h.endpt, g.endpt, hz] at ho
  exact Nat.add_right_cancel ho

/-- Only one representative of a given entry point, arrival time and
odd count is needed. No bound on the arrival time is imposed. -/
def DistinctEntries {ι : Type*} (A : Finset ι) (v a z : ι → ℕ) : Prop :=
  Set.InjOn (fun i => (z i, a i, oddSteps (a i) (v i))) A

theorem DistinctEntries.sources {ι : Type*} {A : Finset ι} {S : Set ℕ}
    {v a z : ι → ℕ} (hd : DistinctEntries A v a z)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i)) : Set.InjOn v A := by
  intro i hi j hj h
  have hh := he i hi
  rw [h] at hh
  obtain ⟨ha, hz⟩ := hh.unique (he j hj)
  apply hd hi hj
  simp only [h, ha, hz]

end FormalDerivativeCollatz.Coupling
