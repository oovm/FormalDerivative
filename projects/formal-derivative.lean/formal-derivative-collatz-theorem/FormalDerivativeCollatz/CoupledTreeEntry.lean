import FormalDerivativeCollatz.CoupledSlopeAlternative

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A forward invariant set with no two distinct points having the same
successor. A single escaping ray and the union of all cycles both qualify. -/
structure ForwardSpine (S : Set ℕ) : Prop where
  step : ∀ {x}, x ∈ S → shortcut x ∈ S
  inj : Set.InjOn shortcut S

/-- The specified endpoint is the first point of S visited by this source. -/
structure FirstEntry (S : Set ℕ) (v s z : ℕ) : Prop where
  mem : z ∈ S
  endpt : shortcut^[s] v = z
  early : ∀ j < s, shortcut^[j] v ∉ S

theorem ForwardSpine.iter {S : Set ℕ} (h : ForwardSpine S) (k : ℕ) :
    Set.InjOn (shortcut^[k]) S := by
  induction k with
  | zero => exact fun _ _ _ _ he => he
  | succ k ih =>
    intro x hx y hy he
    rw [iterate_succ_apply, iterate_succ_apply] at he
    exact h.inj hx hy (ih (h.step hx) (h.step hy) he)

theorem FirstEntry.unique {S : Set ℕ} {u a b x y : ℕ} (h : FirstEntry S u a x)
    (g : FirstEntry S u b y) : a = b ∧ x = y := by
  rcases lt_trichotomy a b with hl|hl|hl
  · exact (g.early a hl (h.endpt.symm ▸ h.mem)).elim
  · subst b
    exact ⟨rfl, h.endpt.symm.trans g.endpt⟩
  exact (h.early b hl (g.endpt.symm ▸ g.mem)).elim

theorem FirstEntry.shift {S : Set ℕ} {v s z k : ℕ} (h : FirstEntry S v s z) (hk : k ≤ s) :
    FirstEntry S (shortcut^[k] v) (s-k) z := by
  refine ⟨h.mem, ?_, fun j hj => ?_⟩
  · rw [← iterate_add_apply, Nat.sub_add_cancel hk, h.endpt]
  rw [← iterate_add_apply]
  exact h.early _ (by omega)

/-- After a simultaneous shift of k steps the endpoint and truncated
entry time suffice to recover the original label. -/
theorem FirstEntry.decode {S : Set ℕ} {u v a b x y k : ℕ} (hs : ForwardSpine S)
    (h : FirstEntry S u a x) (g : FirstEntry S v b y)
    (he : shortcut^[k] u = shortcut^[k] v) (hc : min a k = min b k) : x = y := by
  by_cases ha : k ≤ a
  · have hb : k ≤ b := by omega
    have h' := h.shift ha
    rw [he] at h'
    exact (h'.unique (g.shift hb)).2
  have hab : a = b := by omega
  subst b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ha)
  rw [add_comm a, iterate_add_apply, iterate_add_apply, h.endpt, g.endpt] at he
  exact hs.iter d h.mem g.mem he

end FormalDerivativeCollatz.Coupling
