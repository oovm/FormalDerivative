import FormalDerivativeCollatz.CoupledReturn

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

/-- The possible paid edges on a return path. Each equation fixes u given y. -/
def Ticket (u y : ℕ) : Prop :=
  y = 3*u ∨ y = 9*u ∨ y = 27*u ∨ y = 81*u ∨
  y = 108*u+1 ∨ y = 324*u+3 ∨ y = 324*u+1 ∨ y = 972*u+3 ∨
  y = 972*u+1 ∨ y = 2916*u+3 ∨
  9*y+1 = 1024*u ∨ 9*y+1 = 2048*u ∨ 9*y+1 = 4096*u ∨
  9*y+1 = 8192*u ∨ 9*y+1 = 16384*u ∨ 9*y+1 = 32768*u

theorem ticket_bounds {u y : ℕ} (hu : u%2 = 1) (ht : Ticket u y) :
    y%2 = 1 ∧ 3*u ≤ y ∧ y ≤ 3641*u := by
  unfold Ticket at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega

/-- If a higher power is true but the unit is false, some forward edge fails. -/
theorem unit_return (hp : OrbitInvariant P) {u : ℕ} (hu : u%2 = 1) (hn : u%3 ≠ 0)
    (h : P (3*u) ∨ P (9*u) ∨ P (27*u)) (hf : ¬ P u) :
    ∃ y, Ticket u y ∧ Outward P y := by
  by_contra! hno
  have step (y : ℕ) (hy : Ticket u y) (hy' : P y) : P (3*y) := by
    by_contra hh
    exact hno y hy ⟨hy',hh⟩
  have h27 : P (27*u) := by
    have h₉ : P (9*u) → P (27*u) := by
      rw [show 27*u = 3*(9*u) by omega]
      exact step _ (by unfold Ticket; omega)
    rcases h with h|h|h
    · apply h₉
      rw [show 9*u = 3*(3*u) by omega]
      exact step _ (by unfold Ticket; omega) h
    · exact h₉ h
    · exact h
  have h81 : P (81*u) := by
    rw [show 81*u = 3*(27*u) by omega]
    exact step _ (by unfold Ticket; omega) h27
  have h243 : P (243*u) := by
    rw [show 243*u = 3*(81*u) by omega]
    exact step _ (by unfold Ticket; omega) h81
  obtain ⟨j,w,hj,he⟩ := choose_return hn
  have hjp : P (3^j*u) := by
    rcases hj with rfl|rfl|rfl
    · exact h27
    · exact h81
    · exact h243
  have hw : P w := by
    rcases he with he|he
    · exact (return_even hp hu j he).mp hjp
    · apply (return_odd hp hu j he).mp
      rw [show 9*(4*(3^j*u)+1) = 3*(3*(4*(3^j*u)+1)) by omega]
      apply step
      · rcases hj with rfl|rfl|rfl <;> unfold Ticket <;> norm_num <;> omega
      apply step
      · rcases hj with rfl|rfl|rfl <;> unfold Ticket <;> norm_num <;> omega
      exact (affine_lift hp (by simp [Nat.mul_mod, Nat.pow_mod, hu])).mp hjp
  have ht : Ticket u w := by
    rcases hj with rfl|rfl|rfl <;> rcases he with he|he <;>
      norm_num at he <;> unfold Ticket <;> omega
  have hw' := step w ht hw
  rw [color_odd hp (show (3*w)%2 = 1 by have := ticket_bounds hu ht; omega),
    show 3*(3*w)+1 = 9*w+1 by omega] at hw'
  apply hf
  rcases he with he|he
  · rw [he,show 4*(4^j*(4*u)) = 2^(2*j+4)*u by
          rw [pow_add,pow_mul]; ring,dyadic_color hp] at hw'
    exact hw'
  · rw [he,show 4*(4^j*(8*u)) = 2^(2*j+5)*u by
          rw [pow_add,pow_mul]; ring,dyadic_color hp] at hw'
    exact hw'

/-- Even if x has arbitrarily high 3-adic valuation, the three shifted
    sources below are units. Only the first three powers are needed. -/
theorem reverse_to_outward (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1)
    (ht : P (3*x)) (hf : ¬ P x) :
    ∃ u y, (u = x ∨ u = 4*x+1 ∨ u = 8*x+1 ∨ u = 64*x+7) ∧
      Ticket u y ∧ Outward P y := by
  by_cases hm : x%3 = 0
  · by_cases ha : P (9*(4*x+1))
    · obtain ⟨y,hy⟩ := unit_return hp (u := 4*x+1) (by omega) (by omega)
        (.inr (.inl ha)) (fun h => hf ((affine_lift hp hx).mpr h))
      exact ⟨_,y,.inr (.inl rfl),hy⟩
    by_cases hb : P (27*(8*x+1))
    · obtain ⟨y,hy⟩ := unit_return hp (u := 8*x+1) (by omega) (by omega)
        (.inr (.inr hb)) (fun h => ha ((first_bridge hp hx).mpr h))
      exact ⟨_,y,.inr (.inr (.inl rfl)),hy⟩
    obtain ⟨y,hy⟩ := unit_return hp (u := 64*x+7) (by omega) (by omega)
      (.inl ((last_bridge hp hx).mpr ht)) (fun h => hb ((second_bridge hp hx).mpr h))
    exact ⟨_,y,.inr (.inr (.inr rfl)),hy⟩
  · obtain ⟨y,hy⟩ := unit_return hp hx hm (.inl ht) hf
    exact ⟨x,y,.inl rfl,hy⟩

end FormalDerivativeCollatz.Coupling
