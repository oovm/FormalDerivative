import FormalDerivativeCollatz.CoupledTernaryDescent

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A finite invariant set can be treated through its extrema and the
    existence of a predecessor at every point. No ordering enumeration
    or assumption on the least period is needed. -/
structure TernaryBand (P : ℕ → Prop) (m M : ℕ) : Prop where
  pos : 0 < m
  left : P m
  right : P M
  bounds : ∀ x, P x → m ≤ x ∧ x ≤ M
  narrow : M ≤ 3*m
  next : ∀ x, P x → P (shortcut x)
  prev : ∀ x, P x → ∃ y, P y ∧ shortcut y = x

def BandNeighbors (P : ℕ → Prop) (a b : ℕ) : Prop :=
  P a ∧ P b ∧ a < b ∧ ∀ z, P z → a < z → b ≤ z

variable {P : ℕ → Prop} {m M : ℕ}

/-- The branch cut is forced by the two extrema. -/
theorem band_parity (h : TernaryBand P m M) {x : ℕ} (hx : P x) :
    (x % 2 = 0 ∧ 2*m ≤ x ∧ 2*shortcut x = x) ∨
    (x % 2 = 1 ∧ x < 2*m ∧ 2*shortcut x = 3*x+1) := by
  have hb := h.bounds _ (h.next _ hx)
  have hw := h.narrow
  have ht := twice_shortcut x
  rcases Nat.mod_two_eq_zero_or_one x with he|he <;>
    rw [he] at ht <;> norm_num at ht <;> omega

/-- Images of the largest and smallest inputs are neighbors. -/
theorem band_extreme_images (h : TernaryBand P m M) :
    BandNeighbors P (shortcut M) (shortcut m) ∧
    2*shortcut M = M ∧ 2*shortcut m = 3*m+1 := by
  have hp := h.pos
  have hw := h.narrow
  have hm := h.bounds _ (h.next _ h.right)
  have h₁ := band_parity h h.left
  have h₂ := band_parity h h.right
  refine ⟨⟨h.next _ h.right,h.next _ h.left,by omega,?_⟩,by omega,by omega⟩
  intro z hz hlt
  obtain ⟨y,hy,rfl⟩ := h.prev _ hz
  have := h.bounds _ hy
  have := band_parity h hy
  omega

/-- Until the two branches differ, adjacency propagates through the
    real predecessor relation, even across holes in the integer set. -/
theorem band_neighbors_step (h : TernaryBand P m M) {a b : ℕ}
    (hn : BandNeighbors P a b) (he : a%2 = b%2) :
    BandNeighbors P (shortcut a) (shortcut b) := by
  obtain ⟨ha,hb,hab,hno⟩ := hn
  have h₁ := band_parity h ha
  have h₂ := band_parity h hb
  refine ⟨h.next _ ha,h.next _ hb,by omega,?_⟩
  intro z hz hz'
  obtain ⟨y,hy,rfl⟩ := h.prev _ hz
  have hw := h.narrow
  have ha' := h.bounds _ ha
  have hb' := h.bounds _ hb
  have hy' := h.bounds _ hy
  have h₃ := band_parity h hy
  by_cases hlt : a < y
  · have := hno y hy hlt
    omega
  omega

/-- When the neighbors split, the odd lower input maps to the maximum
    and the even upper input to the minimum. -/
theorem band_neighbors_split (h : TernaryBand P m M) {a b : ℕ}
    (hn : BandNeighbors P a b) (he : a%2 ≠ b%2) :
    3*a+1 = 2*M ∧ b = 2*m := by
  obtain ⟨ha,hb,hab,hno⟩ := hn
  have h₁ := band_parity h ha
  have h₂ := band_parity h hb
  have hu := h.bounds _ (h.next _ ha)
  have hl := h.bounds _ (h.next _ hb)
  obtain ⟨y,hy,ey⟩ := h.prev _ h.right
  obtain ⟨z,hz,ez⟩ := h.prev _ h.left
  have hy' := h.bounds _ hy
  have hz' := h.bounds _ hz
  have h₃ := band_parity h hy
  have h₄ := band_parity h hz
  have hp := h.pos
  have hn₁ : y ≤ a := by
    by_contra! ht
    have := hno y hy ht
    omega
  have hn₂ := hno z hz (by omega)
  omega

end FormalDerivativeCollatz.Coupling
