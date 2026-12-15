import FormalDerivativeCollatz.CoupledRelayScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X R n : ℕ} {u : ℕ → ℕ}

theorem RelayGrid.initial (h : RelayGrid X R n u) {x t : ℕ}
    (hx : X ≤ x) (ht : t ≤ 7*R) : GridWindow R x t := by
  refine ⟨?_,Or.inr ?_⟩
  · intro j hj
    have ha : 2^j * 32^(1024*R) ≤ x :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (hj.le.trans ht))).trans (h.floor.trans hx)
    have hb := Nat.le_mul_of_pos_left x (by positivity : 0 < 3^oddSteps j x)
    exact Nat.le_of_mul_le_mul_left (ha.trans (hb.trans (side_envelope x j))) (by positivity)
  · have he : 5088*R < 2^(5088*R) := Nat.lt_pow_self (by decide)
    omega

theorem RelayGrid.same_cut (h : RelayGrid X R n u) {q x y l m : ℕ}
    (hq : q ≤ R) (hx : x = u q ∨ x = u q+1) (hy : y = u q ∨ y = u q+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (hd : l-m+(m-l) ≤ 7*R)
    (he : shortcut^[l] x = shortcut^[m] y) : x = y ∧ l = m := by
  have hc := h.cuts q hq
  have ht := (grid_clocks h.positive h.center hq hq hc hc hx hy hl hm hd he).1
  have hi : HitsOne x ↔ HitsOne y := by rw [hits_shortcut x l,hits_shortcut y m,he]
  refine ⟨?_,by omega⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact (hc.miss (hi.mpr hc.hit)).elim
  · exact (hc.miss (hi.mp hc.hit)).elim
  · rfl

theorem RelayGrid.spaced (h : RelayGrid X R n u) {d i j x y l m : ℕ}
    (hi : d*i ≤ R) (hj : d*j ≤ R) (hD : d ≤ R)
    (hx : x = u (d*i) ∨ x = u (d*i)+1) (hy : y = u (d*j) ∨ y = u (d*j)+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (hd : l-m+(m-l) < d)
    (he : shortcut^[l] x = shortcut^[m] y) : i = j ∧ x = y ∧ l = m := by
  rcases lt_trichotomy i j with hlt|rfl|hlt
  · have hs := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ] at hs
    exact (grid_separation h.positive h.center hi hj (h.cuts _ hi) (h.cuts _ hj)
      hx hy hl hm (by omega) he).elim
  · exact ⟨rfl,h.same_cut hi hx hy hl hm (by omega) he⟩
  · have hs := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ] at hs
    exact (grid_separation h.positive h.center hj hi (h.cuts _ hj) (h.cuts _ hi)
      hy hx hm hl (by omega) he.symm).elim

/-- All pairs are chosen at once, before the two observation times. -/
theorem failure_separated_family (hf : ¬IntegerCollatz) :
    ∀ᶠ X : ℕ in atTop, let R := gridOrder X; let d := Nat.sqrt R
      ∃ v : ℕ → ℕ,
        (∀ i ≤ d, X < v i ∧ v i+1 ≤ 4000000*X ∧ ¬HitsOne (v i) ∧ HitsOne (v i+1) ∧
          ∀ x, x = v i ∨ x = v i+1 → ∀ t ≤ 7*R, GridWindow R x t) ∧
        (∀ i ≤ d, ∀ j ≤ d, ∀ x y l m : ℕ,
          (x = v i ∨ x = v i+1) → (y = v j ∨ y = v j+1) →
          GridWindow R x l → GridWindow R y m → l-m+(m-l) < d →
          shortcut^[l] x = shortcut^[m] y → i = j ∧ x = y ∧ l = m) := by
  filter_upwards [failure_grids hf] with X hX
  obtain ⟨n,u,h⟩ := hX
  let d := Nat.sqrt (gridOrder X)
  have hs (i : ℕ) (hi : i ≤ d) : d*i ≤ gridOrder X :=
    (Nat.mul_le_mul_left d hi).trans (Nat.sqrt_le _)
  refine ⟨fun i => u (d*i),?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := h.size _ (hs i hi)
    have hc := h.cuts _ (hs i hi)
    exact ⟨ha,hb,hc.miss,hc.hit,fun x hx t ht => h.initial (by dsimp at hx; omega) ht⟩
  · intro i hi j hj x y l m hx hy hl hm hd he
    exact h.spaced (hs i hi) (hs j hj) (Nat.sqrt_le_self _) hx hy hl hm hd he

end FormalDerivativeCollatz.Coupling
