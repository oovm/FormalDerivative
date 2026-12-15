import FormalDerivativeCollatz.CoupledOctaveRoutes

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

def leg (x y : ℕ) : Prop :=
  y = x ∨ y = 8*x+1 ∨ y = 24*x+3 ∨ y = 512*x+65 ∨ 3*y = 16*x+1

def relay (x y : ℕ) : Prop :=
  leg x y ∨ leg (64*x+7) y ∨ y = 4096*x+455 ∨ 3*y = 16*(4096*x+455)+1

theorem octave_step (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) (hw : Outward P x) :
    (∃ y, leg x y ∧ Octave P y) ∨ Outward P (64*x+7) := by
  by_cases h : P (8*x+1)
  · obtain ⟨t,he⟩ : ∃ t, x = 2*t+1 := ⟨x/2,by omega⟩
    by_cases ha : P (3*(8*x+1))
    · by_cases hb : P (9*(8*x+1))
      · by_cases hc : P (27*(8*x+1))
        · exact .inr ⟨(second_bridge hp hx).mp hc,fun h' => hw.2 ((last_bridge hp hx).mp h')⟩
        · have hd : Outward P (144*t+81) := by
            rw [show 144*t+81 = 9*(8*x+1) by omega]
            exact ⟨hb,by rwa [show 3*(9*(8*x+1)) = 27*(8*x+1) by omega]⟩
          exact .inl ⟨_,by unfold leg; omega,octave_route_144 hp t hd⟩
      · have hd : Outward P (8*(6*t+3)+3) := by
          rw [show 8*(6*t+3)+3 = 3*(8*x+1) by omega]
          exact ⟨ha,by rwa [show 3*(3*(8*x+1)) = 9*(8*x+1) by omega]⟩
        exact .inl ⟨_,by unfold leg; omega,octave_route_8 hp (6*t+3) hd⟩
    · have hd : Outward P (16*t+9) := by
        rw [show 16*t+9 = 8*x+1 by omega]
        exact ⟨h,ha⟩
      exact .inl ⟨_,by unfold leg; omega,octave_route_16 hp t hd⟩
  · exact .inl ⟨x,.inl rfl,hw.1,h⟩

theorem octave_terminal (hp : OrbitInvariant P) {x : ℕ} (hx : x%6 = 5)
    (hw : Outward P x) : ∃ y, (y = x ∨ 3*y = 16*x+1) ∧ Octave P y := by
  obtain ⟨t,rfl⟩ : ∃ t, x = 6*t+5 := ⟨x/6,by omega⟩
  rcases octave_route_6 hp t hw with h|h <;> exact ⟨_,by omega,h⟩

/-- The only continuing index is 64x+7, which adds one modulo three. -/
theorem outward_to_octave (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1)
    (hw : Outward P x) : ∃ y, relay x y ∧ Octave P y := by
  by_cases hm : x%3 = 2
  · obtain ⟨y,hy,hh⟩ := octave_terminal hp (by omega : x%6 = 5) hw
    exact ⟨y,.inl (by unfold leg; omega),hh⟩
  rcases octave_step hp hx hw with ⟨y,hy,hh⟩|h
  · exact ⟨y,.inl hy,hh⟩
  by_cases hn : x%3 = 1
  · obtain ⟨y,hy,hh⟩ := octave_terminal hp (by omega : (64*x+7)%6 = 5) h
    exact ⟨y,.inr (.inl (by unfold leg; omega)),hh⟩
  rcases octave_step hp (by omega : (64*x+7)%2 = 1) h with ⟨y,hy,hh⟩|h'
  · exact ⟨y,.inr (.inl hy),hh⟩
  rw [show 64*(64*x+7)+7 = 4096*x+455 by omega] at h'
  obtain ⟨y,hy,hh⟩ := octave_terminal hp (by omega : (4096*x+455)%6 = 5) h'
  exact ⟨y,.inr (.inr hy),hh⟩

theorem relay_bounds {x y : ℕ} (hx : x%2 = 1) (h : relay x y) :
    y%2 = 1 ∧ x ≤ y ∧ y ≤ 40000*x := by
  unfold relay leg at h
  omega

theorem collatz_iff_octave : IntegerCollatz ↔
    ∀ x, x%2 = 1 → HitsOne x → HitsOne (8*x+1) := by
  constructor
  · exact fun h x _ _ => h _ (by omega)
  intro h
  by_contra hf
  obtain ⟨x,hx,hw⟩ := triple_witness hf
  have ho : x%2 = 1 := by unfold TripleGate at hx; omega
  obtain ⟨y,hy,ha,hb⟩ := outward_to_octave hit_invariant ho hw
  exact hb (h y (relay_bounds ho hy).1 ha)

theorem collatz_iff_no_nine : IntegerCollatz ↔
    ∀ k, (2*k+1)%16 = 9 → ¬ IsolatedMiss k := by
  constructor
  · exact fun h k _ hm => hm.2.1 (h _ (by omega))
  rw [collatz_iff_octave]
  intro h x hx ha
  by_contra hb
  exact h (4*x) (by omega) ((octave_miss hx).mp ⟨ha,hb⟩)

end FormalDerivativeCollatz.Coupling
