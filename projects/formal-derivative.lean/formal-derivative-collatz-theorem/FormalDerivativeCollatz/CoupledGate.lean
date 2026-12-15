import FormalDerivativeCollatz.CoupledDescent

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

def TripleGate (x : ℕ) : Prop := x%4 = 1 ∨ x%24 = 15

def Outward (P : ℕ → Prop) (x : ℕ) : Prop := P x ∧ ¬ P (3*x)

theorem gate_descent (hp : OrbitInvariant P) (h1 : P 1)
    (hg : ∀ x, TripleGate x → P x → P (3*x)) (n : ℕ) (hn : 0 < n) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · exact he.symm ▸ h1
    rcases triple_descent hp n (by omega) with ⟨m,hm,hlt,h⟩|⟨q,hq,h⟩|⟨q,hq,h⟩
    · exact h.mpr (ih m hlt hm)
    · exact h.mpr (hg _ (Or.inl (by omega)) (ih (4*q+1) (by omega) (by omega)))
    · refine h.mpr (hg _ (Or.inr (by omega)) ?_)
      exact hg _ (Or.inl (by omega)) (ih (8*q+5) (by omega) (by omega))

theorem constant_of_triples (hp : OrbitInvariant P)
    (hg : ∀ x, TripleGate x → (P (3*x) ↔ P x)) (n : ℕ) (hn : 0 < n) : P n ↔ P 1 := by
  constructor
  · intro h
    by_contra h1
    exact gate_descent (P := fun x => ¬ P x) (fun x => not_congr (hp x)) h1
      (fun x hx => (not_congr (hg x hx)).mpr) n hn h
  · exact fun h1 => gate_descent hp h1 (fun x hx => (hg x hx).mpr) n hn

theorem hit_invariant : OrbitInvariant HitsOne :=
  fun n => (hitsOne_iff_iterate n 1).symm

theorem collatz_iff_gate :
    IntegerCollatz ↔ ∀ x, TripleGate x → HitsOne x → HitsOne (3*x) := by
  constructor
  · intro h x hx _
    unfold TripleGate at hx
    exact h _ (by omega)
  · intro h n hn
    exact gate_descent hit_invariant ⟨0,rfl⟩ h n hn

theorem triple_witness (hf : ¬IntegerCollatz) :
    ∃ x, TripleGate x ∧ Outward HitsOne x := by
  rw [collatz_iff_gate] at hf
  push Not at hf
  obtain ⟨x,hx,hy,hz⟩ := hf
  exact ⟨x,hx,hy,hz⟩

theorem permanent_obstruction (hf : ¬IntegerCollatz) :
    ∃ x, TripleGate x ∧ Outward HitsOne x ∧ ∀ j l : ℕ,
    (l:ℝ) ≤ dissent HitsOne (4*(2^j*x)) (4*l) + dissent HitsOne (3*(2^j*x)) (3*l) := by
  obtain ⟨x,hx,hy,hz⟩ := triple_witness hf
  exact ⟨x,hx,⟨hy,hz⟩,triple_dissent hit_invariant (fun he => hz (he.mp hy))⟩

end FormalDerivativeCollatz.Coupling
