import FormalDerivativeCollatz.CoupledBridges

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

/-- A directed change from P to its complement must cross one of six odd edges. -/
theorem outward_six (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) (hf : Outward P x) :
    Outward P (4*x+1) ∨ Outward P (12*x+3) ∨ Outward P (8*x+1) ∨
    Outward P (24*x+3) ∨ Outward P (72*x+9) ∨ Outward P (64*x+7) := by
  have h₁ := (affine_lift hp hx).mp hf.1
  by_cases a : P (3*(4*x+1))
  · have h₂ : P (12*x+3) := by rwa [show 12*x+3 = 3*(4*x+1) by omega]
    by_cases b : P (3*(12*x+3))
    · rw [show 3*(12*x+3) = 9*(4*x+1) by omega] at b
      have h₃ := (first_bridge hp hx).mp b
      by_cases c : P (3*(8*x+1))
      · have h₄ : P (24*x+3) := by rwa [show 24*x+3 = 3*(8*x+1) by omega]
        by_cases d : P (3*(24*x+3))
        · have h₅ : P (72*x+9) := by rwa [show 72*x+9 = 3*(24*x+3) by omega]
          by_cases e : P (3*(72*x+9))
          · rw [show 3*(72*x+9) = 27*(8*x+1) by omega] at e
            exact .inr (.inr (.inr (.inr (.inr ⟨(second_bridge hp hx).mp e,
              fun t => hf.2 ((last_bridge hp hx).mp t)⟩))))
          · exact .inr (.inr (.inr (.inr (.inl ⟨h₅,e⟩))))
        · exact .inr (.inr (.inr (.inl ⟨h₄,d⟩)))
      · exact .inr (.inr (.inl ⟨h₃,c⟩))
    · exact .inr (.inl ⟨h₂,b⟩)
  · exact .inl ⟨h₁,a⟩

def RecurrentClass (x : ℕ) : Prop := x%4 = 1 ∨ x%6 = 3 ∨ x%8 = 7

theorem larger_outward (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) (hf : Outward P x) :
    ∃ y : ℕ, 4*x < y ∧ y ≤ 81*x ∧ y%2 = 1 ∧ RecurrentClass y ∧ Outward P y := by
  rcases outward_six hp hx hf with h|h|h|h|h|h <;>
    exact ⟨_,by omega,by omega,by omega,by unfold RecurrentClass; omega,h⟩

theorem crossing_outward (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) (hf : Outward P x)
    {N : ℕ} (hN : x ≤ N) :
    ∃ y : ℕ, N < y ∧ y ≤ 81*N ∧ y%2 = 1 ∧ RecurrentClass y ∧ Outward P y := by
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨y,hy,hb,ho,hc,hw⟩ := larger_outward hp hx hf
    exact ⟨y,by omega,hb,ho,hc,hw⟩
  | succ N _ ih =>
    obtain ⟨y,hy,hb,ho,hc,hw⟩ := ih
    by_cases he : y = N+1
    · obtain ⟨z,hz,hb',ho',hc',hw'⟩ := larger_outward hp ho hw
      exact ⟨z,by omega,by omega,ho',hc',hw'⟩
    · exact ⟨y,by omega,by omega,ho,hc,hw⟩

theorem collatz_iff_empty_bands :
    IntegerCollatz ↔ ∀ M : ℕ, ∃ N ≥ M, ∀ x : ℕ, N < x → x ≤ 81*N →
      x%2 = 1 → RecurrentClass x → HitsOne x → HitsOne (3*x) := by
  constructor
  · intro h M
    exact ⟨M,le_rfl,fun x hx _ _ _ _ => h _ (by omega)⟩
  · intro h
    by_contra hf
    obtain ⟨x,hx,hw⟩ := triple_witness hf
    obtain ⟨N,hN,he⟩ := h x
    obtain ⟨y,hy,hb,ho,hc,ha,hn⟩ := crossing_outward hit_invariant
      (show x%2 = 1 by unfold TripleGate at hx; omega) hw hN
    exact hn (he y hy hb ho hc ha)

end FormalDerivativeCollatz.Coupling
