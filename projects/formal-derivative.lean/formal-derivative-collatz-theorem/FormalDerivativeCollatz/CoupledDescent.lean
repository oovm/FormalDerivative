import FormalDerivativeCollatz.CoupledTriples

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

theorem color_double (hp : OrbitInvariant P) (n : ℕ) : P (2*n) ↔ P n :=
  orbitBit_eq_iff.mp (hp.double_bit n)

theorem color_odd (hp : OrbitInvariant P) {n : ℕ} (ho : n%2 = 1) :
    P n ↔ P (3*n+1) := by
  simpa [ordinary,ho] using (hp n).symm

/-- Both odd inputs have a genuine common iterate. No scaling hypothesis. -/
theorem times_three_successor (hp : OrbitInvariant P) (q : ℕ) :
    P (4*q+3) ↔ P (3*(2*(4*q+3)+1)) := by
  calc
    P (4*q+3) ↔ P (3*(4*q+3)+1) := color_odd hp (by omega)
    _ ↔ P (6*q+5) := by
      rw [show 3*(4*q+3)+1 = 2*(6*q+5) by omega,color_double hp]
    _ ↔ P (18*q+16) := by
      rw [color_odd hp (show (6*q+5)%2 = 1 by omega)]
      rw [show 3*(6*q+5)+1 = 18*q+16 by omega]
    _ ↔ P (3*(2*(4*q+3)+1)) := by
      rw [color_odd hp (show (3*(2*(4*q+3)+1))%2 = 1 by omega),
        show 3*(3*(2*(4*q+3)+1))+1 = 2*(2*(18*q+16)) by omega,
        color_double hp,color_double hp]

theorem seven_mod_twelve (hp : OrbitInvariant P) (q : ℕ) :
    P (12*q+7) ↔ P (3*(3*(8*q+5))) := by
  have h := times_three_successor hp (3*q+1)
  rw [show 4*(3*q+1)+3 = 12*q+7 by omega,
    show 3*(2*(12*q+7)+1) = 3*(3*(8*q+5)) by omega] at h
  exact h

/-- All non-descending branches can be read at a multiple of a smaller odd input. -/
theorem triple_descent (hp : OrbitInvariant P) (n : ℕ) (hn : 1 < n) :
    (∃ m, 0 < m ∧ m < n ∧ (P n ↔ P m)) ∨
    (∃ q, n = 12*q+3 ∧ (P n ↔ P (3*(4*q+1)))) ∨
    (∃ q, n = 12*q+7 ∧ (P n ↔ P (3*(3*(8*q+5))))) := by
  by_cases he : n%2 = 0
  · left
    refine ⟨n/2,by omega,by omega,?_⟩
    simpa [ordinary,he] using (hp n).symm
  by_cases ho : n%4 = 1
  · left
    refine ⟨(3*n+1)/4,by omega,by omega,?_⟩
    have h := color_odd hp (show n%2 = 1 by omega)
    rw [show 3*n+1 = 2*(2*((3*n+1)/4)) by omega,color_double hp,color_double hp] at h
    exact h
  by_cases ht : n%3 = 2
  · left
    refine ⟨2*(n/3)+1,by omega,by omega,?_⟩
    have h : P (2*(n/3)+1) ↔ P (3*(n/3)+2) := orbitBit_eq_iff.mp (hp.odd_bit _)
    exact (show P n ↔ P (3*(n/3)+2) by rw [show 3*(n/3)+2 = n by omega]).trans h.symm
  by_cases h3 : n%3 = 0
  · exact Or.inr (Or.inl ⟨n/12,by omega,by rw [show 3*(4*(n/12)+1) = n by omega]⟩)
  · have hx : n = 12*(n/12)+7 := by omega
    exact Or.inr (Or.inr ⟨n/12,hx,(iff_of_eq (congrArg P hx)).trans (seven_mod_twelve hp _)⟩)

end FormalDerivativeCollatz.Coupling
