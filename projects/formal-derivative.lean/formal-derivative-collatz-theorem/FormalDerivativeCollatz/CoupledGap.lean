import FormalDerivativeCollatz.GapInduction

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Two affine rows y = 3^d x + e. The two children are indexed by
the parity of the row with smaller slope. Swap rows only at d = 0. -/

abbrev Gap := ℕ × ℤ

def left (s : Gap) : Gap :=
  if s.2 % 2 = 0 then (s.1,s.2/2) else (s.1+1,(3*s.2+1)/2)

def right (s : Gap) : Gap :=
  if s.2 % 2 = 0 then (s.1,(3*s.2 + 1 - 3^s.1)/2)
  else match s.1 with
  | 0 => (1,(1-3*s.2)/2)
  | d+1 => (d,(s.2-3^d)/2)

def Closed (P : Gap → Prop) : Prop :=
  ∀ s, P s → P (left s) ∧ P (right s)

private theorem clear_even {P : Gap → Prop} (h : Closed P) (d : ℕ) (e : ℤ)
    (he : e ≠ 0) (hp : P (d,e)) :
    ∃ f : ℤ, f.natAbs ≤ e.natAbs ∧ f%2 = 1 ∧ P (d,f) := by
  induction hn : e.natAbs using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases h₁ : e%2 = 1
    · exact ⟨e,hn.le,h₁,hp⟩
    have hh : P (d,e/2) := by
      simpa [left,show e%2 = 0 by omega] using (h _ hp).1
    obtain ⟨f,hf,ho,hp'⟩ := ih (e/2).natAbs (by omega) (e/2) (by omega) hh rfl
    exact ⟨f,by omega,ho,hp'⟩

private theorem reduce_level {P : Gap → Prop} (h : Closed P) (d : ℕ) (e : ℤ)
    (hp : P (d+1,e)) : ∃ f : ℤ, P (d,f) := by
  have h₁ : ∃ z : ℤ, z ≠ 0 ∧ P (d+1,z) := by
    by_cases he : e = 0
    · subst e
      have hh : (1 - (3:ℤ)^(d+1))/2 ≠ 0 := by
        have : 1 < (3:ℤ)^(d+1) := one_lt_pow₀ (by decide) (by omega)
        omega
      exact ⟨_,hh,by simpa [right] using (h _ hp).2⟩
    · exact ⟨e,he,hp⟩
  obtain ⟨z,hz,hp'⟩ := h₁
  obtain ⟨f,_,ho,hp''⟩ := clear_even h _ _ hz hp'
  exact ⟨(f-3^d)/2,by simpa [right,ho] using (h _ hp'').2⟩

/-- Every nonempty set stable under both digits contains the merged state. -/
theorem closed_contains_zero {P : Gap → Prop} (h : Closed P)
    {s : Gap} (hs : P s) : P (0,0) := by
  have h₀ : ∃ e : ℤ, P (0,e) := by
    obtain ⟨d,e⟩ := s
    induction d generalizing e with
    | zero => exact ⟨e,hs⟩
    | succ d ih =>
      obtain ⟨f,hf⟩ := reduce_level h d e hs
      exact ih f hf
  obtain ⟨e,he⟩ := h₀
  induction hn : e.natAbs using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hz : e = 0
    · simpa [hz] using he
    obtain ⟨f,hf,ho,hf'⟩ := clear_even h _ _ hz he
    have hstep : ∃ z : ℤ, P (1,z) ∧
        ((f.natAbs = 1 ∧ z = 2) ∨ (1 < f.natAbs ∧ 2*z = 1-3*(f.natAbs:ℤ))) := by
      have hl : P (1,(3*f+1)/2) := by simpa [left,ho] using (h _ hf').1
      have hr : P (1,(1-3*f)/2) := by simpa [right,ho] using (h _ hf').2
      by_cases h1 : f.natAbs = 1
      · rcases show f = 1 ∨ f = -1 by omega with rfl|rfl
        · exact ⟨_,hl,Or.inl ⟨h1,by decide⟩⟩
        · exact ⟨_,hr,Or.inl ⟨h1,by decide⟩⟩
      · by_cases hpos : 0 < f
        · exact ⟨_,hr,Or.inr ⟨by omega,by omega⟩⟩
        · exact ⟨_,hl,Or.inr ⟨by omega,by omega⟩⟩
    obtain ⟨z,hz,hb⟩ := hstep
    rcases hb with ⟨_,rfl⟩|⟨_,hb⟩
    · have ht : P (1,1) := (h _ hz).1
      exact (h _ ht).2
    obtain ⟨g,hg,hgo,hg'⟩ := clear_even h _ _ (by omega : z ≠ 0) hz
    have ht : P (0,(g-1)/2) := by simpa [right,hgo] using (h _ hg').2
    exact ih ((g-1)/2).natAbs (by omega) _ ht rfl

end FormalDerivativeCollatz.Coupling
