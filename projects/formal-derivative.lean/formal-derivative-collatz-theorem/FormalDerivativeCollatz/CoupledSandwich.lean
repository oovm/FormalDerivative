import FormalDerivativeCollatz.CoupledOctaveSigned
import FormalDerivativeCollatz.FineCenter
import FormalDerivativeCollatz.OddClock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A four-tick comparison keeps the two clock readings as well as the values. -/
theorem sandwich_four {x v : ℕ} (hv : 2*v = 3*x+1) :
    shortcut^[4] (8*x) = v ∧ shortcut^[4] (8*x+2) = v ∧
    shortcut^[4] (8*x+1) + 1 = 9*v ∧
    oddSteps 4 (8*x) = 1 ∧ oddSteps 4 (8*x+2) = 1 ∧
    oddSteps 4 (8*x+1) = 3 := by
  have h : x%2 = 1 := by omega
  have step (n : ℕ) (he : n%2 = 0) : shortcut n = n/2 := by simp [shortcut,he]
  have odd (n : ℕ) (ho : n%2 = 1) : shortcut n = (3*n+1)/2 := by simp [shortcut,ho]
  have a : shortcut (8*x) = 4*x := by rw [step _ (by omega)]; omega
  have b : shortcut (4*x) = 2*x := by rw [step _ (by omega)]; omega
  have c : shortcut (2*x) = x := by rw [step _ (by omega)]; omega
  have d : shortcut x = v := by rw [odd _ h]; omega
  have e : shortcut (8*x+2) = 4*x+1 := by rw [step _ (by omega)]; omega
  have f : shortcut (4*x+1) = 4*v := by rw [odd _ (by omega)]; omega
  have g : shortcut (4*v) = 2*v := by rw [step _ (by omega)]; omega
  have i : shortcut (2*v) = v := by rw [step _ (by omega)]; omega
  have j : shortcut (8*x+1) = 12*x+2 := by rw [odd _ (by omega)]; omega
  have k : shortcut (12*x+2) = 6*x+1 := by rw [step _ (by omega)]; omega
  have l : shortcut (6*x+1) = 9*x+2 := by rw [odd _ (by omega)]; omega
  have m : shortcut (9*x+2)+1 = 9*v := by rw [odd _ (by omega)]; omega
  have h₄ (n : ℕ) : shortcut^[4] n = shortcut (shortcut (shortcut (shortcut n))) := rfl
  have hₒ (n : ℕ) : oddSteps 4 n = 0 + n%2 + shortcut n%2 +
      shortcut (shortcut n)%2 + shortcut (shortcut (shortcut n))%2 := rfl
  simp only [h₄,hₒ,a,b,c,d,e,f,g,i,j,k,l,m,true_and]
  exact ⟨by omega,by omega,by omega⟩

theorem hits_shortcut (n j : ℕ) : HitsOne n ↔ HitsOne (shortcut^[j] n) := by
  rw [← (shortcut_ordinary_counts n j).1]
  exact hitsOne_iff_iterate _ _

theorem sandwich_hits {x v : ℕ} (hv : 2*v = 3*x+1) :
    (HitsOne x ↔ HitsOne v) ∧ (HitsOne (8*x+1) ↔ HitsOne (9*v-1)) := by
  have hs := sandwich_four hv
  constructor
  · rw [← hs.1,← hits_shortcut,show 8*x = 2*(2*(2*x)) by omega,
      hitsOne_double,hitsOne_double,hitsOne_double]
  · rw [hits_shortcut (8*x+1) 4,show shortcut^[4] (8*x+1) = 9*v-1 by
      have := hs.2.2.1; omega]

theorem collatz_iff_nine_pred : IntegerCollatz ↔
    ∀ v : ℕ, v%3 = 2 → HitsOne v → HitsOne (9*v-1) := by
  constructor
  · exact fun h v hv _ => h _ (by omega)
  rw [collatz_iff_octave]
  intro h x hx ha
  have hv : 2*((3*x+1)/2) = 3*x+1 := by omega
  obtain ⟨hl,hc⟩ := sandwich_hits hv
  exact hc.mpr (h _ (by omega) (hl.mp ha))

end FormalDerivativeCollatz.Coupling
