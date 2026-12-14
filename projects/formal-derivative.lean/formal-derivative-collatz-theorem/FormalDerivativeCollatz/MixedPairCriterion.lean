import FormalDerivativeCollatz.MixedPairWord
import FormalDerivativeCollatz.SlopeGlide

/-! A mixed tail is read after a genuine incoming step of exponent one.
The entry value is retained on both sides of the equivalence. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

def MixedEntry (y : ℕ) : Prop :=
  ∃ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
    a 0 = 1 ∧ x 1 = y ∧ MixedWord a

private theorem entry_height {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (ha : a 0 = 1) :
    x 1+7 = 3*pairHeight x 0 := by
  have he := h 0
  rw [ha,pow_one] at he
  change 2*x 1 = 3*x 0+1 at he
  have := Nat.odd_iff.mp (ho 0)
  simp only [pairHeight,mul_zero]
  omega

theorem mixed_entry_iff (y : ℕ) :
    MixedEntry y ↔ ∃ u : ℕ → ℕ, DualPair u ∧ pairBit u 0 = 0 ∧ y+7 = 3*u 0 := by
  constructor
  · rintro ⟨x,a,h,ho,ha,rfl,hw⟩
    obtain ⟨hp,hd⟩ := hw.pairs ha
    refine ⟨pairHeight x,(paired_dual_iff h ho hp).mpr hd,?_,entry_height h ho ha⟩
    rw [pairBit,pairHeight_step h ho hp,mul_zero,ha]
    omega
  · rintro ⟨u,hu,hb,hy⟩
    obtain ⟨x,a,h,ho,hp,he,ha⟩ := hu.1.reconstruct (by omega)
    have h0 : a 0 = 1 := by simpa [hb] using ha 0
    have hd := (paired_dual_iff h ho hp).mp (by rw [he]; exact hu)
    have ht := entry_height h ho h0
    rw [he] at ht
    exact ⟨x,a,h,ho,h0,by omega,mixed_word_of_pairs
      (fun i => (shortcut_odd_run (ho i) (h i) (ho _)).1) h0 hp hd⟩

theorem MixedEntry.escape {y : ℕ} (hy : MixedEntry y) : ¬ NoSummableEscape := by
  obtain ⟨x,a,h,ho,ha,_,hw⟩ := hy
  exact fun he => he x a h ho (pair_inverse_summable
    (fun i => (shortcut_odd_run (ho i) (h i) (ho _)).1) (hw.pairs ha).1)

end FormalDerivativeCollatz
