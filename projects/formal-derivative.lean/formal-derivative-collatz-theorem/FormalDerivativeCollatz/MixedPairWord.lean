import FormalDerivativeCollatz.PairReconstruction

/-! Start the pairing one odd step before the first rebound. The zero
bits mark block boundaries. Between two such boundaries the word is
either 2,1 or 2,2,1,1. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

def MixedWord (a : ℕ → ℕ) : Prop :=
  ∃ t : ℕ → ℕ, t 0 = 0 ∧ ∀ j,
    (t (j+1) = t j+1 ∧ a (2*t j+1) = 2 ∧ a (2*t j+2) = 1) ∨
    (t (j+1) = t j+2 ∧ a (2*t j+1) = 2 ∧ a (2*t j+2) = 2 ∧
      a (2*t j+3) = 1 ∧ a (2*t j+4) = 1)

theorem mixed_word_of_pairs {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (h0 : a 0 = 1)
    (hp : ∀ j, a (2*j) + a (2*j+1) = 3)
    (hd : ∀ j, a (2*j) + a (2*(j+1)) ≤ 3) : MixedWord a := by
  let t : ℕ → ℕ := Nat.rec 0 (fun _ k => k + a (2*(k+1)))
  have hs (j : ℕ) : t (j+1) = t j + a (2*(t j+1)) := rfl
  have he (j : ℕ) : a (2*t j) = 1 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      have := hd (t j)
      have := ha (2*(t j+1))
      rcases (show a (2*(t j+1)) = 1 ∨ a (2*(t j+1)) = 2 by omega) with h|h
      · rw [hs,h]; exact h
      rw [hs,h]
      have hh := hd (t j+1)
      rw [show t j+1+1 = t j+2 by omega] at hh
      have := ha (2*(t j+2))
      omega
  refine ⟨t,rfl,fun j => ?_⟩
  have hh := he j
  have hf := hs j
  have hx := hp (t j)
  have hy := hp (t j+1)
  have hz := he (j+1)
  have hv := hd (t j)
  have hw := ha (2*(t j+1))
  rw [show 2*(t j+1) = 2*t j+2 by omega] at hf hy hv hw
  rw [show 2*t j+2+1 = 2*t j+3 by omega] at hy
  rcases (show a (2*t j+2) = 1 ∨ a (2*t j+2) = 2 by omega) with h|h
  · exact Or.inl (by omega)
  rw [show 2*t (j+1) = 2*t j+4 by omega] at hz
  exact Or.inr (by omega)

theorem MixedWord.pairs {a : ℕ → ℕ} (hw : MixedWord a) (h0 : a 0 = 1) :
    (∀ j, a (2*j) + a (2*j+1) = 3) ∧ (∀ j, a (2*j) + a (2*(j+1)) ≤ 3) := by
  obtain ⟨t,ht,hs⟩ := hw
  have hm (i : ℕ) : i ≤ t i := by
    induction i with
    | zero => omega
    | succ i ih => have := hs i; omega
  have he (i : ℕ) : a (2*t i) = 1 := by
    cases i with
    | zero => rw [ht]; exact h0
    | succ i =>
      rcases hs i with h|h
      · rw [show 2*t (i+1) = 2*t i+2 by omega]; exact h.2.2
      rw [show 2*t (i+1) = 2*t i+4 by omega]; exact h.2.2.2.2
  have aux (j : ℕ) : a (2*j) + a (2*j+1) = 3 ∧ a (2*j) + a (2*(j+1)) ≤ 3 := by
    have hex : ∃ i, j < t (i+1) := ⟨j,hm (j+1)⟩
    let i := Nat.find hex
    have hu : j < t (i+1) := Nat.find_spec hex
    have hl : t i ≤ j := by
      by_cases hi : i = 0
      · rw [hi,ht]; omega
      have hh := Nat.find_min hex (show i-1 < i by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
      omega
    have ht' := he i
    rcases hs i with h|h
    · rw [show j = t i by omega,show 2*(t i+1) = 2*t i+2 by omega]
      omega
    rcases (show j = t i ∨ j = t i+1 by omega) with hv|hv
    · rw [hv,show 2*(t i+1) = 2*t i+2 by omega]; omega
    rw [hv,show 2*(t i+1) = 2*t i+2 by omega,show 2*(t i+1+1) = 2*t i+4 by omega,
      show 2*t i+2+1 = 2*t i+3 by omega]
    omega
  exact ⟨fun j => (aux j).1,fun j => (aux j).2⟩

end FormalDerivativeCollatz
