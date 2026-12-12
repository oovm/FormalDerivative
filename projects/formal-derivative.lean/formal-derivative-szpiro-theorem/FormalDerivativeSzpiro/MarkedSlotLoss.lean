import FormalDerivativeSzpiro.MarkedSlotPair

/-! If the curve has a small degree budget, a successful certificate
must spend a definite amount of its translated weight in higher slots. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField

variable {K I : Type*} [Field K] [NumberField K] {n d m : ℕ} {z x y : Fin n → 𝓞 K}

theorem slot_loss_forced (hn : 2 ≤ n) (hd : 2*d ≤ n*m)
    (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : Function.Injective (fun j => (y j : K)/(x j : K))) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
      Function.Injective (f ∘ z) →
      ∀ (c : Fin n → I → WittVector p (ZMod p)) (b : I → (ZMod p)[X]),
      (∀ j i, eval (f (z j)) (b i) = (c j i).coeff 0) →
      ∀ (w : I × ℕ → ℕ), (∀ i, (b i).natDegree ≤ w (i,0)) → (∀ i k, p^(k+1) ≤ w (i,k+1)) →
      ∀ (P Q : MvPolynomial (I × ℕ) (ZMod p)) (t : Fin n) (s D R L : ℕ),
      D < (d+1)*p^s → slotCap w D P → slotCap w D Q →
      slotTests c (f ∘ x) (f ∘ y) P Q t (slotHigh (fun i => p^i.2) R) →
      slotTests c (f ∘ x) (f ∘ y) P Q t (slotLossCap (fun i => p^i.2) R L) →
      R+1 < L + (m+1)*p^s := by
  obtain ⟨N,hN⟩ := dense_jet_cutoff hn hd hz hx hr
  refine ⟨max N n,?_⟩
  intro p hp f hbig hzi c b hb w hw0 hw P Q t s D R L hD hP hQ hjet hl
  obtain ⟨a,ha,ha0,ha'⟩ := slot_interpolate (c := c) (b := b) hzi
    (by omega) hb
  have hw' (i : I × ℕ) : ((a i.1).coeff i.2).natDegree ≤ w i := by
    rcases i with ⟨i,_|k⟩
    · change ((a i).coeff 0).natDegree ≤ w (i,0)
      rw [ha0]
      exact hw0 i
    · exact (ha' i k).trans (hw i k)
  by_contra! hm
  apply hN p f ((le_max_left _ _).trans_lt hbig) t s D hD
  exact slot_pair_restrict (z := z) ha hw' hP hQ hjet hl hm

end FormalDerivative.Szpiro.FieldProfile.Line
