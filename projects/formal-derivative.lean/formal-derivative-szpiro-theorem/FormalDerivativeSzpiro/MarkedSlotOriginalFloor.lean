import FormalDerivativeSzpiro.MarkedSlotOrigin

/-! Put the forced linear cost on the original pair, before choosing
a node for translation. No cap on translated terms is an input. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Polynomial

variable {I K : Type*} [Field K] [NumberField K] {n T : ℕ} {z x y : Fin n → 𝓞 K}

theorem slot_original_floor {C ρ l : ℝ} (hl : 0 ≤ l) (h : slotFloor I z x y C ρ l T) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
      ∀ (c : Fin n → I → WittVector p (ZMod p)) (b : I → (ZMod p)[X]),
      (∀ j i, eval (f (z j)) (b i) = (c j i).coeff 0) →
      ∀ (w : I × ℕ → ℕ), (∀ i, (b i).natDegree ≤ w (i,0)) → (∀ i k, p^(k+1) ≤ w (i,k+1)) →
      ∀ (P Q : MvPolynomial (I × ℕ) (ZMod p)) (t : Fin n) (s D R : ℕ),
      (D:ℝ) ≤ C*T*(p^s : ℕ) → ρ*T*(p^s : ℕ) ≤ (R:ℝ)+1 →
      slotCap w D P → slotCap w D Q →
      slotTests c (fun j => f (x j ^ T)) (fun j => f (y j ^ T)) P Q t
        (slotHigh (fun i => p^i.2) R) →
      ∃ a, (a ∈ P.support ∨ a ∈ Q.support) ∧
        l*T*(p^s : ℕ) < (slotCost (fun i => p^i.2 - 1) a : ℝ) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro p hp f hbig c b hb w hw0 hw P Q t s D R hD hR hP hQ hjet
  let L := ⌊l*T*(p^s : ℕ)⌋₊
  have hL : (L:ℝ) ≤ l*T*(p^s : ℕ) := Nat.floor_le (by positivity)
  have bad : ¬ slotTests c (fun j => f (x j ^ T)) (fun j => f (y j ^ T)) P Q t
      (slotLossCap (fun i => p^i.2) R L) :=
    fun hcap => hL.not_gt (hN p f hbig c b hb w hw0 hw P Q t s D R L hD hR hP hQ hjet hcap)
  obtain ⟨_,_,a,_,_,_,ha,_,_,_,_,he,hcost,_⟩ := slot_test_origin hjet bad
  have hnat : L+1 ≤ slotCost (fun i => p^i.2 - 1) a := he.trans_le hcost
  have hreal : (L:ℝ)+1 ≤ (slotCost (fun i => p^i.2 - 1) a : ℝ) := by exact_mod_cast hnat
  exact ⟨a,ha,lt_of_lt_of_le (Nat.lt_floor_add_one (l*T*(p^s : ℕ))) hreal⟩

end FormalDerivative.Szpiro.FieldProfile.Line
