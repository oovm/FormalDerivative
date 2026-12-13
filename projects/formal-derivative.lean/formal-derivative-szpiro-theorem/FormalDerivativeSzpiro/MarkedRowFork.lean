import FormalDerivativeSzpiro.MarkedRowBatch
import FormalDerivativeSzpiro.MarkedCenterBlock

/-! The arithmetic and the positive-characteristic alternatives use
one fixed batch, one chosen output column and the same target. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I] [Fintype A]
variable {n : ℕ}

theorem row_price_or_hit (S : Type*) (d m : ℕ) (hm : 0 < m) {z : Fin n → 𝓞 K}
    (hz : Function.Injective z) (u : Fin n → A → I → 𝓞 K) (a₀ : A) (t : Fin n)
    (g : Fin n → AbsoluteValue K ℝ → ℝ) (hg : ∀ j, finiteTerms (g j))
    (hu : ∀ j v, ∃ a, ∀ i, v (u j a i : K) ≤ Real.exp (g j v)) :
    (∃ P : I → K[X], (∀ i, (P i).natDegree ≤ d) ∧
      (∀ j a, (X-C (z j : K))^m ∣ ∑ i, ((u j a i : K) - (u j a₀ i : K)) • P i) ∧
      (∑ i, (u t a₀ i : K) * eval (z t : K) (P i)) = 1 ∧
      ∀ j, (∑ i, (u j a₀ i : K) * eval (z j : K) (P i)) ≠ 0 →
        -placeSum (g j) ≤ logHeight (rowCoeffs d P) + d * logHeight₁ (z j : K) +
          (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1))) ∨
    (∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
      ∀ (c : Fin n → S → WittVector p (ZMod p)) (b : S → (ZMod p)[X]),
      (∀ j i, eval (f (z j)) (b i) = (c j i).coeff 0) →
      ∀ (w : S × ℕ → ℕ), (∀ i, (b i).natDegree ≤ w (i,0)) → (∀ i k, p^(k+1) ≤ w (i,k+1)) →
      ∀ (G : I → MvPolynomial (S × ℕ) (ZMod p)) (s D R L : ℕ),
      D < (d+1)*p^s → L + m*p^s ≤ R+1 → (∀ i, slotCap w D (G i)) →
      (∀ j a, slotHigh (fun i => p^i.2) R
        (slotShift (c j) (centerForm f G (fun i => u j a i - u j a₀ i)))) →
      slotHigh (fun i => p^i.2) 0 (slotShift (c t) (centerForm f G (u t a₀) - 1)) →
      ∃ j a, a ≠ a₀ ∧ centerHit f G (fun i => u j a i - u j a₀ i) (c j) R L) := by
  let v (ja : Fin n × A) (i : I) := u ja.1 ja.2 i - u ja.1 a₀ i
  by_cases h : centerRow (algebraMap (𝓞 K) K) d m (z ∘ Prod.fst) v (z t) (u t a₀)
  · exact Or.inl (row_batch_price hm z u a₀ t g hg hu h)
  right
  obtain ⟨N,hN⟩ := center_block S Prod.fst t hz h
  refine ⟨N,?_⟩
  intro p hp f hbig c b hb w h0 hw G s D R L hD hL hG hh ht
  obtain ⟨⟨j,a⟩,ha⟩ := hN p f hbig c b hb w h0 hw G s D R L hD hL hG
    (fun ja => hh ja.1 ja.2) ht
  refine ⟨j,a,?_,ha⟩
  intro he
  subst a
  obtain ⟨_,_,hne,_⟩ := ha
  exact hne (by simp [v])

end FormalDerivative.Szpiro.FieldProfile.Line
