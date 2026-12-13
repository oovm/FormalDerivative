import FormalDerivativeSzpiro.MarkedRowDirection

/-! A common direction forces a price somewhere on the chosen batch.
The target need not itself be one of the tested nodes. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I J A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [Fintype J] [Fintype A] {d m : ℕ} {P : I → K[X]} {z : J → K}

theorem row_direction_price (hP : ∀ i, (P i).natDegree ≤ d)
    (hz : Function.Injective z) (hn : d < Fintype.card J * m)
    (u : J → A → I → K) (a₀ : A) (v : I → K) (t : K)
    (ht : ∑ i, v i * eval t (P i) = 1)
    (hs : ∀ j, ∃ b : A → K, ∀ i, v i = ∑ a, b a * u j a i)
    (hd : ∀ j a, (X-C (z j))^m ∣ ∑ i, (u j a i - u j a₀ i) • P i)
    (f : J → AbsoluteValue K ℝ → ℝ) (hf : ∀ j, finiteTerms (f j))
    (hu : ∀ j (w : AbsoluteValue K ℝ), ∃ a, ∀ i, w (u j a i) ≤ Real.exp (f j w)) :
    ∃ j, ∃ k < m, (∑ i, u j a₀ i * eval (z j) (hasseDeriv k (P i))) ≠ 0 ∧
      -placeSum (f j) ≤ logHeight (rowCoeffs d P) + logHeight (rowTest d k (z j)) +
        (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  obtain ⟨j,a,h⟩ := row_direction_survives hP hz hn u v t ht hs
  exact ⟨j,(row_price_or_vanish hP (z j) (u j) a₀ (hd j) (hf j) (hu j)).resolve_right
    (fun he => h (he a))⟩

theorem row_marked_price (hP : ∀ i, (P i).natDegree ≤ d)
    (hz : Function.Injective z) (hn : d < Fintype.card J * m)
    (u : J → A → I → K) (a₀ : A) (v : I → K) (t : K)
    (ht : ∑ i, v i * eval t (P i) = 1)
    (hs : ∀ j, ∃ b : A → K, ∀ i, v i = ∑ a, b a * u j a i)
    (hd : ∀ j a, (X-C (z j))^m ∣ ∑ i, (u j a i - u j a₀ i) • P i)
    {δ B : ℝ} {S : Set K} {w : J → K} {x y : J → 𝓞 K} {T : ℕ} (hT : 0 < T)
    (hw : ∀ j, badPoint δ B S (w j)) (hb : ∀ j, boxedPair (w j) (x j) (y j))
    (hu : ∀ j (r : AbsoluteValue K ℝ), ∃ a, ∀ i, r (u j a i) ≤
      Real.exp (lowerLog ((x j : K)^T) ((y j : K)^T) r)) :
    ∃ j, ∃ k < m, (∑ i, u j a₀ i * eval (z j) (hasseDeriv k (P i))) ≠ 0 ∧
      T * (joint (w j) + B) + δ * (T * markedHeight (w j)) <
        logHeight (rowCoeffs d P) + logHeight (rowTest d k (z j)) +
          (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  have saving (j : J) := boxed_saving (hw j) (hb j) hT
  obtain ⟨j,k,hk,he,hprice⟩ := row_direction_price hP hz hn u a₀ v t ht hs hd
    (fun j => lowerLog ((x j : K)^T) ((y j : K)^T)) (fun j => (saving j).1) hu
  exact ⟨j,k,hk,he,lt_of_lt_of_le (by linarith only [(saving j).2]) hprice⟩

end FormalDerivative.Szpiro.FieldProfile.Line
