import FormalDerivativeSzpiro.MarkedPrefixNecessary
import FormalDerivativeSzpiro.MarkedBoxedList

/-! The strict saving of the very same integral representatives rules
out all prefix solutions when the explicit costs fit in the allowance. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K V I A B S : Type*} [Field K] [NumberField K] [Fintype V] [Fintype I]
variable [Nonempty I] [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B] {n d m T : ℕ}

theorem prefix_marked_hit (ι : S → V) (hn : 0 < n) (hT : 0 < T)
    {δ C₀ : ℝ} {W : Set K} {w : Fin n → K} {x y : Fin n → 𝓞 K}
    (hw : ∀ t, badPoint δ C₀ W (w t)) (hb : ∀ t, boxedPair (w t) (x t) (y t))
    (z : Fin n → V → 𝓞 K) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A)
    {E H L : Fin n → ℝ} (hE : ∀ t, 0 ≤ E t)
    (hz : ∀ t (v : InfinitePlace K) i, v (z t i : K) ≤ Real.exp (E t))
    (hH : ∀ t a b, logHeight ((fun i => (u t a b i : K)) -
      (fun i => (u t a₀ b i : K))) ≤ H t)
    (hL : ∀ t j, j < t → H j + jetCharge K (d+m) (E j) ≤ L t)
    (hl : ∀ t, 0 ≤ L t) (hc : ∀ t, 0 ≤ H t + jetCharge K (d+m) (E t))
    (hu : ∀ t b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i : K) ≤
      Real.exp (lowerLog ((x t : K)^T) ((y t : K)^T) v))
    (hpay :
      let D := Fintype.card (MinorSlots V I (d+m+1))
      let J := Fintype.card (MinorBlock V B (m+1))
      ∀ t, D * L t + (D : ℝ) / n * (H t + jetCharge K (d+m) (E t)) +
        minorOverhead K (D+J) ≤
          J * (T * C₀ + δ * (T * markedHeight (w t)) - jetCharge K (d+m) (E t))) :
    pointPrefixHit ι d m z u a₀ := by
  rcases point_prefix_fork (d := d) (m := m) ι z u a₀ with ⟨P,hP⟩|hit
  · let f := fun t => lowerLog ((x t : K)^T) ((y t : K)^T)
    have save (t : Fin n) := boxed_saving (hw t) (hb t) hT
    obtain ⟨t,ht⟩ := prefix_necessary (f := f) hn hP hE hz hH hL hl hc
      (fun j => (save j).1) hu
    have hj : 0 ≤ joint (w t) := by
      unfold joint
      exact finsum_nonneg fun p => by split <;> first | exact le_refl _ | exact weight_nonneg p
    have hs : T * C₀ + δ * (T * markedHeight (w t)) < -placeSum (f t) := by
      unfold f
      linarith only [(save t).2,mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) hj]
    have : Nonempty ↥(pointIndices V (m+1)) :=
      ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
    have hp : (0 : ℝ) < Fintype.card (MinorBlock V B (m+1)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact ((mul_lt_mul_of_pos_left (sub_lt_sub_right hs (jetCharge K (d+m) (E t))) hp).not_ge
      (ht.trans (hpay t))).elim
  · exact hit

end FormalDerivative.Szpiro.FieldProfile.Line
