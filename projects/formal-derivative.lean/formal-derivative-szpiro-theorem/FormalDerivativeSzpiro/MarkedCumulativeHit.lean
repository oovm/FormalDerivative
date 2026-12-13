import FormalDerivativeSzpiro.MarkedPrefixCumulative
import FormalDerivativeSzpiro.MarkedBoxedList

/-! Exceeding the total integral rank budget forces one target and
channel before reduction. No per-node lower quota is required. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K V I A B S : Type*} [Field K] [NumberField K] [Fintype V] [Fintype I]
variable [Nonempty I] [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B] {n d m T : ℕ}

theorem prefix_cumulative_hit (ι : S → V) (hT : 0 < T)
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
      let cost := fun t => H t + jetCharge K (d+m) (E t)
      let net := fun t => J * (T * C₀ + δ * (T * markedHeight (w t)) -
        jetCharge K (d+m) (E t)) - D * L t - minorOverhead K (D+J)
      (∃ t, cost t = 0 ∧ 0 < net t) ∨ D < ∑ t, rankDemand (cost t) (net t)) :
    pointPrefixHit ι d m z u a₀ := by
  rcases point_prefix_fork (d := d) (m := m) ι z u a₀ with ⟨P,hP⟩|hit
  · let f := fun t => lowerLog ((x t : K)^T) ((y t : K)^T)
    have save (t : Fin n) := boxed_saving (hw t) (hb t) hT
    have gain (t : Fin n) :
        T * C₀ + δ * (T * markedHeight (w t)) ≤ -placeSum (f t) := by
      have hj : 0 ≤ joint (w t) := by
        unfold joint
        exact finsum_nonneg fun p => by split <;> first | exact le_refl _ | exact weight_nonneg p
      unfold f
      linarith only [(save t).2,mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) hj]
    obtain ⟨hz',hs⟩ := prefix_cumulative (f := f) hP hE hz hH hL hl hc
      (fun t => (save t).1) hu _ gain
    rcases hpay with ⟨t,he,hpos⟩|ht
    · exact (hpos.not_ge (hz' t he)).elim
    · exact (ht.not_ge hs).elim
  · exact hit

end FormalDerivative.Szpiro.FieldProfile.Line
