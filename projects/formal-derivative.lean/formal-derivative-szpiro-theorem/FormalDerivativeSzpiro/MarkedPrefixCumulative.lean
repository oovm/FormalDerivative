import FormalDerivativeSzpiro.MarkedRankDemand

/-! Each prefix solution must buy its rank increments in the same
coefficient space. The costs may vary and separate nodes may contribute zero. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Module Submodule MvPolynomial
open scoped Classical WithZero

variable {K V I A B : Type*} [Field K] [NumberField K] [Finite V] [Fintype I]
    [Nonempty I] [Fintype A] [Fintype B] [DecidableEq B] {n d m : ℕ}

theorem prefix_cumulative {z : Fin n → V → 𝓞 K} {u : Fin n → A → B → I → K} {a₀ : A}
    {P : Fin n → B → I → MvPolynomial V K}
    (hP : pointPrefix d (m+1) (fun j i => (z j i : K)) u a₀ P)
    {E H L : Fin n → ℝ} (hE : ∀ j, 0 ≤ E j)
    (hz : ∀ j (v : InfinitePlace K) i, v (z j i : K) ≤ Real.exp (E j))
    (hH : ∀ j a b, logHeight (u j a b - u j a₀ b) ≤ H j)
    (hL : ∀ t j, j < t → H j + jetCharge K (d+m) (E j) ≤ L t)
    (hl : ∀ t, 0 ≤ L t) (hc : ∀ t, 0 ≤ H t + jetCharge K (d+m) (E t))
    {f : Fin n → AbsoluteValue K ℝ → ℝ} (hf : ∀ t, finiteTerms (f t))
    (hu : ∀ t b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i) ≤ Real.exp (f t v))
    (gain : Fin n → ℝ) (hg : ∀ t, gain t ≤ -placeSum (f t)) :
    let D := Fintype.card (MinorSlots V I (d+m+1))
    let J := Fintype.card (MinorBlock V B (m+1))
    let cost := fun t => H t + jetCharge K (d+m) (E t)
    let net := fun t => J * (gain t - jetCharge K (d+m) (E t)) -
      D * L t - minorOverhead K (D+J)
    (∀ t, cost t = 0 → net t ≤ 0) ∧ (∑ t, rankDemand (cost t) (net t)) ≤ D := by
  intro D J cost net
  let Z := fun j i => (z j i : K)
  let r := prefixRank d (m+1) Z u a₀
  have mono : Monotone r := by
    intro k l h
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro x ⟨t,ht,hx⟩
    exact ⟨t,ht.trans_le h,hx⟩
  have hr (k : ℕ) : r k ≤ D := prefix_rank_bound (d := d) (m := m+1) Z u a₀ k
  have step (t : Fin n) : net t ≤ ((r (t.val+1) - r t.val : ℕ) : ℝ) * cost t := by
    have p := prefix_price hP hE hz hH t (hL t) (hf t) (hu t)
    have head := mul_le_mul_of_nonneg_left (hg t) (Nat.cast_nonneg (α := ℝ) J)
    have old := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr t.val)) (hl t)
    have tail := mul_le_mul_of_nonneg_left
      (minor_log_factorial (Nat.add_le_add_right (hr (t.val+1)) J))
      (Nat.cast_nonneg (α := ℝ) (totalWeight K))
    dsimp only [net,cost,D,J,r,Z,minorOverhead] at *
    linarith only [p,head,old,tail]
  obtain ⟨hz',hs⟩ := rankDemand_total r mono (hr n) cost net hc step
  exact ⟨hz',(Nat.le_add_right _ _).trans hs⟩

end FormalDerivative.Szpiro.FieldProfile.Line
