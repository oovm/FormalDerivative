import FormalDerivativeSzpiro.MarkedMinorExtend

/-! Prefix estimate for a full target block. Only independent new
directions in the tests are charged at the current point. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height Finset Module Submodule
open scoped Classical WithZero

variable {K V I B A : Type*} [Field K] [NumberField K] [Finite V] [Fintype I]
variable [Nonempty I] [Fintype B] [DecidableEq B] {d m : ℕ} {E : ℝ}

theorem minor_prefix_price {z : V → 𝓞 K} (hE : 0 ≤ E)
    (hz : ∀ (v : InfinitePlace K) i, v (z i : K) ≤ Real.exp E)
    (u : A → B → I → K) (a₀ : A)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u a b i) ≤ Real.exp (f v))
    {P : B → I → MvPolynomial V K} (hd : ∀ b i, slotCap (fun _ => 1) d (P b i))
    (ht : ∀ b c, ∑ i, u a₀ c i * eval (fun j => (z j : K)) (P b i) = if b = c then 1 else 0)
    {S T : Set (MinorSlots V I (d+m+1) → K)} (hs : S.Finite) (ht' : T.Finite)
    {L H : ℝ} (hL : ∀ x ∈ S, x ≠ 0 → logHeight x ≤ L)
    (hH : ∀ x ∈ T, x ≠ 0 → logHeight x ≤ H)
    (hD : ∀ b x, x ∈ S ∪ T → minorFrame d (m+1) (fun j => (z j : K)) P b x = 0)
    (hT : ∀ a b, minorOut d (m+1) (fun j => (z j : K)) (u a) b -
      minorOut d (m+1) (fun j => (z j : K)) (u a₀) b ∈ T) :
    Fintype.card (MinorBlock V B (m+1)) *
      (-placeSum f - totalWeight K * (((d+m : ℕ) : ℝ) * (Real.log 2 + E))) ≤
      (finrank K (span K S) : ℝ) * L +
        ((finrank K (span K (S ∪ T)) - finrank K (span K S) : ℕ) : ℝ) * H +
        (totalWeight K : ℝ) * Real.log (Nat.factorial
          (finrank K (span K (S ∪ T)) + Fintype.card (MinorBlock V B (m+1)))) := by
  obtain ⟨b,hb,hi,he,hcost⟩ := minor_extend_price K hs ht' (fun x => logHeight x) hL hH
  let D : ↥b → MinorSlots V I (d+m+1) → K := fun x => x.val
  have hr : Set.range D = (↑b : Set (MinorSlots V I (d+m+1) → K)) := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => by rw [← hi]; exact i.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have hd' : LinearIndependent K D := hi
  have hc : Fintype.card ↥b = finrank K (span K (S ∪ T)) := by
    rw [← finrank_span_eq_card hd',hr,he]
  have h := minor_block_price (m := m) hE hz u a₀ hf hu hd ht hd'
    (fun j x => hD j _ (hb x.property)) (by
      intro a j
      rw [hr,he]
      exact subset_span (Or.inr (hT a j)))
  rw [hc] at h
  refine h.trans (add_le_add ?_ le_rfl)
  exact (Finset.sum_attach b (fun x => logHeight x)).le.trans hcost

end FormalDerivative.Szpiro.FieldProfile.Line
