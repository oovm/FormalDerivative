import FormalDerivativeSzpiro.MarkedMinorBlock
import FormalDerivativeSzpiro.MarkedMinorFrame
import FormalDerivativeSzpiro.MarkedPointHeight

/-! Compare the saving on an entire jet block with the heights of a
basis of the difference tests. The target solution needs no height bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height Finset
open scoped Classical WithZero

section
variable {K R B W X : Type*} [Field K] [NumberField K] [Fintype R] [Fintype B]
variable [Fintype W] [Nonempty W] [Fintype X] [Nonempty X]

theorem minor_factorial_price {D : R → W → K} (hi : LinearIndependent K D)
    (P : B → W → K) (rank : B → ℕ) (read : B → (W → K) →ₗ[K] K)
    (hD : ∀ b r, read b (D r) = 0)
    (hone : ∀ b, read b (P b) = 1)
    (hzero : ∀ b c, b ≠ c → rank c ≤ rank b → read b (P c) = 0)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (weights : B → X → K) (hne : ∀ b, weights b ≠ 0) {U : ℝ}
    (hU : ∀ b, logHeight (weights b) ≤ U)
    (hQ : ∀ (v : AbsoluteValue K ℝ) b, ∃ q : W → K,
      q - P b ∈ Submodule.span K (Set.range D) ∧
      ∀ i, v (q i) ≤ Real.exp (f v + rowPeak (weights b) v)) :
    Fintype.card B * (-placeSum f - U) ≤ (∑ r, logHeight (D r)) +
      (totalWeight K : ℝ) * Real.log (Nat.factorial (Fintype.card R + Fintype.card B)) := by
  have h := minor_weight_price hi P rank read hD hone hzero hf weights hne hU hQ
  rw [Fintype.card_perm, Fintype.card_sum] at h
  exact h

end

variable {K V I B R A : Type*} [Field K] [NumberField K] [Finite V] [Fintype I]
variable [Nonempty I] [Fintype B] [DecidableEq B] [Fintype R] {d m : ℕ} {E : ℝ}

theorem minor_block_price {z : V → 𝓞 K} (hE : 0 ≤ E)
    (hz : ∀ (v : InfinitePlace K) i, v (z i : K) ≤ Real.exp E)
    (u : A → B → I → K) (a₀ : A)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u a b i) ≤ Real.exp (f v))
    {P : B → I → MvPolynomial V K} (hd : ∀ b i, slotCap (fun _ => 1) d (P b i))
    (ht : ∀ b c, ∑ i, u a₀ c i * eval (fun j => (z j : K)) (P b i) = if b = c then 1 else 0)
    {D : R → MinorSlots V I (d+m+1) → K} (hi : LinearIndependent K D)
    (hD : ∀ b r, minorFrame d (m+1) (fun j => (z j : K)) P b (D r) = 0)
    (hs : ∀ a b, minorOut d (m+1) (fun j => (z j : K)) (u a) b -
      minorOut d (m+1) (fun j => (z j : K)) (u a₀) b ∈ Submodule.span K (Set.range D)) :
    Fintype.card (MinorBlock V B (m+1)) *
      (-placeSum f - totalWeight K * (((d+m : ℕ) : ℝ) * (Real.log 2 + E))) ≤
      (∑ r, logHeight (D r)) + (totalWeight K : ℝ) *
        Real.log (Nat.factorial (Fintype.card R + Fintype.card (MinorBlock V B (m+1)))) := by
  have : Nonempty ↥(pointIndices V (d+m+1)) :=
    ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
  let J := MinorBlock V B (m+1)
  let Z := fun j => (z j : K)
  let Q := fun a => minorOut d (m+1) Z (u a)
  let read := minorFrame d (m+1) Z P
  let W (b : J) := pointWeights (d+m) Z b.2.val
  have hone (b : J) : read b (Q a₀ b) = 1 :=
    (minor_frame_entry (m := m+1) (u := u a₀) hd ht b b le_rfl).trans (ite_eq_left rfl)
  have hne (b : J) : W b ≠ 0 := by
    intro h
    have he : Q a₀ b = 0 := by
      funext r
      change u a₀ b.1 r.1 * W b r.2 = 0
      rw [h,Pi.zero_apply,mul_zero]
    have h1 := hone b
    rw [he,map_zero] at h1
    exact zero_ne_one h1
  have hz' (b c : J) (hbc : b ≠ c) (hle : c.2.val.degree ≤ b.2.val.degree) :
      read b (Q a₀ c) = 0 :=
    (minor_frame_entry (m := m+1) (u := u a₀) hd ht b c hle).trans (ite_eq_right hbc)
  refine minor_factorial_price (B := J) (X := ↥(pointIndices V (d+m+1)))
    (W := MinorSlots V I (d+m+1)) (D := D) hi (Q a₀) (fun b => b.2.val.degree)
    read hD hone hz' hf W hne (fun b => point_test_height (d+m) b.2.val hE hz (hne b)) ?_
  intro v b
  obtain ⟨a,ha⟩ := hu b.1 v
  refine ⟨Q a b,hs a b,?_⟩
  intro i
  change v (u a b.1 i.1 * W b i.2) ≤ Real.exp (f v + rowPeak (W b) v)
  rw [map_mul,Real.exp_add]
  exact mul_le_mul (ha i.1) (row_peak_bound (hne b) v i.2) (v.nonneg _) (Real.exp_pos _).le

end FormalDerivative.Szpiro.FieldProfile.Line
