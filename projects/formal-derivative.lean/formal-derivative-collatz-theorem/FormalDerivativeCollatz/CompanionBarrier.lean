import FormalDerivativeCollatz.MinusCompanion

/-! A nonnegative supersolution bounds the least companion. The normalized
admissible initial values form a decreasing sequence of closed intervals. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem companion_of_barrier {a : ℕ → ℕ} {F : ℕ → ℝ}
    (hn : ∀ i, 0 ≤ F i) (hs : ∀ i, (2:ℝ)^a i * F (i+1) + 1 ≤ 3 * F i) :
    ∃ c, MinusCompanion a c ∧ (∀ i, c i ≤ F i) ∧
      ∀ d, MinusCompanion a d → ∀ i, c i ≤ d i := by
  let p := fun r => (∑ i ∈ range r, (prefixSlope a i)⁻¹) / 3
  let q := fun r => p r + F r / prefixSlope a r
  have step (r : ℕ) : p (r+1) = p r + (prefixSlope a r)⁻¹ / 3 := by
    unfold p; rw [sum_range_succ,add_div]
  have hp : Monotone p := monotone_nat_of_le_succ fun r => by
    rw [step]; have := prefixSlope_pos a r; exact le_add_of_nonneg_right (by positivity)
  have hq : Antitone q := antitone_nat_of_succ_le fun r => by
    unfold q
    rw [step,add_assoc,prefixSlope_succ]
    apply add_le_add_right
    have hd := prefixSlope_pos a r
    field_simp
    linarith [hs r]
  have gap (r : ℕ) : p r ≤ q r :=
    le_add_of_nonneg_right (div_nonneg (hn r) (prefixSlope_pos a r).le)
  have cross (r s : ℕ) : p r ≤ q s := by
    rcases le_total r s with h|h
    · exact (hp h).trans (gap s)
    · exact (gap r).trans (hq h)
  let z := sSup (Set.range p)
  have lo (r : ℕ) : p r ≤ z :=
    le_csSup ⟨q 0,by rintro _ ⟨s,rfl⟩; exact cross s 0⟩ (Set.mem_range_self r)
  have hi (r : ℕ) : z ≤ q r :=
    csSup_le (Set.range_nonempty p) (by rintro _ ⟨s,rfl⟩; exact cross s r)
  let c := fun r => (z - p r) * prefixSlope a r
  refine ⟨c,⟨fun r => mul_nonneg (sub_nonneg.mpr (lo r)) (prefixSlope_pos a r).le,?_⟩,?_,?_⟩
  · intro r
    unfold c
    rw [step,prefixSlope_succ]
    have hd := prefixSlope_pos a r
    field_simp
    <;> ring
  · intro r
    exact (le_div_iff₀ (prefixSlope_pos a r)).mp (by
      have hh := hi r; unfold q at hh; linarith)
  · intro d hd r
    have hz : z ≤ d 0 := by
      apply csSup_le (Set.range_nonempty p)
      rintro _ ⟨s,rfl⟩
      have hh := div_nonneg (hd.nonneg s) (prefixSlope_pos a s).le
      rw [hd.normalized] at hh
      exact sub_nonneg.mp hh
    apply (le_div_iff₀ (prefixSlope_pos a r)).mp
    rw [hd.normalized]
    change z - p r ≤ d 0 - p r
    linarith

end FormalDerivativeCollatz
