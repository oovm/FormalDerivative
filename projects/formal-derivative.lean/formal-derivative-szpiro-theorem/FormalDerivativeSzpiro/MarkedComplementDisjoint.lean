import FormalDerivativeSzpiro.MarkedComplementOverlap

/-! Remove the common depth from each side of x + (1-x) = 1.
Both residual masses remain large on disjoint sets of finite places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

open FormalDerivativeElementary

noncomputable def unsharedDepth (x : K) (p m : ℕ) (P : Place K) : ℝ :=
  newDepthMass x p P - min (newDepthMass x p P) (newDepthMass (1-x) m P)

theorem unsharedDepth_nonneg (x : K) (p m : ℕ) (P : Place K) :
    0 ≤ unsharedDepth x p m P :=
  sub_nonneg.mpr (min_le_left _ _)

theorem unsharedDepth_disjoint (x : K) (p m : ℕ) (P : Place K) :
    unsharedDepth x p m P = 0 ∨ unsharedDepth (1-x) m p P = 0 := by
  unfold unsharedDepth
  rw [sub_sub_cancel]
  rcases le_total (newDepthMass x p P) (newDepthMass (1-x) m P) with h|h
  · exact Or.inl (sub_eq_zero.mpr (min_eq_left h).symm)
  · exact Or.inr (sub_eq_zero.mpr (min_eq_left h).symm)

theorem unsharedDepth_sum {x : K} {p : ℕ} (h1 : x^p ≠ 1) (m : ℕ) :
    (∑ᶠ P : Place K, unsharedDepth x p m P) =
      (∑ᶠ P : Place K, newDepthMass x p P) - complementOverlap x p m :=
  finsum_sub_distrib (newDepthMass_terms h1) (complement_overlap_terms h1 m)

theorem disjoint_complement_depths (K : Type*) [Field K] [NumberField K] (L : ℕ) :
    ∃ (B : ℕ) (C : ℝ), ∀ x : K, 0 < logHeight₁ x → 0 < logHeight₁ (1-x) →
      ∃ p m : ℕ, p.Prime ∧ m.Prime ∧ L < p ∧ L < m ∧ p ≤ B ∧ m ≤ B ∧
        ((p:ℝ)-1)*logHeight₁ x ≤ (∑ᶠ P : Place K, unsharedDepth x p m P) + C ∧
        ((m:ℝ)-1)*logHeight₁ (1-x) ≤ (∑ᶠ P : Place K, unsharedDepth (1-x) m p P) + C := by
  obtain ⟨B,_,hb⟩ := bounded_prime_new_depth K L
  let cost (ij : ℕ × ℕ) : ℝ :=
    (Module.finrank ℚ K : ℝ) * Real.log (complementResultant ij.1 ij.2).natAbs
  let T := (range (B+1)) ×ˢ (range (B+1))
  obtain ⟨A,hA⟩ := (T.finite_toSet.image cost).bddAbove
  refine ⟨B,totalWeight K * Real.log (2*(B:ℝ)) + (Module.finrank ℚ K : ℝ) * Real.log B +
    2*(totalWeight K * Real.log 2) + A,?_⟩
  intro x hx hy
  obtain ⟨p,hp,hl,_,hu,hpx⟩ := hb x hx
  obtain ⟨m,hm,hk,_,hv,hmy⟩ := hb (1-x) hy
  have h1 := positive_height_power_ne_one hx hp.pos
  have h2 := positive_height_power_ne_one hy hm.pos
  have hc : complementOverlap x p m ≤ A := by
    refine (complement_overlap_bound hp hm.pos h1 h2).trans ?_
    exact hA ⟨(p,m),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
  have he : complementOverlap (1-x) m p = complementOverlap x p m := by
    unfold complementOverlap
    rw [sub_sub_cancel]
    exact finsum_congr fun P => min_comm _ _
  refine ⟨p,m,hp,hm,hl,hk,hu,hv,?_,?_⟩
  · rw [unsharedDepth_sum h1]
    linarith only [hpx,hc]
  · rw [unsharedDepth_sum h2,he]
    linarith only [hmy,hc]

end FormalDerivative.Szpiro.FieldProfile.Line
