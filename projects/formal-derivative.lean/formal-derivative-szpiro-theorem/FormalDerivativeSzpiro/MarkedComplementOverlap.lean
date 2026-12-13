import FormalDerivativeSzpiro.MarkedComplementLocal

/-! The common part of the two new finite divisors is bounded
independently of the height of the input and of its residue classes. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

open FormalDerivativeElementary

theorem newDepthMass_terms {x : K} {n : ℕ} (h : x^n ≠ 1) :
    Function.HasFiniteSupport (newDepthMass x n) := by
  refine (finite_nonunit (powerSum_ne_zero h)).subset ?_
  intro P hP hu
  exact hP (by simp [newDepthMass,ord,hu])

theorem newDepthMass_nonneg (x : K) (n : ℕ) (P : Place K) :
    0 ≤ newDepthMass x n P := by
  unfold newDepthMass
  split
  · exact mul_nonneg (by positivity) (weight_nonneg P)
  · exact le_rfl

private theorem complement_contact_order (P : Place K) {x : K}
    (ht : P.valuation K (1-x) = 1) (n : ℕ) :
    ord P (x^n-1) = ord P (powerSum x n) := by
  unfold ord
  rw [(P.valuation K).map_sub_swap,powerSum_factor,map_mul,ht,one_mul]

theorem complement_new_local (P : Place K) {x : K} {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (h1 : x^p ≠ 1) (h2 : (1-x)^m ≠ 1) :
    min (newDepthMass x p P) (newDepthMass (1-x) m P) ≤
      castTerm (complementResultant p m).natAbs P := by
  have hn := Int.natAbs_ne_zero.mpr (complementResultant_ne_zero hp hm)
  have ho := cast_nonneg P hn
  have hz : 0 ≤ castTerm (complementResultant p m).natAbs P :=
    mul_nonneg (by exact_mod_cast ho) (weight_nonneg P)
  by_cases h : P.valuation K x = 1 ∧ P.valuation K (1-x) = 1
  · have hle := complement_depth_local P h.1.le hp hm h1 h2
    have hu : P.valuation K (1-(1-x)) = 1 := by rw [sub_sub_cancel]; exact h.1
    rw [complement_contact_order P h.2,complement_contact_order P hu] at hle
    have hf : P.valuation K (1-x) = 1 ∧ P.valuation K (1-(1-x)) = 1 := ⟨h.2,hu⟩
    rw [newDepthMass,newDepthMass,ite_eq_left h,ite_eq_left hf,castTerm,
      ← min_mul_of_nonneg _ _ (weight_nonneg P),← Int.cast_min]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg P)
    exact Int.cast_le.mpr (by omega)
  · exact (min_le_left _ _).trans (by rw [newDepthMass,ite_eq_right h]; exact hz)

noncomputable def complementOverlap (x : K) (p m : ℕ) : ℝ :=
  ∑ᶠ P : Place K, min (newDepthMass x p P) (newDepthMass (1-x) m P)

theorem complement_overlap_terms {x : K} {p : ℕ} (h1 : x^p ≠ 1) (m : ℕ) :
    Function.HasFiniteSupport (fun P : Place K =>
      min (newDepthMass x p P) (newDepthMass (1-x) m P)) := by
  refine Set.Finite.subset (newDepthMass_terms h1) ?_
  intro P hP
  change newDepthMass x p P ≠ 0
  intro he
  change min (newDepthMass x p P) (newDepthMass (1-x) m P) ≠ 0 at hP
  exact hP (by rw [he,min_eq_left (newDepthMass_nonneg _ _ _)])

theorem complement_overlap_bound {x : K} {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (h1 : x^p ≠ 1) (h2 : (1-x)^m ≠ 1) :
    complementOverlap x p m ≤
      (Module.finrank ℚ K : ℝ) * Real.log (complementResultant p m).natAbs := by
  have hn := Int.natAbs_ne_zero.mpr (complementResultant_ne_zero hp hm)
  rw [← cast_sum K hn]
  exact finsum_le_finsum (complement_overlap_terms h1 m) (cast_finite hn)
    fun P => complement_new_local P hp hm h1 h2

end FormalDerivative.Szpiro.FieldProfile.Line
