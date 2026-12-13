import FormalDerivativeSzpiro.MarkedTraceFreshCost
import FormalDerivativeSzpiro.MarkedUniformPrime

/-! Recover the full finite multiplicity on new places after the same
degree has been chosen to control the two other parts of the height. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def newDepthMass (x : K) (n : ℕ) (P : Place K) : ℝ :=
  if P.valuation K x = 1 ∧ P.valuation K (1-x) = 1 then
    ((max 0 (ord P (powerSum x n)) : ℤ) : ℝ) * weight P else 0

theorem geometric_local_split (P : Place K) {x : K} {n : ℕ} (hn : 0 < n) (h1 : x^n ≠ 1) :
    Real.posLog (FinitePlace.mk P (powerSum x n)⁻¹) =
      oldDepthMass x n P + newDepthMass x n P := by
  let v := P.valuation K
  have hx : x ≠ 1 := fun e => h1 (by rw [e,one_pow])
  have hg := powerSum_ne_zero h1
  have hi : 0 < ord P (x-1) ↔ v (1-x) < 1 := by
    rw [depth_pos_iff P (sub_ne_zero.mpr hx),v.map_sub_swap]
  rw [Real.posLog,finite_log_eq P (inv_ne_zero hg),trace_inverse_order P hg,
    Int.cast_neg,neg_neg,← zero_mul (weight P),← max_mul_of_nonneg _ _ (weight_nonneg P),
    ← Int.cast_zero,← Int.cast_max,oldDepthMass,newDepthMass]
  by_cases ht : 0 < ord P (x-1)
  · have hv := hi.mp ht
    have hu : v x = 1 := (v.map_eq_of_sub_lt
      (by rw [v.map_sub_swap,map_one]; exact hv : v (x-1) < v 1)).trans (map_one _)
    have hh := powerSum_integral P hu n
    rw [ord_spec P hg,WithZero.exp_le_one_iff] at hh
    rw [ite_eq_left ht,ite_eq_right (fun h => hv.ne h.2),add_zero,max_eq_right (by omega)]
  · rw [ite_eq_right ht,zero_add]
    split
    · rfl
    · rename_i hb
      have ho : ord P (powerSum x n) ≤ 0 := by
        by_contra! h
        have hu := powerSum_zero_unit P hn ((depth_pos_iff P hg).mp h)
        apply hb
        exact ⟨hu,le_antisymm (v.map_sub_le (map_one _).le hu.le)
          (le_of_not_gt (fun h => ht (hi.mpr h)))⟩
      rw [max_eq_left ho,Int.cast_zero,zero_mul]

theorem geometric_height_split {x : K} {n : ℕ} (hn : 0 < n) (h1 : x^n ≠ 1) :
    logHeight₁ (powerSum x n) = powerArchMass x n +
      (∑ᶠ P : Place K, oldDepthMass x n P) + ∑ᶠ P : Place K, newDepthMass x n P := by
  have hf := finite_nonunit (powerSum_ne_zero h1)
  have ho : Function.HasFiniteSupport (oldDepthMass x n) := by
    refine hf.subset ?_
    intro P hp hu
    exact hp (by simp [oldDepthMass,ord,hu])
  have hd : Function.HasFiniteSupport (newDepthMass x n) := by
    refine hf.subset ?_
    intro P hp hu
    exact hp (by simp [newDepthMass,ord,hu])
  rw [← logHeight₁_inv (powerSum x n),← sum_positive,placeSum,add_assoc,
    ← finsum_add_distrib ho hd]
  exact congrArg (powerArchMass x n + ·) (finsum_congr fun P => geometric_local_split P hn h1)

theorem bounded_prime_new_depth (K : Type*) [Field K] [NumberField K] (L : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ x : K, 0 < logHeight₁ x →
      ∃ n : ℕ, n.Prime ∧ L < n ∧ Module.finrank ℚ K + 1 < n ∧ n ≤ B ∧
        ((n:ℝ)-1)*logHeight₁ x ≤ (∑ᶠ P : Place K, newDepthMass x n P) +
          totalWeight K * Real.log (2*(B:ℝ)) + (Module.finrank ℚ K : ℝ) * Real.log B +
          2*(totalWeight K * Real.log 2) := by
  obtain ⟨B,hB,h⟩ := simultaneous_old_arch_bound K L
  refine ⟨B,hB,?_⟩
  intro x hh
  obtain ⟨n,hp,hl,hd,hb,ha,ho⟩ := h x hh
  refine ⟨n,hp,hl,hd,hb,?_⟩
  have he := geometric_height_split hp.pos (positive_height_power_ne_one hh hp.pos)
  linarith only [he,ha,ho,powerSum_height_lower x n]

end FormalDerivative.Szpiro.FieldProfile.Line
