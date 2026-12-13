import FormalDerivativeSzpiro.MarkedPointArch
import FormalDerivativeSzpiro.MarkedRowUpper

/-! The mixed test vector comes from the ring of integers. Thus the
only positive height allowance is at the infinite places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height
open scoped Classical WithZero

variable {K V : Type*} [Field K] [NumberField K] [Finite V] {E : ℝ}

noncomputable def pointWeights (d : ℕ) (z : V → K) (a : V →₀ ℕ)
    (b : ↥(pointIndices V (d+1))) : K := pointTest z a b.val

theorem point_test_height (d : ℕ) {z : V → 𝓞 K} (a : V →₀ ℕ) (hE : 0 ≤ E)
    (hz : ∀ (v : InfinitePlace K) i, v (z i : K) ≤ Real.exp E)
    (hne : pointWeights d (fun i => (z i : K)) a ≠ 0) :
    logHeight (pointWeights d (fun i => (z i : K)) a) ≤
      (totalWeight K : ℝ) * (d * (Real.log 2 + E)) := by
  letI : Nonempty ↥(pointIndices V (d+1)) :=
    ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
  have h0 : finiteTerms (fun _ : AbsoluteValue K ℝ => 0) := by
    simp [finiteTerms,Function.HasFiniteSupport,Function.support]
  have hs : placeSum (fun _ : AbsoluteValue K ℝ => 0) = 0 := by simp [placeSum]
  rw [← zero_add ((totalWeight K : ℝ) * _),← hs]
  apply row_peak_upper hne h0
  · intro v b
    have h1 : 1 ≤ Real.exp E := Real.one_le_exp_iff.mpr hE
    have h2 : 1 ≤ 2 * Real.exp E := by linarith
    rw [zero_add,Real.exp_nat_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact (point_arch_bound v.val h1 (hz v) a b.val).trans
      (pow_le_pow_right₀ h2 (Nat.le_of_lt_succ ((point_index_mem _).mp b.property)))
  · intro P b
    have he : algebraMap (𝓞 K) K (pointTest z a b.val) =
        pointWeights d (fun i => (z i : K)) a b :=
      point_test_map (algebraMap (𝓞 K) K) z a b.val
    rw [← he,Real.exp_zero,FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one K P (pointTest z a b.val)

end FormalDerivative.Szpiro.FieldProfile.Line
