import FormalDerivativeSzpiro.MarkedPrefixJets

/-! Each mixed test is the product of the actual difference vector
and the test weights at the same node. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K V I A B : Type*} [Field K] [NumberField K] [Finite V] [Fintype I] [Nonempty I]
variable {d m : ℕ} {E H : ℝ}

theorem minor_jet_height {z : V → 𝓞 K} (hE : 0 ≤ E)
    (hz : ∀ (v : InfinitePlace K) i, v (z i : K) ≤ Real.exp E)
    (u : I → K) (k : V →₀ ℕ)
    (hne : minorJet (d+1) (fun i => (z i : K)) u k ≠ 0) :
    logHeight (minorJet (d+1) (fun i => (z i : K)) u k) ≤
      logHeight u + totalWeight K * (d * (Real.log 2 + E)) := by
  have : Nonempty ↥(pointIndices V (d+1)) :=
    ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
  let w := pointWeights d (fun i => (z i : K)) k
  have hu : u ≠ 0 := by
    intro e
    apply hne
    funext r
    simp only [minorJet,e,Pi.zero_apply,zero_mul]
  have hw : w ≠ 0 := by
    intro e
    apply hne
    funext r
    change u r.1 * w r.2 = 0
    rw [e,Pi.zero_apply,mul_zero]
  let f := fun v => rowPeak u v + rowPeak w v
  have hf : finiteTerms f := (row_peak_terms u).add (row_peak_terms w)
  have bound (v : AbsoluteValue K ℝ) (r : MinorSlots V I (d+1)) :
      v (minorJet (d+1) (fun i => (z i : K)) u k r) ≤ Real.exp (f v) := by
    change v (u r.1 * w r.2) ≤ Real.exp (rowPeak u v + rowPeak w v)
    rw [map_mul,Real.exp_add]
    exact mul_le_mul (row_peak_bound hu v _) (row_peak_bound hw v _) (v.nonneg _)
      (Real.exp_pos _).le
  have h := row_peak_upper hne hf 0 (fun v i => by rw [add_zero]; exact bound v.val i)
    (fun p i => bound (FinitePlace.mk p).val i)
  unfold f at h
  rw [mul_zero,add_zero,sum_add (row_peak_terms _) (row_peak_terms _),
    sum_row_peak hu,sum_row_peak hw] at h
  exact h.trans (add_le_add le_rfl (point_test_height d k hE hz hw))

theorem node_jet_height {z : V → 𝓞 K} (hE : 0 ≤ E)
    (hz : ∀ (v : InfinitePlace K) i, v (z i : K) ≤ Real.exp E)
    {u : A → B → I → K} {a₀ : A}
    (hu : ∀ a b, logHeight (u a b - u a₀ b) ≤ H)
    (x : MinorSlots V I (d+m+1) → K)
    (hx : x ∈ nodeJets d (m+1) (fun i => (z i : K)) u a₀) (hne : x ≠ 0) :
    logHeight x ≤ H + totalWeight K * (((d+m : ℕ) : ℝ) * (Real.log 2 + E)) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := hx
  exact (minor_jet_height (d := d+m) hE hz (u a b.1 - u a₀ b.1) b.2.val hne).trans
    (add_le_add (hu a b.1) le_rfl)

end FormalDerivative.Szpiro.FieldProfile.Line
