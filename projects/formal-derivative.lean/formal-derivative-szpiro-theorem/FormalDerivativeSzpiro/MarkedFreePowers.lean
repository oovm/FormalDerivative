import FormalDerivativeSzpiro.MarkedFreeGap

/-! Fix the nodes before choosing the exponent. The cost of the nodes
is absorbed by the strict gap in the slopes of the powered heights. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Height NumberField Filter

variable {K : Type*} [Field K] [NumberField K] {n d : ℕ}

theorem free_power_vanish {z r : Fin n → K}
    (hn : 2*d+2 ≤ n) (hz : Function.Injective z)
    (hg : ∀ i j, i < j → 32^(d+1) * logHeight₁ (r i) < logHeight₁ (r j)) :
    ∀ᶠ T : ℕ in atTop, ∀ P Q : K[X], P.natDegree ≤ d → Q.natDegree ≤ d →
      (∀ i, P.eval (z i) = (r i)^T * Q.eval (z i)) → P = 0 ∧ Q = 0 := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => logHeight₁ (z i))).bddAbove
  let E := max C (totalWeight K * Real.log 2)
  have hc (i) : logHeight₁ (z i) ≤ E := (hC (Set.mem_range_self i)).trans (le_max_left _ _)
  let L : ℝ := 32^(d+1)
  have h : ∀ᶠ T : ℕ in atTop, ∀ i j, i < j →
      L * (logHeight₁ ((r i)^T) + E) < logHeight₁ ((r j)^T) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hd : 0 < logHeight₁ (r j) - L * logHeight₁ (r i) := sub_pos.mpr (hg _ _ hij)
      obtain ⟨m,hm⟩ := exists_nat_gt (L*E / (logHeight₁ (r j) - L * logHeight₁ (r i)))
      filter_upwards [eventually_ge_atTop m] with T hT _
      have ht := (div_lt_iff₀ hd).mp (hm.trans_le (Nat.cast_le.mpr hT))
      rw [logHeight₁_pow,logHeight₁_pow]
      linarith only [ht]
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [h] with T hT P Q hp hq hm
  exact free_gap_vanish (r := fun i => (r i)^T) hn hz (le_max_right _ _) hc hT hp hq hm

end FormalDerivative.Szpiro.FieldProfile.Line
