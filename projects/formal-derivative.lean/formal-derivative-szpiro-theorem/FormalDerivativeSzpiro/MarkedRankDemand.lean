import FormalDerivativeSzpiro.MarkedPrefixNecessary

/-! Charge each node the least integral number of new independent rows.
A zero price is checked separately: division by zero loses the obstruction. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open scoped Classical

/-- The net savings are already reduced by the cost of the old basis. -/
noncomputable def rankDemand (cost net : ℝ) : ℕ := ⌈net / cost⌉₊

theorem rankDemand_le {cost net : ℝ} {k : ℕ} (hc : 0 ≤ cost)
    (h : net ≤ k * cost) :
    (cost = 0 → net ≤ 0) ∧ rankDemand cost net ≤ k := by
  rcases hc.eq_or_lt with he|hp
  · subst cost
    simp_all [rankDemand]
  exact ⟨fun he => (hp.ne' he).elim, Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr h)⟩

theorem rankDemand_total {n D : ℕ} (r : ℕ → ℕ) (hr : Monotone r)
    (hd : r n ≤ D) (cost net : Fin n → ℝ) (hc : ∀ i, 0 ≤ cost i)
    (h : ∀ i, net i ≤ ((r (i.val+1) - r i.val : ℕ) : ℝ) * cost i) :
    (∀ i, cost i = 0 → net i ≤ 0) ∧
    (∑ i, rankDemand (cost i) (net i)) + r 0 ≤ D := by
  refine ⟨fun i => (rankDemand_le (hc i) (h i)).1, ?_⟩
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (rankDemand_le (hc i) (h i)).2)
  have tel (m : ℕ) :
      (∑ i ∈ Finset.range m, (r (i+1) - r i)) + r 0 = r m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih,
        Nat.add_sub_of_le (hr (Nat.le_succ m))]
  have he := tel n
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact (Nat.add_le_add_right bound _).trans (he.le.trans hd)

end FormalDerivative.Szpiro.FieldProfile.Line
