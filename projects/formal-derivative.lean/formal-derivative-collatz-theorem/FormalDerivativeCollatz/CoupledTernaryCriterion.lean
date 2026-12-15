import FormalDerivativeCollatz.CoupledTernaryTest
import FormalDerivativeCollatz.SmallerMeeting

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 深度随时段增长，观察从零时刻到 2064m 时刻的全部共同命中。 -/
noncomputable def fastVisitSet (x m : ℕ) : Finset ℕ := by
  classical
  exact (range (43*(48*m)+1)).filter fun t =>
    ∀ r ≤ m, 0 < r → shortcut^[t] x % 3^(5*r) ∈ fastResidues r

theorem fastResidues_one_gt_two {z : ℕ} (hz : z ∈ fastResidues 1) : 2 < z := by
  classical
  have h := (mem_filter.mp hz).2
  obtain ⟨s, hs, ha⟩ := h.2 3 (by decide) (by decide)
  obtain ⟨u, hu, e, ho⟩ := (arrival_iff_binary h.1).mp (ha.extend (show s ≤ 4 by omega))
  have small : ∀ j : Fin 16, oddSteps 4 j.val = 3 → 2 < shortcut^[4] j.val := by
    decide +kernel
  have hl : 2 < shortcut^[4] u := small ⟨u, hu⟩ ho
  rw [e] at hl
  exact hl.trans_le (Nat.mod_le _ _)

/-- 归一后不再命中第一层，因此所有深度的访问数有同一个上界。 -/
theorem fastVisitSet_bounded {x : ℕ} (hx : HitsOne x) :
    ∃ k, ∀ m : ℕ, 0 < m → (fastVisitSet x m).card ≤ k := by
  classical
  unfold HitsOne at hx
  obtain ⟨k, _, _, hk, _⟩ := ordinary_first_hit_counts (Nat.find_spec hx)
    (fun j hj => Nat.find_min hx hj)
  refine ⟨k, fun m hm => ?_⟩
  suffices fastVisitSet x m ⊆ range k by simpa using card_le_card this
  intro t ht
  have hl := fastResidues_one_gt_two ((mem_filter.mp ht).2 1 hm (by decide))
  have hp := hl.trans_le (Nat.mod_le _ _)
  apply mem_range.mpr
  by_contra! h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, iterate_add_apply, hk] at hp
  rcases shortcut_phases d with hd|hd <;> omega

theorem LeastMiss.many_visits {x m : ℕ} (hx : LeastMiss x) (hm : 0 < m) :
    8*m < (fastVisitSet x m).card := by
  obtain ⟨A, ha, hn, hv⟩ := hx.ternary_visits (R := m) (show 0 < 48*m by omega)
  have hs : A ⊆ fastVisitSet x m := fun t ht => mem_filter.mpr ⟨ha ht, hv t ht⟩
  have := card_le_card hs
  omega

/-- 每个正起点都能找到一个低访问时段，恰好等价于完整的整数猜想。 -/
theorem integerCollatz_iff_sparse_visits :
    IntegerCollatz ↔ ∀ x : ℕ, 0 < x → ∃ m : ℕ, 0 < m ∧ (fastVisitSet x m).card ≤ 8*m := by
  constructor
  · intro h x hx
    obtain ⟨k, hk⟩ := fastVisitSet_bounded (h x hx)
    exact ⟨k+1, by omega, (hk _ (Nat.succ_pos k)).trans (by omega)⟩
  · intro h
    by_contra hf
    obtain ⟨x, hx⟩ := leastMiss_exists hf
    obtain ⟨m, hm, hu⟩ := h x hx.pos
    exact (hx.many_visits hm).not_ge hu

/-- 甚至一整段预先指定的尺度都可以在最终归一的输入上全部满访。 -/
theorem fastVisitSet_full_control (M B : ℕ) :
    ∃ x > B, HitsOne x ∧ ∀ m ≤ M, fastVisitSet x m = range (43*(48*m)+1) := by
  obtain ⟨x, hx, hh, hv⟩ := fastVisits_finite_control (43*(48*M)) M B
  refine ⟨x, hx, hh, fun m hm => Subset.antisymm (filter_subset _ _) ?_⟩
  intro t ht
  refine mem_filter.mpr ⟨ht, fun r hr hp => ?_⟩
  have := mem_range.mp ht
  obtain ⟨he, h⟩ := hv t (by omega) r (by omega) hp
  rwa [he]

end FormalDerivativeCollatz.Coupling
