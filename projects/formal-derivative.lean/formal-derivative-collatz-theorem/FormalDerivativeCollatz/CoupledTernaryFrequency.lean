import FormalDerivativeCollatz.CoupledTernarySection

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 所有前缀使用同一个整数集合。 -/
noncomputable def sectionTimes (x n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun t => FastSection (shortcut^[t] x)

theorem exactVisits_subset_sectionTimes {x m n : ℕ} (hm : 0 < m) (hl : 2064*m ≤ n) :
    exactVisits x m ⊆ sectionTimes x n := by
  classical
  intro t ht
  obtain ⟨hv, hu⟩ := mem_filter.mp ht
  obtain ⟨ht', hf⟩ := mem_filter.mp hv
  have := mem_range.mp ht'
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), m, hm, hu, hf⟩

/-- 对一个未归起点的每个充分长的前缀，都得到同一集合的访问下界。 -/
theorem miss_sectionTimes {x n : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hu : x ≤ 2^(n/2064)) :
    3*(n/2064) ≤ (sectionTimes x n).card := by
  by_cases hm : n/2064 = 0
  · simp [hm]
  have hp : 0 < n/2064 := by omega
  exact (miss_exactVisits hx hp hu hn).trans
    (card_le_card (exactVisits_subset_sectionTimes hp (by omega)))

theorem FastSection.gt_two {z : ℕ} (hz : FastSection z) : 2 < z := by
  obtain ⟨_, hm, _, hv⟩ := hz
  exact (fastResidues_one_gt_two (hv 1 hm (by decide))).trans_le (Nat.mod_le _ _)

theorem hitsOne_sectionTimes_bounded {x : ℕ} (hx : HitsOne x) :
    ∃ k, ∀ n, (sectionTimes x n).card ≤ k := by
  classical
  unfold HitsOne at hx
  obtain ⟨k, _, _, hk, _⟩ := ordinary_first_hit_counts (Nat.find_spec hx)
    (fun j hj => Nat.find_min hx hj)
  refine ⟨k, fun n => ?_⟩
  suffices sectionTimes x n ⊆ range k by simpa using card_le_card this
  intro t ht
  have hp := FastSection.gt_two (mem_filter.mp ht).2
  apply mem_range.mpr
  by_contra! h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, iterate_add_apply, hk] at hp
  rcases shortcut_phases d with hd|hd <;> omega

/-- 归一等价于在这个固定的稀疏集合中只访问有限次。 -/
theorem hitsOne_iff_sectionTimes_bounded {x : ℕ} (hx : 0 < x) :
    HitsOne x ↔ ∃ k, ∀ n, (sectionTimes x n).card ≤ k := by
  refine ⟨hitsOne_sectionTimes_bounded, ?_⟩
  rintro ⟨k, hk⟩
  by_contra hn
  let n := 2064*(x+k)
  have hu : x ≤ 2^(n/2064) :=
    (show x ≤ n/2064 by unfold n; omega).trans Nat.lt_two_pow_self.le
  have hh := (miss_sectionTimes hx hn hu).trans (hk n)
  unfold n at hh
  omega

end FormalDerivativeCollatz.Coupling
