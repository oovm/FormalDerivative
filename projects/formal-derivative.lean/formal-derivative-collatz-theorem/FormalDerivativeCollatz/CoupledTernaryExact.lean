import FormalDerivativeCollatz.CoupledTernaryScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 只数整数本身落在标准代表区间内的共同命中。 -/
noncomputable def exactVisits (x m : ℕ) : Finset ℕ :=
  (fastVisitSet x m).filter fun t => shortcut^[t] x < 3^(5*m)

theorem exactVisits_mem {x m t : ℕ} (hm : 0 < m) (ht : t ∈ exactVisits x m) :
    shortcut^[t] x ∈ fastResidues m := by
  obtain ⟨hv, hl⟩ := mem_filter.mp ht
  have h := (mem_filter.mp hv).2 m le_rfl hm
  rwa [Nat.mod_eq_of_lt hl] at h

/-- 首次越过 33m 的前一刻，累计至少有 11m 个严格纪录。
去掉最初的 8m 个时刻，剩下的命中都无需取模。 -/
theorem miss_exactVisits {x m : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hu : x ≤ 2^m) (hn : ¬HitsOne x) : 3*m ≤ (exactVisits x m).card := by
  classical
  have hex : ∃ t : ℕ, 5*t + 33*m < 8*oddSteps t x :=
    ⟨_, miss_crosses_record hx hm hu hn⟩
  have hc := Nat.find_spec hex
  have hb := Nat.find_min' hex (miss_crosses_record hx hm hu hn)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k+1 := by
    cases he : Nat.find hex with
    | zero => rw [he, show oddSteps 0 x = 0 from rfl] at hc; omega
    | succ k => exact ⟨k, rfl⟩
  rw [hk, oddSteps_succ] at hc
  rw [hk] at hb
  have hs : fastTimes x k ⊆ exactVisits x m ∪ range (8*m) := by
    intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    by_cases he : t < 8*m
    · exact mem_union_right _ (mem_range.mpr he)
    have hf (j : ℕ) (_ : j < t) : 64 ≤ shortcut^[j] x :=
      le_of_not_gt fun h => hn ((hits_shortcut x j).mpr (small_hits (shortcut_pos_iterate hx j) h))
    have hd := Nat.find_min hex (show t < Nat.find hex by omega)
    refine mem_union_left _ (mem_filter.mpr ⟨?_, before_record_lt_modulus hm hu hf (le_of_not_gt hd)⟩)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun r hr hp =>
      fastTimes_residue hx ht hp (by omega)⟩
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at ht
  have := fastTimes_budget x k
  omega

/-- 逐起点判据。某个足够容纳起点的尺度访问不足，便已保证这个起点归一。 -/
theorem hitsOne_iff_few_exactVisits {x : ℕ} (hx : 0 < x) :
    HitsOne x ↔ ∃ m : ℕ, 0 < m ∧ x ≤ 2^m ∧ (exactVisits x m).card < 3*m := by
  constructor
  · intro hh
    obtain ⟨k, hk⟩ := fastVisitSet_bounded hh
    let m := x+k
    have hm : 0 < m := by unfold m; omega
    have hc : (exactVisits x m).card ≤ k := (card_le_card (filter_subset _ _)).trans (hk m hm)
    exact ⟨m, hm, (show x ≤ m by unfold m; omega).trans Nat.lt_two_pow_self.le,
      by unfold m at *; omega⟩
  · rintro ⟨m, hm, hu, hl⟩
    exact by_contra fun hn => hl.not_ge (miss_exactVisits hx hm hu hn)

end FormalDerivativeCollatz.Coupling
