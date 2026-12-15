import FormalDerivativeCollatz.CoupledTernaryExact
import FormalDerivativeCollatz.OddClock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 在真实整数上去重，同一个周期内反复访问的整数只计一次。 -/
noncomputable def exactTargets (x m : ℕ) : Finset ℕ :=
  (exactVisits x m).image fun t => shortcut^[t] x

theorem exactTargets_subset (x : ℕ) {m : ℕ} (hm : 0 < m) :
    exactTargets x m ⊆ fastResidues m := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
  exact exactVisits_mem hm ht

theorem repeat_exactTargets_bounded {x : ℕ} (hi : ¬Injective (fun t : ℕ => shortcut^[t] x)) :
    ∃ B, ∀ m, (exactTargets x m).card ≤ B := by
  obtain ⟨B, hb⟩ := shortcut_repeat_bounded hi
  refine ⟨B+1, fun m => ?_⟩
  have hs : exactTargets x m ⊆ range (B+1) := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (hb t))
  simpa using card_le_card hs

/-- 归一时访问次数有界。未归而重复时访问次数至少线性增长，但目标数有界。
逃逸时互异目标数也至少线性增长，且该条件充分。 -/
theorem escape_iff_many_exactTargets {x : ℕ} (hx : 0 < x) :
    Injective (fun t : ℕ => shortcut^[t] x) ↔
      ∀ m : ℕ, 0 < m → x ≤ 2^m → 3*m ≤ (exactTargets x m).card := by
  constructor
  · intro hi m hm hu
    have hn : ¬HitsOne x := by
      intro hh
      unfold HitsOne at hh
      obtain ⟨k, _, _, hk, _⟩ := ordinary_first_hit_counts (Nat.find_spec hh)
        (fun j hj => Nat.find_min hh hj)
      have he : shortcut^[2+k] x = shortcut^[k] x := by
        rw [iterate_add_apply, hk]
        rfl
      have := hi he
      omega
    rw [exactTargets, card_image_of_injective _ hi]
    exact miss_exactVisits hx hm hu hn
  · intro h
    by_contra hi
    obtain ⟨B, hb⟩ := repeat_exactTargets_bounded hi
    let m := x+B
    have hl := h m (by unfold m; omega) ((show x ≤ m by unfold m; omega).trans Nat.lt_two_pow_self.le)
    have := hb m
    unfold m at *
    omega

end FormalDerivativeCollatz.Coupling
