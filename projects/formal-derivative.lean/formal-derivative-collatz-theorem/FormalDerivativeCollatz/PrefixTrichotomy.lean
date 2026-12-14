import FormalDerivativeCollatz.PrefixZeroOne
import FormalDerivativeCollatz.FirstMissingLevel

/-! No summability assumption. Either the same value wins on almost
every path, or both isolated patterns return infinitely often. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter
set_option autoImplicit false
set_option maxHeartbeats 900000

def AlmostStable (P : ℕ → Prop) : Prop := ∀ᵐ x : ℝ, 0 < x → PrefixStable P x

variable {P : ℕ → Prop} {x : ℝ}

theorem PrefixNeighbors.no_repeated (h : PrefixNeighbors P x) :
    ¬ RepeatedOpposite P x ∧ ¬ RepeatedOpposite (fun n => ¬ P n) x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  constructor
  · intro hm
    obtain ⟨j,hj,_,he,_⟩ := frequently_atTop.1 hm N
    have hp := prefix_parent x j
    exact he (hN (j+1) (by omega) _ (by omega) (by omega))
  · intro hm
    obtain ⟨j,hj,he,_⟩ := frequently_atTop.1 hm N
    exact he (hN j hj _ (by omega) (by omega))

theorem AlmostStable.no_repeated (h : AlmostStable P) :
    ∀ᵐ x : ℝ, 0 < x → ¬ RepeatedOpposite P x ∧ ¬ RepeatedOpposite (fun n => ¬ P n) x := by
  filter_upwards [h,ae_prefix_neighbors P] with x hs hn hp
  exact (hn hp (hs hp)).no_repeated

theorem ae_not_stable_of_null (h : volume (stableSet P) = 0) :
    ∀ᵐ x : ℝ, 0 < x → ¬ PrefixStable P x := by
  have he : ∀ᵐ x : ℝ, x ∉ stableSet P := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using h
  filter_upwards [he] with x hx hp hs
  exact hx ⟨hp,hs⟩

theorem OrbitInvariant.prefix_trichotomy (hP : OrbitInvariant P) :
    AlmostStable P ∨ AlmostStable (fun n => ¬ P n) ∨
      ∀ᵐ x : ℝ, 0 < x → PrefixOscillates P x ∧ RepeatedOpposite P x ∧
        RepeatedOpposite (fun n => ¬ P n) x := by
  rcases hP.stableSet_zero_one with hp|hp
  · rcases hP.opposite.stableSet_zero_one with hn|hn
    · right
      right
      filter_upwards [ae_not_stable_of_null hp,ae_not_stable_of_null hn,hP.ae_both_patterns]
        with x ha hb hc hx
      exact ⟨⟨ha hx,hb hx⟩,hc hx ⟨ha hx,hb hx⟩⟩
    · exact Or.inr (Or.inl hn)
  · exact Or.inl hp

theorem OrbitInvariant.stable_of_avoidance (hP : OrbitInvariant P)
    (h : volume {x : ℝ | 0 < x ∧ ¬ RepeatedOpposite P x} ≠ 0) :
    AlmostStable P ∨ AlmostStable (fun n => ¬ P n) := by
  rcases hP.prefix_trichotomy with hp|hn|ho
  · exact Or.inl hp
  · exact Or.inr hn
  · exfalso
    apply h
    have he : ∀ᵐ x : ℝ, ¬ (0 < x ∧ ¬ RepeatedOpposite P x) :=
      ho.mono fun _ hx hh => hh.2 (hx hh.1).2.1
    simpa only [not_not] using ae_iff.mp he

theorem hitsOne_prefix_trichotomy :
    AlmostStable HitsOne ∨ AlmostStable MissesOne ∨
      ∀ᵐ x : ℝ, 0 < x → PrefixOscillates HitsOne x ∧
        (∃ᶠ j in atTop, IsolatedMiss (dyadicPrefix x j)) ∧ RepeatedOpposite MissesOne x :=
  OrbitInvariant.prefix_trichotomy (P := HitsOne) (fun n => (hitsOne_iff_iterate n 1).symm)

end FormalDerivativeCollatz
