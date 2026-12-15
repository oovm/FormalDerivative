import FormalDerivativeCollatz.CoupledContactHorizon

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- A cutoff that passes the finite graph test must exceed the entire initial delay.
    The lower bound does not assume a counterexample. -/
theorem graph_time_necessary :
    ∀ᶠ X : ℕ in atTop, ∀ L, (∀ u, ¬EdgePacking X L u) → contactTime X < L := by
  filter_upwards [eventually_ge_atTop 1,tendsto_atTop.mp meshOrder_tendsto 12] with X hx hk
  obtain ⟨A,q,hq,_,_,S,hs,hu,hv⟩ := contact_family X hx hk
  intro L hc
  by_contra! hL
  have ht := independent_unmerged_bound hc S (by
    intro u h
    obtain ⟨ha,hb,hd,_,he⟩ := hu u h
    exact ⟨ha,hb,hd,fun l hl m _ => he l (hl.trans hL) m⟩)
    (fun u h v h' hn => hv u h v h' hn L)
  rw [hs] at ht
  have hb := (meshOrder_spec (show 5 ≤ meshOrder X by omega)).2
  have he : q-1 < 2^(q-1) := Nat.lt_pow_self (by decide)
  omega

/-- A passing interval transfers convergence to all but fewer than sqrt(R)/8
    neighbors in the same family, even if the cutoff varies with the interval. -/
theorem graph_time_and_hits :
    ∀ᶠ X : ℕ in atTop, let d := (gridOrder X).sqrt
      ∃ D : ℕ, ∃ S : Finset ℕ, 2^(d-1) ≤ S.card ∧
        (∀ u ∈ S, X < u ∧ u+1 ≤ 2*X ∧ meshOrder X*(u+1) ≤ (meshOrder X+12)*X ∧
          ByTick (u+1) D ∧ ∀ l ≤ contactTime X, ∀ m, shortcut^[l] u ≠ shortcut^[m] (u+1)) ∧
        (∀ L, (∀ v, ¬EdgePacking X L v) →
          contactTime X < L ∧ (S.filter fun u => ¬ByTick u (L+D+1)).card < d/8) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_atTop.mp meshOrder_tendsto 12,
    graph_time_necessary] with X hx hk hg
  intro d
  obtain ⟨A,q,hq,_,_,S,hs,hu,hv⟩ := contact_family X hx hk
  let D := A+8*q+4*d
  refine ⟨D,S,by rw [hs]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hq 1),
    hu,?_⟩
  intro L hc
  refine ⟨hg L hc,independent_unmerged_bound hc _ ?_ ?_⟩
  · intro u h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hu u ha
    exact ⟨h₁,h₂,h₃,by_contra fun he => hb (edge_transmits_hit h₄ he)⟩
  · intro u ha v hb hn
    exact hv u (mem_filter.mp ha).1 v (mem_filter.mp hb).1 hn L

end FormalDerivativeCollatz.Coupling
