import FormalDerivativeCollatz.CoupledTargetPacking

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem finite_hit_bound (hc : IntegerCollatz) (B : ℕ) :
    ∃ L : ℕ, ∀ x : ℕ, 0 < x → x ≤ B → ∃ l ≤ L, shortcut^[l] x = 1 := by
  classical
  have hh (x : ℕ) (hx : 0 < x) : ∃ l, shortcut^[l] x = 1 := by
    have ht := hc x hx
    unfold HitsOne at ht
    obtain ⟨k,_,_,he,_⟩ :=
      ordinary_first_hit_counts (Nat.find_spec ht) (fun _ h => Nat.find_min ht h)
    exact ⟨k,he⟩
  choose! f hf using hh
  exact ⟨(range (B+1)).sup f,fun x hx h => ⟨f x,le_sup (f := f)
    (mem_range.mpr (Nat.lt_succ_of_le h)),hf x hx⟩⟩

theorem no_packing_of_collatz (hc : IntegerCollatz) {X : ℕ} (hx : 64 ≤ gridOrder X) :
    ∃ L, ∀ u, ¬EdgePacking X L u := by
  obtain ⟨L,hL⟩ := finite_hit_bound hc (2*X)
  have hd : 8 ≤ (gridOrder X).sqrt := Nat.le_sqrt.mpr hx
  refine ⟨L,?_⟩
  intro u h
  obtain ⟨hu,hu',_,hn⟩ := h.1 0 (by omega)
  obtain ⟨l,hl,he⟩ := hL (u 0) (by omega) (by omega)
  obtain ⟨m,hm,hf⟩ := hL (u 0+1) (by omega) hu'
  exact hn l hl m hm (he.trans hf.symm)

/-- It suffices to rule out a finite independent set on arbitrarily remote intervals.
    The cutoff may depend on the interval. -/
theorem collatz_iff_no_packing : IntegerCollatz ↔
    ∀ N : ℕ, ∃ X ≥ N, ∃ L, ∀ u, ¬EdgePacking X L u := by
  constructor
  · intro hc N
    obtain ⟨X,hx,hR⟩ := ((eventually_ge_atTop N).and (gridOrder_eventually 64)).exists
    exact ⟨X,hx,no_packing_of_collatz hc hR⟩
  · intro h
    by_contra hf
    obtain ⟨N,hN⟩ := eventually_atTop.1 (failure_edge_packings hf)
    obtain ⟨X,hx,L,hL⟩ := h N
    obtain ⟨u,hu⟩ := hN X hx
    exact hL u (hu L)

end FormalDerivativeCollatz.Coupling
