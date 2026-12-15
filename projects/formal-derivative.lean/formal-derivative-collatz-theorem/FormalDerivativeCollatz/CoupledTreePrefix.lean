import FormalDerivativeCollatz.CoupledTreeDecode

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Only one distinct odd input can have its even alternative anywhere
on this same trajectory, regardless of how many times it is visited. -/
theorem internal_fork_eq {x i j : ℕ}
    (hoi : shortcut^[i] x % 2 = 1) (hoj : shortcut^[j] x % 2 = 1)
    (hwi : 3*shortcut^[i] x+1 ∈ Set.range (fun t : ℕ => shortcut^[t] x))
    (hwj : 3*shortcut^[j] x+1 ∈ Set.range (fun t : ℕ => shortcut^[t] x)) :
    shortcut^[i] x = shortcut^[j] x := by
  obtain ⟨a, ha, he⟩ := orbit_fork_exception hoi hwi
  obtain ⟨b, hb, hg⟩ := orbit_fork_exception hoj hwj
  have eq := orbit_gate_unique ha hb
  subst b
  have hl := he.symm.trans hg
  rw [iterate_succ_apply', iterate_succ_apply'] at hl
  exact odd_predecessor_inj hoi hoj hl

/-- The source clock may be arbitrarily large. Discard the last 5r
positions and at most one internal fork before decoding the shifted values. -/
theorem finite_fork_count {x n : ℕ} {A : Finset ℕ} {v a : ℕ → ℕ}
    (h : Set.InjOn (fun t => shortcut^[t] x) (Set.Iio n))
    (ha : ∀ i ∈ A, i < n ∧ shortcut^[i] x % 2 = 1 ∧
      shortcut^[a i] (v i) = 3*shortcut^[i] x+1)
    (r : ℕ) (hu : ∀ i ∈ A, v i < 32^r) :
    A.card ≤ 31^r + 2*27^r*(5*r+1) + 5*r + 1 := by
  classical
  let S := Set.range (fun t : ℕ => shortcut^[t] x)
  let B := A.filter fun i => i+5*r < n
  let C := B.filter fun i => 3*shortcut^[i] x+1 ∉ S
  have hb : B ⊆ A := filter_subset _ _
  have hc : C ⊆ B := filter_subset _ _
  have htail : A \ B ⊆ Ico (n-5*r) n := by
    intro i hi
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hi
    have hh : ¬ i+5*r < n := fun hlt => hn (mem_filter.mpr ⟨hm,hlt⟩)
    exact mem_Ico.mpr ⟨by omega, (ha i hm).1⟩
  have ht := card_le_card htail
  rw [Nat.card_Ico] at ht
  have hg : (B \ C).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hni⟩ := mem_sdiff.mp hi
    obtain ⟨hj, hnj⟩ := mem_sdiff.mp hj
    have hwi : 3*shortcut^[i] x+1 ∈ S := by
      by_contra h'
      exact hni (mem_filter.mpr ⟨hi,h'⟩)
    have hwj : 3*shortcut^[j] x+1 ∈ S := by
      by_contra h'
      exact hnj (mem_filter.mpr ⟨hj,h'⟩)
    obtain ⟨hli, hoi, _⟩ := ha i (hb hi)
    obtain ⟨hlj, hoj, _⟩ := ha j (hb hj)
    exact h (Set.mem_Iio.mpr hli) (Set.mem_Iio.mpr hlj) (internal_fork_eq hoi hoj hwi hwj)
  have decode (k : ℕ) (hk : k ≤ 5*r) (i : ℕ) (hi : i ∈ C) (j : ℕ) (hj : j ∈ C)
      (he : shortcut^[k] (v i) = shortcut^[k] (v j)) (hl : min (a i) k = min (a j) k) :
      i = j := by
    obtain ⟨_, hoi, hei⟩ := ha i (hb (hc hi))
    obtain ⟨_, hoj, hej⟩ := ha j (hb (hc hj))
    have hi' : i+5*r < n := (mem_filter.mp (hc hi)).2
    have hj' : j+5*r < n := (mem_filter.mp (hc hj)).2
    exact off_fork_decode h (by omega : i+k < n) (by omega : j+k < n)
      hoi hoj (mem_filter.mp hi).2 (mem_filter.mp hj).2 hei hej he hl
  have hv : Set.InjOn v C := fun i hi j hj he => decode 0 (by omega) i hi j hj he (by simp)
  have H := shift_label_count r (fun i hi => hu i (hb (hc hi))) hv (decode (5*r) le_rfl)
  have := card_sdiff_add_card_eq_card hc
  have h' := card_sdiff_add_card_eq_card hb
  omega

end FormalDerivativeCollatz.Coupling
