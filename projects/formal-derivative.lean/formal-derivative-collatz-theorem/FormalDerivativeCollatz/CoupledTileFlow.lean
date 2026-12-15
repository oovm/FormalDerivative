import FormalDerivativeCollatz.CoupledTilePivot

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- If the old phase disagrees first at depth a and its replacement agrees
    one step further, their jump has exactly depth a. The measurements use
    the same odd denominator and the same actual state. -/
theorem tile_phase_jump {z old new : ℤ} {a : ℕ}
    (ho : (2:ℤ)^a ∣ z - old) (he : ¬ (2:ℤ)^(a+1) ∣ z - old)
    (hn : (2:ℤ)^(a+1) ∣ z - new) :
    (2:ℤ)^a ∣ old - new ∧ ¬ (2:ℤ)^(a+1) ∣ old - new := by
  refine ⟨?_,fun h => he ?_⟩
  · simpa using dvd_sub (dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ a)) hn) ho
  · simpa using dvd_sub hn h

/-- A set of rows with a unique least binary order cannot be closed under
    a cancellation flow modulo the next power of two. No sign condition on
    the weights or non-overlap assumption on the cancellations is needed. -/
theorem tile_flow_crossing {n i a : ℕ} (f : ℕ → ℤ) (w : ℕ → ℕ → ℤ)
    (hanti : ∀ u ≤ n, ∀ v ≤ n, w u v = -w v u)
    (hrow : ∀ u ≤ n, (2:ℤ)^(a+1) ∣ f u - ∑ v ∈ range (n+1), w u v)
    (hi : ¬ (2:ℤ)^(a+1) ∣ f i)
    (hl : ∀ j, i < j → j ≤ n → (2:ℤ)^(a+1) ∣ f j)
    (I : Finset ℕ) (hm : i ∈ I) (hs : I ⊆ Icc i n) :
    ∃ u ∈ I, ∃ v ≤ n, v ∉ I ∧ w u v ≠ 0 := by
  by_contra! h
  have hle : ∀ u ∈ I, u ≤ n := fun u hu => (mem_Icc.mp (hs hu)).2
  have hzero : (∑ u ∈ I, ∑ v ∈ I, w u v) = 0 := by
    have he : (∑ u ∈ I, ∑ v ∈ I, w u v) = -(∑ u ∈ I, ∑ v ∈ I, w u v) := by
      conv => rhs; rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
        hanti u (hle u hu) v (hle v hv)
    omega
  have ht : (2:ℤ)^(a+1) ∣ ∑ u ∈ I, (f u - ∑ v ∈ I, w u v) := by
    apply Finset.dvd_sum
    intro u hu
    have hw : ∑ v ∈ I, w u v = ∑ v ∈ range (n+1), w u v := by
      apply sum_subset (fun v hv => mem_range.mpr (Nat.lt_succ_of_le (hle v hv)))
      exact fun v hv hvi => h u hu v (Nat.le_of_lt_succ (mem_range.mp hv)) hvi
    rw [hw]
    exact hrow u (hle u hu)
  rw [sum_sub_distrib,hzero,sub_zero] at ht
  have hr : (2:ℤ)^(a+1) ∣ ∑ u ∈ I.erase i, f u := by
    apply Finset.dvd_sum
    intro u hu
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    exact hl u (lt_of_le_of_ne (mem_Icc.mp (hs hu)).1 (Ne.symm hne)) (hle u hu)
  rw [← add_sum_erase I f hm] at ht
  exact hi (by simpa using dvd_sub ht hr)

/-- Grow the reachable set one vertex at a time. Starting at i, every
    possible terminal set in [i,n] has a way out, so at most n-i+1 edges
    suffice to hit a strictly earlier vertex. Record both clocks together. -/
theorem tile_clock_path {G : Type*} [AddCommGroup G] {i n : ℕ} (t : ℕ → G)
    (S : Set G) (hin : i ≤ n)
    (h : ∀ I : Finset ℕ, i ∈ I → I ⊆ Icc i n →
      ∃ u ∈ I, ∃ v ≤ n, v ∉ I ∧ t v - t u ∈ S) :
    ∃ j < i, ∃ l : List G, l.length ≤ n-i+1 ∧ (∀ z ∈ l, z ∈ S) ∧
      l.sum = t j - t i := by
  classical
  by_contra! hn
  have grow : ∀ k ≤ n-i+1, ∃ I : Finset ℕ, i ∈ I ∧ I ⊆ Icc i n ∧ I.card = k+1 ∧
      ∀ u ∈ I, ∃ l : List G, l.length ≤ k ∧ (∀ z ∈ l, z ∈ S) ∧ l.sum = t u - t i := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{i},by simp,by simp [hin],by simp,?_⟩
      intro u hu
      obtain rfl := mem_singleton.mp hu
      exact ⟨[],by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨I,hi,hs,hc,hp⟩ := ih (by omega)
      obtain ⟨u,hu,v,hv,hout,he⟩ := h I hi hs
      obtain ⟨l,hl,hS,ht⟩ := hp u hu
      let l' := (t v - t u) :: l
      have hl' : l'.length ≤ k+1 := by simpa [l'] using hl
      have hS' : ∀ z ∈ l', z ∈ S := by simpa [l'] using And.intro he hS
      have ht' : l'.sum = t v - t i := by simp [l',ht]
      have hiv : i ≤ v := by
        by_contra! hlt
        exact hn v hlt l' (hl'.trans hk) hS' ht'
      refine ⟨insert v I,mem_insert_of_mem hi,insert_subset (mem_Icc.mpr ⟨hiv,hv⟩) hs,
        by rw [card_insert_of_notMem hout,hc],?_⟩
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨l',hl',hS',ht'⟩
      obtain ⟨l₁,h₁,h₂,h₃⟩ := hp w hw
      exact ⟨l₁,Nat.le_succ_of_le h₁,h₂,h₃⟩
  obtain ⟨I,_,hs,hc,_⟩ := grow (n-i+1) le_rfl
  have he := card_le_card hs
  rw [Nat.card_Icc] at he
  omega

end FormalDerivativeCollatz.Coupling
