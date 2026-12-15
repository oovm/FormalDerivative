import FormalDerivativeCollatz.CoupledCover

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

def unitParents (y : ℕ) : List ℕ :=
  [y/3, y/9, y/27, y/81, y/108, y/324, y/324, y/972, y/972, y/2916,
   (9*y+1)/1024, (9*y+1)/2048, (9*y+1)/4096, (9*y+1)/8192,
   (9*y+1)/16384, (9*y+1)/32768]

theorem ticket_parent {u y : ℕ} (h : Ticket u y) : u ∈ unitParents y := by
  unfold Ticket at h
  simp only [unitParents,List.mem_cons,List.not_mem_nil,or_false]
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega

def changeParents (y : ℕ) : List ℕ :=
  y :: (unitParents y).flatMap (fun u => [u,u/4,u/8,u/64])

theorem triple_to_outward (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1)
    (hd : tripleDiff P x ≠ 0) :
    ∃ y, y%2 = 1 ∧ Outward P y ∧ x ∈ changeParents y ∧ x ≤ y ∧ y ≤ 258511*x := by
  have hn : ¬(P x ↔ P (3*x)) := fun h =>
    hd (sub_eq_zero.mpr (orbitBit_eq_iff.mpr h))
  by_cases ht : P x
  · exact ⟨x,hx,⟨ht,fun h => hn (iff_of_true ht h)⟩,List.mem_cons_self,le_rfl,by omega⟩
  have h3 : P (3*x) := by
    by_contra h
    exact hn (iff_of_false ht h)
  obtain ⟨u,y,hu,hy,hw⟩ := reverse_to_outward hp hx h3 ht
  obtain ⟨ho,hl,hr⟩ := ticket_bounds (u := u) (by omega) hy
  refine ⟨y,ho,hw,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨u,ticket_parent hy,?_⟩)),
    by omega,by omega⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def jumpParents (y : ℕ) : Finset ℕ :=
  ((changeParents y).flatMap pairParents).toFinset

theorem jump_parents_bound (y : ℕ) : (jumpParents y).card ≤ 780 := by
  have h (l : List ℕ) : (l.flatMap pairParents).length = l.length * 12 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have hz : (pairParents a).length = 12 := rfl
      omega
  apply (List.toFinset_card_le _).trans
  have h₄ (l : List ℕ) :
      (l.flatMap (fun u => [u,u/4,u/8,u/64])).length = l.length * 4 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp
      omega
  rw [h,changeParents,List.length_cons,h₄,show (unitParents y).length = 16 by rfl]

theorem jump_to_outward (hp : OrbitInvariant P) {k : ℕ} (hk : pairJump P k ≠ 0) :
    ∃ y, y%2 = 1 ∧ Outward P y ∧ k ∈ jumpParents y ∧
      k+1 ≤ 14*y ∧ y ≤ 1551066*(k+1) := by
  obtain ⟨x,hx,hm,hd⟩ := pair_to_triple hp hk
  obtain ⟨y,hy,hw,hp',hl,hr⟩ := triple_to_outward hp hx hd
  obtain ⟨h₁,h₂⟩ := pair_scale hx hm
  exact ⟨y,hy,hw,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x,hp',hm⟩),by omega,by omega⟩

open scoped Classical in
/-- The estimate holds for every band, without choosing its endpoints after the witnesses. -/
theorem jump_band_bound (hp : OrbitInvariant P) (L N : ℕ) :
    ((range N).filter (fun k => L ≤ k+1 ∧ pairJump P k ≠ 0)).card ≤
      ((Icc 1 (1551066*N)).filter (fun y => L ≤ 14*y ∧ y%2 = 1 ∧ Outward P y)).card * 780 := by
  classical
  let W := (Icc 1 (1551066*N)).filter (fun y => L ≤ 14*y ∧ y%2 = 1 ∧ Outward P y)
  apply le_trans _ (card_biUnion_le_card_mul W jumpParents 780 (fun y _ => jump_parents_bound y))
  apply card_le_card
  intro k hk
  obtain ⟨hk,hl,hd⟩ := mem_filter.mp hk
  obtain ⟨y,hy,hw,hm,h₁,h₂⟩ := jump_to_outward hp hd
  have := mem_range.mp hk
  exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    by omega,hy,hw⟩,hm⟩

end FormalDerivativeCollatz.Coupling
