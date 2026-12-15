import FormalDerivativeCollatz.CoupledContactGap

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

def ByTick (x D : ℕ) : Prop := ∃ j ≤ D, shortcut^[j] x = 1

theorem edge_transmits_hit {u L D : ℕ} (hh : ByTick (u+1) D)
    (he : ¬UnmergedEdge L u) : ByTick u (L+D+1) := by
  obtain ⟨j,hj,hj'⟩ := hh
  unfold UnmergedEdge at he
  push Not at he
  obtain ⟨l,hl,m,_,hm⟩ := he
  have ha (k : ℕ) : shortcut^[2*k+j] (u+1) = 1 := by
    induction k with
    | zero => simpa using hj'
    | succ k ih =>
      rw [Nat.mul_succ,add_comm (2*k),add_assoc,iterate_add_apply,ih]
      rfl
  let k := (m-j+1)/2
  refine ⟨2*k+j-m+l,by unfold k; omega,?_⟩
  rw [iterate_add_apply,hm,← iterate_add_apply,Nat.sub_add_cancel (by unfold k; omega)]
  exact ha k

theorem independent_unmerged_bound {X L : ℕ} (hc : ∀ u, ¬EdgePacking X L u) (S : Finset ℕ)
    (hp : ∀ x ∈ S, X < x ∧ x+1 ≤ 2*X ∧ meshOrder X*(x+1) ≤ (meshOrder X+12)*X ∧
      UnmergedEdge L x)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬HighContact (gridOrder X) L x y) :
    S.card < (gridOrder X).sqrt/8 := by
  by_contra! h
  let u := fun i => if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have hu (i : ℕ) (hi : i < (gridOrder X).sqrt/8) : u i ∈ S := by
    dsimp [u]
    rw [dif_pos (hi.trans_le h)]
    exact orderEmbOfFin_mem _ _ _
  refine hc u ⟨fun i hi => hp _ (hu i hi),?_⟩
  intro i hi j hj hij
  refine hs _ (hu i hi) _ (hu j hj) ?_
  dsimp [u]
  rw [dif_pos (hi.trans_le h),dif_pos (hj.trans_le h)]
  exact fun he => hij (congrArg Fin.val ((S.orderEmbOfFin rfl).injective he))

theorem highContact_symm {R L u v : ℕ} (h : HighContact R L u v) : HighContact R L v u := by
  obtain ⟨x,y,l,m,hx,hy,hl,hm,ha,hb,ht,he⟩ := h
  exact ⟨y,x,m,l,hy,hx,hm,hl,hb,ha,by omega,he.symm⟩

theorem no_packing_few_late {X L D : ℕ} (hr : 1 ≤ gridOrder X)
    (hc : ∀ u, ¬EdgePacking X L u) (S : Finset ℕ)
    (hp : ∀ x ∈ S, X < x ∧ x+1 ≤ 2*X ∧ meshOrder X*(x+1) ≤ (meshOrder X+12)*X ∧
      ByTick (x+1) D)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x < y → x+1 < y ∧
      y+1 ≤ 2^(9*gridOrder X)*(y-(x+1)) ∧ 4*2^(gridOrder X).sqrt*(y+1-x) ≤ x) :
    (S.filter fun x => ¬ByTick x (L+D+1)).card < (gridOrder X).sqrt/8 := by
  apply independent_unmerged_bound hc
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp x ha
    exact ⟨h₁,h₂,h₃,by_contra fun h => hb (edge_transmits_hit h₄ h)⟩
  · intro x hx y hy hne
    have aux (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) (h : u < v) :
        ¬HighContact (gridOrder X) L u v := by
      obtain ⟨ha,hb,hc'⟩ := hs u hu v hv h
      exact no_contact_of_gap hr (Nat.zero_lt_of_lt (hp u hu).1) ha hb hc'
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    rcases hne.lt_or_gt with h|h
    · exact aux x hx' y hy' h
    · exact fun he => aux y hy' x hx' h (highContact_symm he)

end FormalDerivativeCollatz.Coupling
