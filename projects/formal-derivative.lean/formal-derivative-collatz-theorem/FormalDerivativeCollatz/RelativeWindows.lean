import FormalDerivativeCollatz.WindowScales

/-! Test the relative frequency of whole intervals of counterexamples.
One freely chosen cutoff per dyadic scale suffices, on any set of scales
of positive upper density uniform in the requested ratio. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def MissesOne (n : ℕ) : Prop := ¬ HitsOne n

theorem missesOne_invariant : OrbitInvariant MissesOne :=
  fun n => not_congr (hitsOne_iff_iterate n 1).symm

noncomputable def sparseIndices (P : ℕ → Prop) (m R n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter fun j => ∃ N : ℕ, 2^j ≤ N ∧ N ≤ 2^(j+1) ∧
    R * (oddWindows P m N).card ≤ (windows P 0 N).card

theorem sparse_index_bound {P : ℕ → Prop} {m R a n : ℕ}
    (ha : 0 < (windows P 0 (2^a)).card) :
    (sparseIndices P m (R+1) n).card ≤ a + (thinScales P m R a n).card := by
  classical
  have hsub : sparseIndices P m (R+1) n ⊆ range a ∪
      (thinScales P m R a n).image (fun i => a+i) := by
    intro j hj
    obtain ⟨hj',N,hl,hu,he⟩ := mem_filter.mp hj
    by_cases h : j < a
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    refine mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,rfl⟩)
    · have := mem_range.mp hj'
      omega
    have hp := ha.trans_le (card_le_card (window_mono (P := P) (m := 0)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a i)).trans hl)))
    have hlt : R * (oddWindows P m N).card < (windows P 0 N).card := by
      rw [Nat.succ_mul] at he
      by_cases hz : (oddWindows P m N).card = 0
      · rw [hz,mul_zero]; exact hp
      omega
    exact (Nat.mul_le_mul_left _ (odd_window_mono hl)).trans_lt
      (hlt.trans_le (card_le_card (window_mono hu)))
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rwa [card_range] at hc

theorem invariant_frequent_windows {P : ℕ → Prop} (hP : OrbitInvariant P)
    {x : ℕ} (hx : 0 < x) (hp : P x) (m q : ℕ) :
    ∃ R B : ℕ, ∀ n > B, q * (sparseIndices P m R n).card < n := by
  obtain ⟨K,L,_,_,h⟩ := invariant_thin_scales m
  have hpos : 0 < (windows P 0 (2^x)).card :=
    card_pos.mpr ⟨x,mem_single_window.mpr ⟨hx,(Nat.lt_pow_self (by decide : 1 < 2)).le,hp⟩⟩
  let a := x+K
  let t := (K+1)*(2*q)
  let R := 2^t*L
  refine ⟨R+1,2*q*a+(a+1),fun n hn => ?_⟩
  have ha : 0 < (windows P 0 (2^a)).card := hpos.trans_le (card_le_card
    (window_mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))
  have hs := sparse_index_bound (P := P) (m := m) (R := R) (n := n) ha
  have ht := h P hP x hpos t n
  change (K+1)*(2*q) * (thinScales P m R a n).card ≤ (K+1)*(x+n+(K+1)) at ht
  rw [mul_assoc] at ht
  have hd := Nat.le_of_mul_le_mul_left ht (by omega : 0 < K+1)
  have he := Nat.mul_le_mul_left (2*q) hs
  rw [mul_add, mul_assoc 2 q (sparseIndices P m (R+1) n).card] at he
  unfold a at *
  omega

/-- The segment length is m+1. The density 1/q is independent of R,
but the good indices and the chosen cutoffs may depend on R. -/
theorem integerCollatz_iff_sparse_windows :
    IntegerCollatz ↔ ∃ m q : ℕ, 0 < q ∧ ∀ R B : ℕ, ∃ n > B,
      n ≤ q * (sparseIndices MissesOne m R n).card := by
  classical
  constructor
  · intro hall
    refine ⟨1,1,by decide,fun R B => ⟨B+1,by omega,?_⟩⟩
    have hempty (N : ℕ) : oddWindows MissesOne 1 N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hp,_,hbad⟩ := mem_windows.mp (mem_filter.mp hy).1
      exact hbad 0 (by decide) (hall y hp)
    have hs : range (B+1) ⊆ sparseIndices MissesOne 1 R (B+1) := by
      intro j hj
      exact mem_filter.mpr ⟨hj,2^j,le_rfl,Nat.pow_le_pow_right (by decide) (by omega),
        by rw [hempty,card_empty,mul_zero]; omega⟩
    simpa using card_le_card hs
  · rintro ⟨m,q,_,h⟩
    intro x hx
    by_contra hp
    obtain ⟨R,B,hR⟩ := invariant_frequent_windows missesOne_invariant hx hp m q
    obtain ⟨n,hn,he⟩ := h R B
    exact (hR n hn).not_ge he

end FormalDerivativeCollatz
