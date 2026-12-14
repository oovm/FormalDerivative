import FormalDerivativeCollatz.PreimageInterval
import Mathlib.Combinatorics.Pigeonhole

/-! Distinct odd targets have disjoint odd predecessor sets. Count the leaves
before grouping by the number of divisions in the ordinary clock. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem odd_preimage_tree {y : ℕ} (hy : Odd y) (hu : y % 3 ≠ 0) (r : ℕ) :
    ∃ t : Finset ℕ, t.card = 2^r ∧ ∀ x ∈ t, ∃ s, PreimageInterval y r s x := by
  classical
  induction r with
  | zero =>
    exact ⟨{y},by simp,fun x hx => by
      rw [mem_singleton.mp hx]; exact ⟨0,PreimageInterval.self hy hu⟩⟩
  | succ r ih =>
    obtain ⟨t,hc,ht⟩ := ih
    have pairs (x : ℕ) (hx : x ∈ t) :
        ∃ u : Finset ℕ, u.card = 2 ∧ ∀ z ∈ u, ∃ a, OddPreimage z x a := by
      obtain ⟨_,hs⟩ := ht x hx
      obtain ⟨z,w,a,b,hz,hw,hne⟩ := odd_preimage_pair hs.odd hs.unit
      refine ⟨{z,w},by simp [hne],?_⟩
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨a,hz⟩
      · exact ⟨b,hw⟩
    choose! u hcard hadm using pairs
    have hd : (t : Set ℕ).PairwiseDisjoint u := by
      intro x hx w hw hne
      apply Finset.disjoint_left.mpr
      intro z hzx hzw
      obtain ⟨_,h⟩ := hadm x hx z hzx
      obtain ⟨_,g⟩ := hadm w hw z hzw
      exact hne (h.unique g).1
    refine ⟨t.biUnion u,?_,?_⟩
    · rw [card_biUnion hd,sum_congr rfl hcard,sum_const,smul_eq_mul,hc,pow_succ]
    · intro z hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      obtain ⟨s,hs⟩ := ht x hx
      obtain ⟨a,ha⟩ := hadm x hx z hz
      exact ⟨a+s,hs.prepend ha⟩

theorem common_preimage_cluster {y : ℕ} (hy : Odd y) (hu : y % 3 ≠ 0) (r : ℕ) :
    ∃ s : ℕ, 2*r ≤ s ∧ s ≤ 7*r ∧ ∃ t : Finset ℕ,
      2^r ≤ (5*r+1)*t.card ∧ ∀ x ∈ t, PreimageInterval y r s x := by
  classical
  obtain ⟨t,hc,ht⟩ := odd_preimage_tree hy hu r
  choose! f hf using ht
  let u := Ico (2*r) (7*r+1)
  have hm : ∀ x ∈ t, f x ∈ u := fun x hx =>
    mem_Ico.mpr ⟨(hf x hx).low,Nat.lt_succ_of_le (hf x hx).high⟩
  have hu' : u.card = 5*r+1 := by unfold u; rw [Nat.card_Ico]; omega
  let k := (2^r-1)/(5*r+1)
  have hk : u.card * k < t.card := by
    rw [hu',hc]
    have := Nat.mul_div_le (2^r-1) (5*r+1)
    have : 0 < (2:ℕ)^r := by positivity
    unfold k
    omega
  obtain ⟨s,hs,hs'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hk
  obtain ⟨hl,hh⟩ := mem_Ico.mp hs
  refine ⟨s,hl,by omega,t.filter (fun x => f x = s),?_,?_⟩
  · have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < 5*r+1)).mp hs'
    rw [Nat.mul_comm (5*r+1)]
    omega
  · intro x hx
    obtain ⟨hx,hfx⟩ := mem_filter.mp hx
    rw [← hfx]
    exact hf x hx

end FormalDerivativeCollatz
