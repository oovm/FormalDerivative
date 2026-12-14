import FormalDerivativeCollatz.TailMinimum
import FormalDerivativeCollatz.PreimageCluster

/-! Pad each odd leaf with divisions by two. The odd part remembers the
leaf, so the whole binary tree can be synchronized without collisions. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

structure CommonMinimum (y r n : ℕ) : Prop where
  left : 2^(7*r) * (y-1) ≤ 3^r * (n-1)
  right : 3^r * n ≤ 2^(7*r) * y
  endpoint : ordinary^[8*r] n = y
  count : ordinaryOdds (8*r) n = r
  lower : ∀ j, y ≤ ordinary^[j] n

theorem PreimageInterval.synchronize {y r s x : ℕ} (h : PreimageInterval y r s x)
    (hy : ∀ j, y ≤ ordinary^[j] y) :
    CommonMinimum y r (2^(7*r-s)*x) := by
  let b := 7*r-s
  have hh := h.high
  have hb : 7*r = b+s := by unfold b; omega
  have ht : 8*r = b+(s+r) := by omega
  change CommonMinimum y r (2^b*x)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hp : 2^b*(x-1) ≤ 2^b*x-1 := by
      rw [Nat.mul_sub,Nat.mul_one]
      have : 0 < 2^b := by positivity
      omega
    calc
      _ = 2^b * (2^s * (y-1)) := by rw [hb,pow_add,mul_assoc]
      _ ≤ 2^b * (3^r * (x-1)) := Nat.mul_le_mul_left _ h.left
      _ = 3^r * (2^b * (x-1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  · calc
      _ = 2^b * (3^r*x) := by ac_rfl
      _ ≤ 2^b * (2^s*y) := Nat.mul_le_mul_left _ h.right
      _ = _ := by rw [hb,pow_add,mul_assoc]
  · rw [ht,add_comm,iterate_add_apply,ordinary_even_run,h.endpoint]
  · rw [ht,ordinaryOdds_concat,even_run_count,ordinary_even_run,h.count,zero_add]
  · intro j
    by_cases hj : j ≤ b
    · exact (h.floor 0 (by omega)).trans (ordinary_even_lower b x j hj)
    rw [← Nat.sub_add_cancel (by omega : b ≤ j),iterate_add_apply,ordinary_even_run]
    by_cases hk : j-b ≤ s+r
    · exact h.floor _ hk
    rw [← Nat.sub_add_cancel (by omega : s+r ≤ j-b),iterate_add_apply,h.endpoint]
    exact hy _

theorem synchronized_minimum_cluster {y : ℕ} (ho : Odd y) (hu : y % 3 ≠ 0)
    (hy : ∀ j, y ≤ ordinary^[j] y) (r : ℕ) :
    ∃ t : Finset ℕ, t.card = 2^r ∧ ∀ n ∈ t, CommonMinimum y r n := by
  classical
  obtain ⟨t,hc,ht⟩ := odd_preimage_tree ho hu r
  choose! f hf using ht
  let g := fun x => 2^(7*r-f x)*x
  have hi : Set.InjOn g (↑t : Set ℕ) := by
    intro x hx z hz he
    exact odd_successor_unique (b := 7*r-f x) (d := 7*r-f z)
      (hf x hx).odd (hf z hz).odd he
  refine ⟨t.image g,by rw [card_image_of_injOn hi,hc],?_⟩
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact (hf x hx).synchronize hy

theorem escape_minimum_cluster {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) {H : ℕ} (hH : x 0 < H) :
    ∃ i, H ≤ x i ∧ 2*x i < 3*H ∧ ∀ r, ∃ t : Finset ℕ,
      t.card = 2^r ∧ ∀ n ∈ t, CommonMinimum (x i) r n := by
  obtain ⟨i,hl,hu,hm,hf⟩ := escape_tail_minimum h ho hi hH
  exact ⟨i,hl,hu,synchronized_minimum_cluster (ho i) hm hf⟩

end FormalDerivativeCollatz
