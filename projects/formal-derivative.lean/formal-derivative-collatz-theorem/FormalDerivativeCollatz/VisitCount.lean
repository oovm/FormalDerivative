import FormalDerivativeCollatz.ShortcutEnvelope
import FormalDerivativeCollatz.BranchMoment

/-!
# 同一轨道在每个高度截点以内最多访问多少个整数

高奇步数由完整二进剩余系的权重和限制；低奇步数由同一时间平移后的
不同终点限制。后一个条件既适用于不重复轨道，也适用于环上的不同点。
-/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem many_odd_card (s : Finset ℕ) (r : ℕ) (hs : s ⊆ range (32^r))
    (ho : ∀ n ∈ s, 3*r ≤ oddSteps (5*r) n) :
    s.card ≤ 31 ^ r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8 ^ r by positivity)
  calc
    _ = ∑ _n ∈ s, 2 ^ (3*r) := by rw [pow_mul]; simp
    _ ≤ ∑ n ∈ s, 2 ^ oddSteps (5*r) n :=
      sum_le_sum fun n hn => Nat.pow_le_pow_right (by decide) (ho n hn)
    _ ≤ ∑ n ∈ range (2 ^ (5*r)), 2 ^ oddSteps (5*r) n := by
      apply sum_le_sum_of_subset
      rw [pow_mul]
      exact hs
    _ = 3 ^ (5*r) := branch_weight_sum _
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

theorem shortcut_visit_bound (s : Finset ℕ) (r : ℕ) (hs : s ⊆ range (32^r))
    (hi : Set.InjOn (shortcut^[5*r]) (s : Set ℕ)) :
    s.card ≤ 3 * 31 ^ r := by
  let t := s.filter fun n => oddSteps (5*r) n ≤ 3*r
  have ht : t ⊆ s := filter_subset _ _
  have hlow : t.card ≤ 2 * 27 ^ r := by
    have hm : t.image (shortcut^[5*r]) ⊆ range (2 * 27 ^ r) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (shortcut_small_of_few_odd (mem_range.mp (hs (ht hn)))
        (mem_filter.mp hn).2)
    have H := card_le_card hm
    rw [card_image_of_injOn (hi.mono (show (t : Set ℕ) ⊆ ↑s from ht)),card_range] at H
    exact H
  have hhigh := many_odd_card (s \ t) r (sdiff_subset.trans hs) (by
    intro n hn
    obtain ⟨hm,hnt⟩ := mem_sdiff.mp hn
    exact le_of_not_ge (fun h => hnt (mem_filter.mpr ⟨hm,h⟩)))
  have hcard := card_sdiff_add_card_eq_card ht
  have hp : 27 ^ r ≤ (31 : ℕ) ^ r := Nat.pow_le_pow_left (by decide) r
  omega

end FormalDerivativeCollatz
