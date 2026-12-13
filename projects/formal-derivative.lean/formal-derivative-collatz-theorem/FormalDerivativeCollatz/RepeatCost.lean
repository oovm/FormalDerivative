import FormalDerivativeCollatz.BranchBlock
import FormalDerivativeCollatz.OrbitBudget

/-!
# 重复分支对同一前缀偏导的要求

从两个起点中选数值较大者。二进同余给出其高度下界，奇数间距控制
到达该点前的加一修正。指数和分别对应重复的窗口与到达该点的前缀。
-/

namespace FormalDerivativeCollatz

open Finset

/-- 两个起点不同而分支词相同，必有一个起点此前的输入偏导足够大。
所用时刻就是这两处之一；不要求窗口本身位于互异前缀以内。 -/
theorem repeated_block_multiplier (x a : ℕ → ℕ)
    (h : ∀ k, 2 ^ a k * x (k + 1) = 3 * x k + 1)
    (ho : ∀ k, Odd (x k) ∧ 1 < x k)
    {i j r : ℕ} (hr : 0 < r) (hne : i ≠ j)
    (hi : Set.InjOn x ↑(range (max i j + 1)))
    (he : branchBlock a i r = branchBlock a j r) :
    ∃ t, (t = i ∨ t = j) ∧
      (2 ^ (∑ k ∈ range t, a k) * 2 ^ ((branchBlock a i r).sum + 1)) ^ 6 <
        (1 + 2 * t) * (3 ^ t * x 0) ^ 6 := by
  have oi : ∀ k, Odd (x k) := fun k => (ho k).1
  have hxi : i ∈ range (max i j + 1) := mem_range.mpr (by omega)
  have hxj : j ∈ range (max i j + 1) := mem_range.mpr (by omega)
  have hneq : x i ≠ x j := fun e => hne (hi hxi hxj e)
  have hlarge : ∃ t, (t = i ∨ t = j) ∧ 2 ^ ((branchBlock a i r).sum + 1) < x t := by
    rcases lt_or_gt_of_ne hneq with hl | hl
    · have hg := (branchBlock_separation x a h oi hr he hl).1
      have := (ho i).2
      exact ⟨j, Or.inr rfl, by omega⟩
    · have hg := (branchBlock_separation x a h oi hr he.symm hl).1
      have := (ho j).2
      refine ⟨i, Or.inl rfl, ?_⟩
      rw [he]
      omega
  obtain ⟨t, ht, hx⟩ := hlarge
  have htmax : t ≤ max i j := by omega
  have htinj : Set.InjOn x ↑(range t) := hi.mono (by
    intro k hk
    have := mem_range.mp hk
    exact mem_range.mpr (by omega))
  have hb := orbit_correction_bound x a t 1 (fun k _ => h k) (fun k _ => ho k) htinj
  rw [one_mul] at hb
  refine ⟨t, ht, lt_of_lt_of_le ?_ hb⟩
  exact Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos _)) (by decide)

end FormalDerivativeCollatz
