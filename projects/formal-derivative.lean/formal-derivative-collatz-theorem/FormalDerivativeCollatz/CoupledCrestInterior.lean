import FormalDerivativeCollatz.CoupledCrestSum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1800000

/-- 左端 b 时刻以前开始的奇步串至迟在下标 2b+d 结束。
只用真实奇步串起点的二进位数，允许整个初始段都是奇步。 -/
theorem oddTail_local {x d b t : ℕ} (hu : x < 2^d) (ht : 2*b+d < t) :
    b < t - oddTail x t := by
  obtain ⟨p,w,hp,_,hw,_⟩ := oddTail_start x t
  have hl := shortcut_binary_height hu p
  have hv : 2^oddTail x t ≤ shortcut^[p] x+1 :=
    Nat.le_of_dvd (by omega) ⟨w,hw⟩
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^oddTail x t ≤ 2^(d+p) by omega)
  omega

/-- 只数在窗口内部开始、结束并在除二前追平全局纪录的实际奇步。
下标 t 是除二前的时刻，t+1 才是出口访问时刻。 -/
noncomputable def innerCrest (x b n : ℕ) : ℕ :=
  ∑ t ∈ range n, if b < t-oddTail x t then crestPay x t else 0

theorem crestSum_split_inner {x d : ℕ} (hu : x < 2^d) (b n : ℕ) :
    crestSum x n ≤ 3*(2*b+d+1)+innerCrest x b n := by
  classical
  let c := 2*b+d+1
  have aux : crestSum x n ≤ crestSum x c + innerCrest x b n := by
    by_cases hn : n ≤ c
    · exact (crestSum_mono x hn).trans (Nat.le_add_right _ _)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ n by omega)
    unfold crestSum innerCrest
    rw [sum_range_add (crestPay x) c r,
      sum_range_add (fun t => if b < t-oddTail x t then crestPay x t else 0) c r]
    apply Nat.add_le_add_left
    refine le_trans ?_ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro i _
    have hl := oddTail_local (b := b) (t := c+i) hu (by unfold c; omega)
    simp only [hl,ite_true,le_refl]
  exact aux.trans (Nat.add_le_add_right (crestSum_bound x c) _)

/-- 先扣除所有可能跨过左界的奇步串，再要求全程纪录不重置。
这里不对开始时刻 b 取极限。 -/
theorem miss_innerCrest {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (b n : ℕ) :
    n < 345*d+129*(2*b+d+1)+43*innerCrest x b n := by
  have := miss_crestSum hx hn hd hu n
  have := crestSum_split_inner hu b n
  omega

/-- 在原有几何窗口中，完全落在内部的纪录末段得分严格超过左端下标。
这是得分之和，并非不同出口个数。 -/
theorem miss_innerCrest_window {x d b : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (hb : 3*(d+1) ≤ b) :
    b < innerCrest x b (b+345*(d+b)) := by
  have := miss_innerCrest hx hn hd hu b (b+345*(d+b))
  omega

/-- 选出的纪录、实际奇步和出口三者在同一条轨道上，末段严格在 b 之后。 -/
theorem miss_innerCrest_visit {x d b : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (hb : 3*(d+1) ≤ b) :
    ∃ t, b < t-oddTail x t ∧ t+1 ≤ b+345*(d+b) ∧ 2 ≤ oddTail x t ∧
      WeightedHigh x t ∧ SectionExit (shortcut^[t+1] x) ∧ shortcut^[t+1] x % 9 = 4 := by
  classical
  have h := miss_innerCrest_window hx hn hd hu hb
  by_contra! he
  have hz : innerCrest x b (b+345*(d+b)) = 0 := by
    apply sum_eq_zero
    intro t ht
    have hl := mem_range.mp ht
    split
    · next hp =>
        apply Nat.eq_zero_of_not_pos
        intro hr
        obtain ⟨hw,hy,hk⟩ := (crestPay_pos_iff x t).mp hr
        have ha : 0 < earned x t := by
          simpa only [crestPay,hw,ite_true] using hr
        have hm := (exitWeight_pos_iff _).mp (ha.trans_le (earned_le_weight x t))
        exact he t hp (by omega) hk hw hy hm.2
    · rfl
  omega

end FormalDerivativeCollatz.Coupling
