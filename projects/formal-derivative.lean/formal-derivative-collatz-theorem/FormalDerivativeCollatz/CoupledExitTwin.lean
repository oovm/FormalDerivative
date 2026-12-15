import FormalDerivativeCollatz.CoupledExitGap

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 若 3x+1 也是出口，它在第一步就与 x 汇合，以相同的步数
首次抵达同一出口。 -/
theorem OddExitRun.twin {x k : ℕ} (h : OddExitRun x k) (hy : SectionExit (3*x+1)) :
    NextSectionExit (3*x+1) (k+1) ∧ shortcut^[k+1] (3*x+1) = shortcut^[k+1] x := by
  have ho : x%2 = 1 := h.odd 0 (by have := h.length; omega)
  have hs : shortcut (3*x+1) = shortcut x := by
    simp only [shortcut,show (3*x+1)%2 = 0 by omega,ho,if_true,one_ne_zero,if_false]
  have eq (j : ℕ) (hj : 0 < j) : shortcut^[j] (3*x+1) = shortcut^[j] x := by
    cases j with
    | zero => omega
    | succ j => rw [iterate_succ_apply,iterate_succ_apply,hs]
  have hn := h.adjacent.1
  refine ⟨⟨hy,by omega,?_,?_⟩,eq _ (by omega)⟩
  · intro j hj ht
    rw [eq j hj]
    exact hn.2.2.1 j hj ht
  rw [eq _ (by omega)]
  exact hn.2.2.2

/-- 对最小可能的竞争来源，连续五个奇步恰为共同升高的门槛。 -/
theorem OddExitRun.threshold {x k : ℕ} (h : OddExitRun x k) :
    (k ≤ 4 → shortcut^[k+1] x < 3*x+1) ∧ (5 ≤ k → 3*x+1 < shortcut^[k+1] x) := by
  obtain ⟨w,hw,he,ho,_⟩ := h.factor
  have hk := h.length
  constructor
  · intro hl
    generalize shortcut^[k+1] x = z at he ⊢
    interval_cases k <;> norm_num at hw he <;> omega
  intro hl
  have aux (j : ℕ) (hj : 5 ≤ j) : 6*2^j < 3^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih =>
      rw [pow_succ 2 j,pow_succ 3 j]
      omega
  have hm := Nat.mul_lt_mul_of_pos_right (aux k hl) (show 0 < w by omega)
  rw [mul_assoc] at hm
  omega

/-- 只要全奇来源至多连走四个奇步，所有其他相邻来源都严格下降。 -/
theorem OddExitRun.short_drop {x k y n : ℕ} (h : OddExitRun x k) (hk : k ≤ 4)
    (g : NextSectionExit y n) (he : shortcut^[n] y = shortcut^[k+1] x) (hd : y ≠ x) :
    shortcut^[n] y < y := by
  rw [he]
  exact (h.threshold.1 hk).trans_le (h.gap g he hd).1

/-- 进一步定位分歧：若另一来源也不下降，从分歧处算起
全奇段还要有至少五个奇步，其中包括分歧步本身。 -/
theorem OddExitRun.rising_fork {x k y n : ℕ} (h : OddExitRun x k)
    (g : NextSectionExit y n) (he : shortcut^[n] y = shortcut^[k+1] x)
    (hd : y ≠ x) (hl : y ≤ shortcut^[n] y) :
    ∃ i t : ℕ, i+5 ≤ k ∧ t+6 ≤ n ∧ n+i = t+k+1 ∧ shortcut^[t] y = 3*shortcut^[i] x+1 := by
  obtain ⟨i,t,hi,ht,hc,hv,hb,_⟩ := h.competitor g he hd
  suffices hlen : i+5 ≤ k from ⟨i,t,hlen,by omega,hc,hv⟩
  have hp := h.grow hi.le
  have hx := h.start.spec.1
  have hx' : x%2 = 1 := h.odd 0 (by omega)
  have hs := twice_shortcut (shortcut^[k] x)
  rw [h.even,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut k x,← Nat.add_one k] at hs
  have hu := middle_envelope (shortcut^[i] x) (k-i)
  rw [← iterate_add_apply,Nat.sub_add_cancel hi.le] at hu
  by_contra! hc'
  have hr : 1 ≤ k-i := by omega
  have hr' : k-i ≤ 4 := by omega
  generalize k-i = r at hu hr hr'
  interval_cases r <;> norm_num at hu <;> omega

end FormalDerivativeCollatz.Coupling
