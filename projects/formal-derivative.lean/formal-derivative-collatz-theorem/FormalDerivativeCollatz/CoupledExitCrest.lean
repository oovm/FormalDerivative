import FormalDerivativeCollatz.CoupledExitEarned

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1600000

/-- 固定观察起点以后，随真实细步时间变化的高度。 -/
def timeHeight (x n : ℕ) : ℕ := 2^n * (shortcut^[n] x)^216

theorem timeHeight_add (x i j : ℕ) :
    timeHeight x (i+j) = 2^i * timeHeight (shortcut^[i] x) j := by
  unfold timeHeight
  rw [pow_add,mul_assoc,← iterate_add_apply,add_comm j i]

theorem timeHeight_even {x i : ℕ} (he : shortcut^[i] x % 2 = 0) :
    timeHeight x i = 2^215 * timeHeight x (i+1) := by
  have ht := twice_shortcut (shortcut^[i] x)
  rw [he,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut i x,← Nat.add_one i] at ht
  unfold timeHeight
  rw [← ht,mul_pow,pow_succ 2 i,show (2:ℕ)^216 = 2^215*2 from pow_succ 2 215]
  ac_rfl

theorem timeHeight_odd {x i : ℕ} (he : shortcut^[i] x % 2 = 1) :
    timeHeight x i < timeHeight x (i+1) := by
  have ht := twice_shortcut (shortcut^[i] x)
  rw [he,pow_one,← iterate_succ_apply' shortcut i x,← Nat.add_one i] at ht
  unfold timeHeight
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by omega : shortcut^[i] x < shortcut^[i+1] x) (by decide : 216 ≠ 0))
    (by positivity : 0 < 2^i)) (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : i ≤ i+1)))

/-- 非纪录的偶步可与更早的一次真实偶步配对。两次除二的比率完全相同，
所以严格次序在除二之后仍然保留。 -/
theorem earlier_even_of_not_high {x t : ℕ} (he : shortcut^[t] x % 2 = 0)
    (hh : ¬WeightedHigh x t) :
    ∃ j < t, shortcut^[j] x % 2 = 0 ∧ timeHeight x (t+1) < timeHeight x (j+1) := by
  unfold WeightedHigh at hh
  push Not at hh
  obtain ⟨i,hi,hl⟩ := hh
  obtain ⟨j,hj,hmax⟩ := (range (t+1)).exists_max_image (timeHeight x)
    ⟨t,mem_range.mpr (by omega)⟩
  have hlt : timeHeight x t < timeHeight x j := lt_of_lt_of_le hl
    (hmax i (mem_range.mpr (by omega)))
  have hjt : j < t := by
    have := mem_range.mp hj
    exact lt_of_le_of_ne (by omega) (fun h => hlt.ne (congrArg (timeHeight x) h.symm))
  have hj' : shortcut^[j] x % 2 = 0 := by
    by_contra! hc
    exact (timeHeight_odd (show shortcut^[j] x % 2 = 1 by omega)).not_ge
      (hmax (j+1) (mem_range.mpr (by omega)))
  rw [timeHeight_even he,timeHeight_even hj'] at hlt
  exact ⟨j,hjt,hj',Nat.lt_of_mul_lt_mul_left hlt⟩

/-- 末尾实际奇步串加上最终偶步的精确奇步数。 -/
theorem oddTail_segment {x t : ℕ} (he : shortcut^[t] x % 2 = 0) :
    ∃ p : ℕ, t = p + oddTail x t ∧
      (p = 0 ∨ ∃ j, p = j+1 ∧ shortcut^[j] x % 2 = 0) ∧
      oddSteps (oddTail x t+1) (shortcut^[p] x) = oddTail x t := by
  obtain ⟨p,_,hp,hb,_,_,ho⟩ := oddTail_start x t
  have h := oddSteps_concat x p (oddTail x t+1)
  rw [← add_assoc,← hp,oddSteps_succ,he] at h
  exact ⟨p,hp,hb,by omega⟩

/-- 在实际末段起点和出口之间计量时间高度。一次除二以前继承的
三因子和以往得分均不出现在该段倍率中。 -/
theorem actual_segment_height {x t p : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hp : t = p+oddTail x t)
    (ho : oddSteps (oddTail x t+1) (shortcut^[p] x) = oddTail x t) :
    timeHeight x (t+1) < 2^(43*(3*oddTail x t-5)) * timeHeight x p := by
  have hf (i : ℕ) (_ : i < oddTail x t+1) : 64 ≤ shortcut^[i] (shortcut^[p] x) := by
    rw [← iterate_add_apply]
    exact le_of_not_gt fun h => hn ((hits_shortcut x (i+p)).mpr
      (small_hits (shortcut_pos_iterate hx _) h))
  have hs := weighted_height_bound (K := 3*oddTail x t-5)
    (shortcut_pos_iterate hx p) (by omega : 0 < oddTail x t+1) hf (by rw [ho]; omega)
  rw [show t+1 = p+(oddTail x t+1) by omega,timeHeight_add]
  unfold timeHeight
  rw [mul_left_comm (2^(43*(3*oddTail x t-5))) (2^p)]
  exact Nat.mul_lt_mul_of_pos_left hs (by positivity)

end FormalDerivativeCollatz.Coupling
