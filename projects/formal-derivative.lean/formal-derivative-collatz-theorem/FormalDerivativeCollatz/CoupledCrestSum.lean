import FormalDerivativeCollatz.CoupledExitCrest

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 2000000

/-- 只计入从固定起点看达到加权高度纪录的完整奇步串。
换窗口时仍然使用同一个起点和同一份最高值。 -/
noncomputable def crestPay (x t : ℕ) : ℕ := by
  classical
  exact if WeightedHigh x t then earned x t else 0

noncomputable def crestSum (x n : ℕ) : ℕ := ∑ t ∈ range n, crestPay x t

theorem crestSum_mono (x : ℕ) : Monotone (crestSum x) := by
  intro a b hab
  exact sum_le_sum_of_subset (range_mono hab)

theorem crestSum_le_earned (x n : ℕ) : crestSum x n ≤ earnedSum x n := by
  classical
  apply sum_le_sum
  intro t _
  unfold crestPay
  split <;> omega

theorem crestSum_bound (x n : ℕ) : crestSum x n ≤ 3*n := by
  have := crestSum_le_earned x n
  have := earnedSum_disjoint x n
  have := prefix_odds_le n x
  omega

theorem crestPay_pos_iff (x t : ℕ) : 0 < crestPay x t ↔
    WeightedHigh x t ∧ SectionExit (shortcut^[t+1] x) ∧ 2 ≤ oddTail x t := by
  classical
  by_cases hh : WeightedHigh x t
  · by_cases hy : SectionExit (shortcut^[t+1] x)
    · simp only [crestPay,earned,hh,hy,ite_true,true_and]
      omega
    simp only [crestPay,earned,hh,hy,ite_true,ite_false,false_and,true_and,lt_self_iff_false]
  simp only [crestPay,hh,ite_false,false_and,lt_self_iff_false]

/-- 以同一起点的所有偶步完成时刻做强归纳。非纪录直接由更早的偶步控制；
晚期纪录只使用真实末段的奇步数。 -/
theorem crest_even_height {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (t : ℕ) (he : shortcut^[t] x % 2 = 0) :
    timeHeight x (t+1) ≤ 2^(43*(3*d+crestSum x (t+1)))*x^216 := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases hh : WeightedHigh x t
    · by_cases ht : t < d
      · have hf (i : ℕ) (_ : i < t+1) : 64 ≤ shortcut^[i] x :=
          le_of_not_gt fun h => hn ((hits_shortcut x i).mpr (small_hits (shortcut_pos_iterate hx i) h))
        have hi := prefix_odds_le (t+1) x
        exact (weighted_height_bound (K := 3*d+crestSum x (t+1)) hx
          (show 0 < t+1 by omega) hf (by omega)).le
      have hz : SectionExit (shortcut^[t+1] x) := by
        have hs := twice_shortcut (shortcut^[t] x)
        rw [he,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut t x,← Nat.add_one t] at hs
        rw [SectionExit,hs]
        exact weightedHigh_section hh hx hn (by omega)
          (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨p,hp,hprev,ho⟩ := oddTail_segment he
      have hb : timeHeight x p ≤ 2^(43*(3*d+crestSum x t))*x^216 := by
        rcases hprev with rfl|⟨j,rfl,hj⟩
        · simp only [timeHeight,pow_zero,one_mul,iterate_zero_apply]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        have hm := crestSum_mono x (show j+1 ≤ t by omega)
        exact (ih j (by omega) hj).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      have hc : crestSum x (t+1) = crestSum x t + (3*oddTail x t-5) := by
        rw [crestSum,sum_range_succ,crestPay,earned]
        simp only [hh,hz,ite_true,crestSum]
      refine (actual_segment_height hx hn hp ho).le.trans ?_
      refine (Nat.mul_le_mul_left _ hb).trans ?_
      rw [← mul_assoc,← pow_add,hc]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨j,hj,hje,hl⟩ := earlier_even_of_not_high he hh
    have hm := crestSum_mono x (show j+1 ≤ t+1 by omega)
    exact hl.le.trans ((ih j hj hje).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))

/-- 每个截断点同时成立。过去三因子和低于以往纪录的所有出口都未入账。 -/
theorem miss_crestSum {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (n : ℕ) :
    n < 345*d+43*crestSum x n := by
  obtain ⟨p,k,hr,hp,hk⟩ := unfinished_odd_tail x n
  let K := 3*d+crestSum x n
  have hb : timeHeight x p ≤ 2^(43*K)*x^216 := by
    rcases hp with rfl|⟨i,rfl,he⟩
    · simp only [timeHeight,pow_zero,one_mul,iterate_zero_apply]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hm := crestSum_mono x (show i+1 ≤ n by omega)
    exact (crest_even_height hx hn hd hu i he).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold K; omega)))
  have hl : 64 ≤ shortcut^[p] x :=
    le_of_not_gt fun h => hn ((hits_shortcut x p).mpr (small_hits (shortcut_pos_iterate hx p) h))
  have ha : 2^k ≤ (shortcut^[p] x)^216 := by
    have hc : shortcut^[p] x+1 ≤ (shortcut^[p] x)^2 := by nlinarith
    exact (Nat.le_of_dvd (by omega) hk).trans
      (hc.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hs : 2^n < 2^(43*K+d*216) := by
    calc
      _ = 2^p*2^k := by rw [hr,pow_add]
      _ ≤ timeHeight x p := Nat.mul_le_mul_left _ ha
      _ ≤ 2^(43*K)*x^216 := hb
      _ < 2^(43*K)*(2^d)^216 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide)) (by positivity)
      _ = _ := by rw [pow_add 2 (43*K),pow_mul 2 d 216]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs
  unfold K at this
  omega

theorem hitsOne_iff_crestSum {x d : ℕ} (hx : 0 < x) (hd : 7 ≤ d) (hu : x < 2^d) :
    HitsOne x ↔ ∃ n, 345*d+43*crestSum x n ≤ n := by
  constructor
  · intro h
    obtain ⟨n,hl⟩ := (hitsOne_iff_exitWeightSum hx hd hu).mp h
    have := (crestSum_le_earned x n).trans (earnedSum_le_weight x n)
    exact ⟨n,by omega⟩
  rintro ⟨n,hl⟩
  by_contra hn
  exact (miss_crestSum hx hn hd hu n).not_ge hl

end FormalDerivativeCollatz.Coupling
