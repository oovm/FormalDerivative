import FormalDerivativeCollatz.CoupledGapCut

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1800000

/-- 一条连续奇尾开始时已经拥有相应的二幂。保留开始时刻在
加权高度中的贡献，把该串可用的长度约束在此前的纪录余额内。 -/
theorem miss_oddTail_reserve {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (t : ℕ) :
    t + 215*oddTail x t < 345*d + 43*crestSum x t + 216 := by
  obtain ⟨p,w,ht,hp,hw,_⟩ := oddTail_start x t
  let K := 3*d + crestSum x t
  have hb : timeHeight x p ≤ 2^(43*K)*x^216 := by
    rcases hp with rfl|⟨i,rfl,he⟩
    · simp only [timeHeight,pow_zero,one_mul,iterate_zero_apply]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hm := crestSum_mono x (show i+1 ≤ t by omega)
    exact (crest_even_height hx hn hd hu i he).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold K; omega)))
  have hpv := shortcut_pos_iterate hx p
  have hv : 2^oddTail x t ≤ 2 * shortcut^[p] x :=
    (Nat.le_of_dvd (by omega : 0 < shortcut^[p] x + 1) ⟨w,hw⟩).trans (by omega)
  have hz : 2^(p + oddTail x t * 216) < 2^(216 + (43*K + d*216)) := by
    calc
      _ = 2^p * (2^oddTail x t)^216 := by rw [pow_add,pow_mul]
      _ ≤ 2^p * (2 * shortcut^[p] x)^216 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
      _ = 2^216 * timeHeight x p := by rw [mul_pow,timeHeight,mul_left_comm]
      _ ≤ 2^216 * (2^(43*K)*x^216) := Nat.mul_le_mul_left _ hb
      _ < 2^216 * (2^(43*K)*(2^d)^216) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide)) (by positivity))
        (by positivity)
      _ = _ := by rw [pow_add 2 216,pow_add 2 (43*K),pow_mul 2 d 216]
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hz
  unfold K at hh
  omega

/-- 即使把所有完整串都算上，一次新增的得分也不超过此前纪录余额。 -/
theorem miss_runCharge_reserve {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (t : ℕ) :
    t + 43*runCharge x t < 345*d + 43*crestSum x t := by
  have := miss_oddTail_reserve hx hn hd hu t
  have := miss_crestSum hx hn hd hu t
  unfold runCharge
  split <;> omega

theorem miss_crestPay_reserve {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (t : ℕ) :
    t + 43*crestPay x t < 345*d + 43*crestSum x t := by
  have := crestPay_le_runCharge x t
  have := miss_runCharge_reserve hx hn hd hu t
  omega

end FormalDerivativeCollatz.Coupling
