import FormalDerivativeCollatz.CoupledExitRootPairs

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1400000

/-- 以真实高度吸收加一，严格保留时间因子。分数上界为 K 时，
高度的 216 次幂至少要支付经过的时间，允许的补偿为 43K 位。 -/
theorem weighted_height_bound {x t K : ℕ} (hx : 0 < x) (ht : 0 < t)
    (hf : ∀ i < t, 64 ≤ shortcut^[i] x) (hs : 8*oddSteps t x ≤ 5*t+K) :
    2^t * (shortcut^[t] x)^216 < 2^(43*K) * x^216 := by
  let b := oddSteps t x
  let z := shortcut^[t] x
  have hb : 64^b * (2^t*z) ≤ 193^b*x := shortcut_floor_bound 64 t x hf
  have ht' : 43*(8*b) ≤ 215*t+43*K := by unfold b; omega
  have hp : (193^b)^216 < (64^b)^216 * 2^(215*t+43*K) := by
    by_cases hz : b = 0
    · rw [hz,pow_zero,pow_zero,one_pow,one_mul]
      exact one_lt_pow₀ (by decide) (by omega)
    calc
      _ = (193^27)^(8*b) := by rw [← pow_mul,← pow_mul]; congr 1; omega
      _ < (64^27*2^43)^(8*b) :=
        Nat.pow_lt_pow_left (by decide +kernel) (by omega)
      _ = (64^b)^216 * 2^(43*(8*b)) := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]; congr 2; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht')
  suffices h : (64^b)^216 * 2^(215*t) * (2^t * z^216) <
      (64^b)^216 * 2^(215*t) * (2^(43*K)*x^216) from Nat.lt_of_mul_lt_mul_left h
  change (64^b)^216 * 2^(215*t) * (2^t * z^216) < _
  calc
    _ = (64^b * (2^t*z))^216 := by
      rw [mul_pow,mul_pow,← pow_mul 2 t 216,show t*216 = 215*t+t by omega,pow_add 2 (215*t)]
      simp only [mul_assoc]
    _ ≤ (193^b*x)^216 := Nat.pow_le_pow_left hb _
    _ < (64^b)^216 * 2^(215*t+43*K) * x^216 := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- 没有正分数的非空段，时间加权后的高度仍然严格下降。 -/
theorem weighted_drop {x t : ℕ} (hx : 0 < x) (hn : ¬HitsOne x) (ht : 0 < t)
    (hs : 8*oddSteps t x ≤ 5*t) :
    2^t * (shortcut^[t] x)^216 < x^216 := by
  have hf (i : ℕ) (_ : i < t) : 64 ≤ shortcut^[i] x :=
    le_of_not_gt fun h => hn ((hits_shortcut x i).mpr (small_hits (shortcut_pos_iterate hx i) h))
  simpa using weighted_height_bound (K := 0) hx ht hf hs

/-- 时间加权的弱纪录，包括与较早时刻取等。 -/
def WeightedHigh (x t : ℕ) : Prop :=
  ∀ i < t, 2^i * (shortcut^[i] x)^216 ≤ 2^t * (shortcut^[t] x)^216

theorem WeightedHigh.fast {x t : ℕ} (h : WeightedHigh x t) (hx : 0 < x) (hn : ¬HitsOne x) :
    t ∈ fastTimes x t := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro i hi
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hi.le
  have ho := oddSteps_concat x i s
  rw [← hs] at ho
  by_contra! he
  have hw := weighted_drop (shortcut_pos_iterate hx i) ((hits_shortcut x i).mpr.mt hn)
    (show 0 < s by omega) (by omega)
  have hl := Nat.mul_lt_mul_of_pos_left hw (show 0 < 2^i by positivity)
  rw [← mul_assoc,← pow_add,← iterate_add_apply,add_comm s i,← hs] at hl
  exact hl.not_ge (h i hi)

/-- 只要起点落在已读完的二进区间内，所有深度都能从同一真实历史截取；
无须为不同深度选择不同起点或把终点替换成它的余数。 -/
theorem weightedHigh_section {x t : ℕ} (hh : WeightedHigh x t)
    (hx : 0 < x) (hn : ¬HitsOne x) (ht : 7 ≤ t) (hu : x < 2^t) :
    FlexibleSection (shortcut^[t] x) := by
  have hr := hh.fast hx hn
  have hs := (mem_filter.mp hr).2 0 (by omega)
  rw [show oddSteps 0 x = 0 from rfl] at hs
  have hl : shortcut^[t] x < 3^oddSteps t x := by
    simpa using strict_block_endpoint (v := x) (k := t) (c := 1) (by simpa using hu)
  refine ⟨oddSteps t x,by omega,hl,?_⟩
  intro b hb hp
  obtain ⟨_,s,_,_,hw,ha⟩ := fastTimes_suffix hx hr hp hb
  exact ⟨s,hw,ha⟩

end FormalDerivativeCollatz.Coupling
