import FormalDerivativeCollatz.CoupledCrestInterior

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1800000

/-- 用 u=x+1 作坐标。奇步无平移项，偶步增加一份二幂。
只记录给定真实分支的平移分子，不把它当成新的自由输入。 -/
def gapOffset (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if shortcut^[t] x % 2 = 1 then 3*gapOffset x t else gapOffset x t + 2^t

/-- 每个完成的奇步串，不论它是否达到纪录或产生出口。 -/
def runCharge (x t : ℕ) : ℕ :=
  if shortcut^[t] x % 2 = 0 then 3*oddTail x t-5 else 0

def runTotal (x n : ℕ) : ℕ := ∑ t ∈ range n, runCharge x t

theorem runTotal_step (x n : ℕ) :
    runTotal x (n+1) = runTotal x n + runCharge x n := sum_range_succ _ _

theorem gapOffset_identity (x n : ℕ) :
    2^n * (shortcut^[n] x+1) = 3^oddSteps n x * (x+1) + gapOffset x n := by
  induction n with
  | zero => simp [gapOffset,oddSteps]
  | succ n ih =>
    have hs := twice_shortcut (shortcut^[n] x)
    rw [← iterate_succ_apply' shortcut n x,← Nat.add_one n] at hs
    rw [pow_succ 2 n,mul_assoc,oddSteps_succ,gapOffset]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[n] x) with he|he
    · rw [he,pow_zero,one_mul,add_zero] at hs
      have hv : 2*(shortcut^[n+1] x+1) = (shortcut^[n] x+1)+1 := by omega
      rw [hv,mul_add,ih,he,add_zero]
      simp only [zero_ne_one,ite_false,mul_one,add_assoc]
    rw [he,pow_one] at hs
    have hv : 2*(shortcut^[n+1] x+1) = 3*(shortcut^[n] x+1) := by omega
    rw [hv,mul_left_comm,ih,he,pow_succ']
    simp only [ite_true]
    ring

/-- 全奇段对偏移分子没有新贡献。 -/
theorem gapOffset_zero_of_odd {x k : ℕ} (h : ∀ i < k, shortcut^[i] x % 2 = 1) :
    gapOffset x k = 0 ∧ oddSteps k x = k := by
  induction k with
  | zero => simp [gapOffset,oddSteps]
  | succ k ih =>
    obtain ⟨ha,hb⟩ := ih (fun i hi => h i (by omega))
    rw [gapOffset,oddSteps_succ,h k (by omega),ha,hb]
    simp

theorem crestPay_le_runCharge (x t : ℕ) : crestPay x t ≤ runCharge x t := by
  classical
  unfold crestPay earned runCharge
  split
  · split
    · next h => rw [(exit_input_even h).1]; simp
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem crestSum_le_runTotal (x n : ℕ) : crestSum x n ≤ runTotal x n :=
  sum_le_sum fun t _ => crestPay_le_runCharge x t

theorem runTotal_disjoint (x n : ℕ) :
    runTotal x n + 3*oddTail x n ≤ 3*oddSteps n x := by
  induction n with
  | zero => simp [runTotal,oddTail,oddSteps]
  | succ n ih =>
    rw [runTotal_step,runCharge,oddTail,oddSteps_succ]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[n] x) with he|he <;>
      simp only [he,zero_ne_one,one_ne_zero,ite_true,ite_false] <;> omega

/-- 删去任意长的全奇段以后，余下的任意分支仍使用同一平移方程。
左右两段的奇步数各只收取一次。 -/
theorem gapOffset_join (x a b : ℕ) :
    gapOffset x (a+b) =
      3^oddSteps b (shortcut^[a] x)*gapOffset x a + 2^a*gapOffset (shortcut^[a] x) b := by
  apply Nat.add_left_cancel (n := 3^oddSteps (a+b) x*(x+1))
  rw [← gapOffset_identity,oddSteps_concat,pow_add,pow_add,
    add_comm a b,iterate_add_apply]
  calc
    _ = 2^a * (2^b * (shortcut^[b] (shortcut^[a] x)+1)) := by ring
    _ = 2^a * (3^oddSteps b (shortcut^[a] x)*(shortcut^[a] x+1) +
        gapOffset (shortcut^[a] x) b) := by rw [gapOffset_identity]
    _ = 3^oddSteps b (shortcut^[a] x)*(2^a*(shortcut^[a] x+1)) +
        2^a*gapOffset (shortcut^[a] x) b := by ring
    _ = _ := by rw [gapOffset_identity]; ring

end FormalDerivativeCollatz.Coupling
