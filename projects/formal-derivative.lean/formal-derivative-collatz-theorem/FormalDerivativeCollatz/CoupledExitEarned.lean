import FormalDerivativeCollatz.CoupledExitWindows

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1500000

/-- 时刻 t 以前实际连续走过的奇步数。观察起点以前的历史一概不计。 -/
def oddTail (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if shortcut^[t] x % 2 = 1 then oddTail x t + 1 else 0

/-- 末段的起点、奇步数与移位因子在同一条路径上同时确定。 -/
theorem oddTail_start (x t : ℕ) :
    ∃ p w : ℕ, t = p + oddTail x t ∧
      (p = 0 ∨ ∃ j, p = j+1 ∧ shortcut^[j] x % 2 = 0) ∧
      shortcut^[p] x + 1 = 2^oddTail x t * w ∧
      shortcut^[t] x + 1 = 3^oddTail x t * w ∧
      oddSteps t x = oddSteps p x + oddTail x t := by
  induction t with
  | zero => exact ⟨0,x+1,rfl,Or.inl rfl,by simp [oddTail],by simp [oddTail],rfl⟩
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] x) with he|he
    · refine ⟨t+1,shortcut^[t+1] x+1,?_,Or.inr ⟨t,rfl,he⟩,?_,?_,?_⟩ <;>
        simp [oddTail,he]
    obtain ⟨p,w,hp,hb,hw,hv,ho⟩ := ih
    have hm : (3^oddTail x t*w)%2 = w%2 := by simp [Nat.mul_mod,Nat.pow_mod]
    obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero (show w%2 = 0 by omega)
    have hs := twice_shortcut (shortcut^[t] x)
    rw [he,pow_one,← iterate_succ_apply' shortcut t x,← Nat.add_one t] at hs
    simp only [oddTail,he,ite_true]
    refine ⟨p,v,by omega,hb,by rw [hw,pow_succ,mul_assoc],?_,?_⟩
    · rw [show 3^oddTail x t*(2*v) = 2*(3^oddTail x t*v) by ring] at hv
      rw [pow_succ',mul_assoc]
      omega
    rw [oddSteps_succ,he]
    omega

theorem oddTail_le (x t : ℕ) : oddTail x t ≤ t := by
  obtain ⟨p,_,hp,_⟩ := oddTail_start x t
  omega

theorem exit_input_even {x t : ℕ} (h : SectionExit (shortcut^[t+1] x)) :
    shortcut^[t] x % 2 = 0 ∧ 2*shortcut^[t+1] x = shortcut^[t] x := by
  have hs := twice_shortcut (shortcut^[t] x)
  rw [← iterate_succ_apply' shortcut t x,← Nat.add_one t] at hs
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] x) with he|he
  · rw [he,pow_zero,one_mul,add_zero] at hs
    exact ⟨he,hs⟩
  rw [he,pow_one] at hs
  have := h.spec.2.1
  omega

/-- 出口的三进阶等于实际末段奇步数加上进入该段以前就有的三进阶。
初始点本身也可能带有任意多层三因子。 -/
theorem exitOrder_exact {x t : ℕ} (h : SectionExit (shortcut^[t+1] x)) :
    exitOrder (shortcut^[t+1] x) = oddTail x t +
      (shortcut^[t-oddTail x t] x + 1).factorization 3 := by
  obtain ⟨p,w,hp,_,hw,hv,_⟩ := oddTail_start x t
  have hw' : w ≠ 0 := by intro he; rw [he,mul_zero] at hw; omega
  have h3 : Nat.Prime 3 := by decide
  have h2 : (2^oddTail x t).factorization 3 = 0 := by
    rw [Nat.prime_two.factorization_pow,Finsupp.single_eq_of_ne (by decide : (3:ℕ) ≠ 2)]
  rw [exitOrder,(exit_input_even h).2,hv,show t-oddTail x t = p by omega,hw,
    Nat.factorization_mul (by positivity) hw',Nat.factorization_mul (by positivity) hw',
    Finsupp.add_apply,Finsupp.add_apply,h3.factorization_pow,Finsupp.single_eq_same,h2,zero_add]

/-- 只有在本观察段中真正连续出现的奇步才给出口记分。 -/
noncomputable def earned (x t : ℕ) : ℕ := by
  classical
  exact if SectionExit (shortcut^[t+1] x) then 3*oddTail x t-5 else 0

noncomputable def earnedSum (x n : ℕ) : ℕ := ∑ t ∈ range n, earned x t

theorem earned_le_weight (x t : ℕ) : earned x t ≤ exitWeight (shortcut^[t+1] x) := by
  classical
  unfold earned exitWeight
  split
  · next h => rw [exitOrder_exact h]; omega
  · exact le_rfl

theorem earnedSum_le_weight (x n : ℕ) : earnedSum x n ≤ exitWeightSum x n :=
  sum_le_sum fun t _ => earned_le_weight x t

/-- 已使用的奇步与尚未结算的末段互不重叠。 -/
theorem earnedSum_disjoint (x n : ℕ) :
    earnedSum x n + 3*oddTail x n ≤ 3*oddSteps n x := by
  classical
  induction n with
  | zero => simp [earnedSum,oddTail,oddSteps]
  | succ n ih =>
    have hs : earnedSum x (n+1) = earnedSum x n + earned x n := sum_range_succ _ _
    rw [hs,oddSteps_succ,oddTail,earned]
    split
    · next h =>
        have he := (exit_input_even h).1
        simp only [he,zero_ne_one,ite_false]
        omega
    · split <;> omega

end FormalDerivativeCollatz.Coupling
