import FormalDerivativeCollatz.CoupledGapBound

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 从一个没有奇尾的位置重新起算，之后的每条实际奇尾都不变。 -/
theorem oddTail_restart {x a : ℕ} (ha : oddTail x a = 0) (i : ℕ) :
    oddTail x (a+i) = oddTail (shortcut^[a] x) i := by
  induction i with
  | zero => simpa [oddTail] using ha
  | succ i ih =>
    rw [← add_assoc,oddTail,oddTail,ih,add_comm a i,iterate_add_apply]

theorem runTotal_restart {x a : ℕ} (ha : oddTail x a = 0) (g : ℕ) :
    runTotal x (a+g) = runTotal x a + runTotal (shortcut^[a] x) g := by
  unfold runTotal
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold runCharge
  rw [oddTail_restart ha,add_comm a i,iterate_add_apply]

/-- 切在一串奇步的末端，紧随的偶步保留在右段。该步的全局得分恰好
来自左段的末串；在右段局部从零起算，后续各串均与全局得分相同。 -/
theorem runTotal_even_cut {x a : ℕ} (he : shortcut^[a] x % 2 = 0) (g : ℕ) :
    runTotal x (a+(g+1)) = runTotal x a + (3*oddTail x a-5) +
      runTotal (shortcut^[a] x) (g+1) := by
  have ha : oddTail x (a+1) = 0 := by simp [oddTail,he]
  have hb : oddTail (shortcut^[a] x) 1 = 0 := by simp [oddTail,he]
  rw [show a+(g+1) = a+1+g by omega,runTotal_restart ha,runTotal_step x a,
      add_comm g 1,runTotal_restart hb,iterate_succ_apply' shortcut a x]
  simp [runCharge,he,runTotal,oddTail]

/-- 两个切点间没有悬空的奇尾时，只用扣掉左端被选串以后的实际得分。 -/
theorem gapOffset_after_cut {x a g : ℕ} (he : shortcut^[a] x % 2 = 0)
    (hg : oddTail x (a+(g+1)) = 0) :
    gapOffset (shortcut^[a] x) (g+1) ^ 5 ≤
      (g+1)^5 * 2^(5*(g+1) + (runTotal x (a+(g+1)) - (runTotal x a + (3*oddTail x a-5)))) := by
  have ha : oddTail x (a+1) = 0 := by simp [oddTail,he]
  have hb : oddTail (shortcut^[a] x) 1 = 0 := by simp [oddTail,he]
  rw [show a+(g+1) = a+1+g by omega,oddTail_restart ha,iterate_succ_apply' shortcut a x] at hg
  rw [runTotal_even_cut he,Nat.add_sub_cancel_left]
  apply gapOffset_bound
  rw [add_comm g 1,oddTail_restart hb,iterate_one]
  exact hg

end FormalDerivativeCollatz.Coupling
