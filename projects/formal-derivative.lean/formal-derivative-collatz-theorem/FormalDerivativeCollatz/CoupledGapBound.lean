import FormalDerivativeCollatz.CoupledGapOffset

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 上界同时追踪已完成的奇步串和未结束的尾巴。M 控制每一份
平移项的大小，偶步时取新旧两者的最大值，不再假设间隔稀疏。 -/
theorem gapOffset_majorant (x g : ℕ) :
    ∃ M : ℕ, gapOffset x g ≤ g*M ∧ M^5 ≤ 2^(5*g+runTotal x g+3*oddTail x g) := by
  induction g with
  | zero => exact ⟨1, by simp [gapOffset], by simp [runTotal,oddTail]⟩
  | succ g ih =>
    obtain ⟨M,hM,hpow⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[g] x) with he|he
    · refine ⟨max M (2^g), ?_, ?_⟩
      · rw [gapOffset,he,add_mul,one_mul]
        simp only [zero_ne_one,ite_false]
        exact Nat.add_le_add (hM.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
          (le_max_right _ _)
      rw [runTotal_step,runCharge,oddTail,he]
      simp only [ite_true,zero_ne_one,ite_false]
      rcases le_total M (2^g) with hl|hl
      · rw [max_eq_right hl,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [max_eq_left hl]
      exact hpow.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨3*M, ?_, ?_⟩
    · rw [gapOffset,he]
      simp only [ite_true]
      exact (Nat.mul_le_mul_left 3 hM).trans
        (by rw [mul_left_comm 3 g]; exact Nat.mul_le_mul_right _ (by omega))
    rw [runTotal_step,runCharge,oddTail,he]
    simp only [one_ne_zero,ite_false,ite_true]
    calc
      (3*M)^5 = 3^5 * M^5 := mul_pow _ _ _
      _ ≤ 2^8 * 2^(5*g+runTotal x g+3*oddTail x g) :=
        Nat.mul_le_mul (by decide) hpow
      _ = _ := by rw [← pow_add]; congr 1; omega

/-- 整个间隔允许任意多的奇步。只要没有未完成的奇尾，
对数高度中超过长度的部分由已完成各串的总得分控制。 -/
theorem gapOffset_bound {x g : ℕ} (h : oddTail x g = 0) :
    gapOffset x g ^ 5 ≤ g^5 * 2^(5*g + runTotal x g) := by
  obtain ⟨M,hM,hpow⟩ := gapOffset_majorant x g
  rw [h,mul_zero,add_zero] at hpow
  exact (Nat.pow_le_pow_left hM 5).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hpow)

end FormalDerivativeCollatz.Coupling
