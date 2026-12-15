import FormalDerivativeCollatz.CoupledPairDelta

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 夹在同一水平的匹配段之间，新增项只是两份偏移之差。 -/
def pairGapCost (x y g : ℕ) : ℕ := ((fineOffset g x : ℤ) - fineOffset g y).natAbs

theorem pairGapCost_bound (x y g h k : ℕ) :
    pairGapCost x y g ^ 5 ≤ g^5 * 2^(5*g+3*max (lagPairs x g h+h) (lagPairs y g k+k)) := by
  have hc : pairGapCost x y g ≤ max (fineOffset g x) (fineOffset g y) := by
    unfold pairGapCost
    omega
  refine (Nat.pow_le_pow_left hc 5).trans ?_
  rcases le_total (fineOffset g x) (fineOffset g y) with hl|hl
  · rw [max_eq_right hl]
    refine (fineOffset_lag_bound y g k).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [max_eq_left hl]
  refine (fineOffset_lag_bound x g h).trans (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- 长同词段所要求的二进整除，与紧前间隔引入的偏移差同时成立。
不对两个起点的位数作任何要求。 -/
theorem balancedGap_then_copy {x y g l : ℕ} (hb : oddSteps g x = oddSteps g y)
    (hne : shortcut^[g] x ≠ shortcut^[g] y)
    (hw : ∀ i < l, shortcut^[i] (shortcut^[g] x) % 2 =
      shortcut^[i] (shortcut^[g] y) % 2) :
    ∃ z : ℤ, z ≠ 0 ∧
      3^oddSteps g x * ((x:ℤ) - y) + ((fineOffset g x : ℤ) - fineOffset g y) =
        2^(g+l) * z ∧
      (shortcut^[g+l] x : ℤ) - shortcut^[g+l] y =
        3^oddSteps l (shortcut^[g] x) * z := by
  obtain ⟨z,hz,ha,he⟩ := balancedGap_copy hne hw
  refine ⟨z,hz,?_,?_⟩
  · rw [← balancedGap_identity hb,ha,pow_add,mul_assoc]
  rw [add_comm g l,iterate_add_apply,iterate_add_apply]
  exact he

/-- 可直接检验的单间隔必要条件。绝对高度换成初始差的大小。 -/
theorem balancedGap_copy_height {x y g l : ℕ} (hb : oddSteps g x = oddSteps g y)
    (hne : shortcut^[g] x ≠ shortcut^[g] y)
    (hw : ∀ i < l, shortcut^[i] (shortcut^[g] x) % 2 =
      shortcut^[i] (shortcut^[g] y) % 2) :
    2^(g+l) ≤ 3^oddSteps g x * ((x:ℤ) - y).natAbs + pairGapCost x y g := by
  obtain ⟨z,hz,ha,_⟩ := balancedGap_then_copy hb hne hw
  have ht := Int.natAbs_add_le ((3:ℤ)^oddSteps g x * ((x:ℤ) - y))
    ((fineOffset g x : ℤ) - fineOffset g y)
  rw [ha,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at ht
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz)).trans ht

end FormalDerivativeCollatz.Coupling
