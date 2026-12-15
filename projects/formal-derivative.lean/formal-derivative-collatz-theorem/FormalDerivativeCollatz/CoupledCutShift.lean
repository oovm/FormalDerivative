import FormalDerivativeCollatz.CoupledCutRank

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 改变平移时，两个读数仍按同一标签 t 清分母。
连接项的二进整除只取决于 t，实处额外大小只取决于移动距离。 -/
theorem cut_shift_link (y t j : ℕ) :
    (2:ℤ)^j * cutValue (shortcut^[j] y) t =
      3^oddSteps j (shortcut^[t] y) * cutValue y t + cutError y t j := by
  unfold cutError
  rw [add_comm (_ * cutValue y t),sub_add_cancel]
  unfold cutValue
  rw [← iterate_add_apply,pow_add,mul_assoc,mul_left_comm]

theorem cut_shift_cost (y t j : ℕ) :
    (2:ℤ)^t ∣ cutError y t j ∧ |cutError y t j| ≤ 2^t * 3^j := by
  refine ⟨?_,cutError_size y t j⟩
  rw [cutError_eq]
  exact dvd_mul_right _ _

/-- 在同一标签上从平移 i 切到 i+j，代价只按 j 算，允许反向解出旧读数。 -/
theorem cut_switch (y t i j : ℕ) :
    ∃ p : ℕ, ∃ E : ℤ, p ≤ j ∧ (2:ℤ)^t ∣ E ∧ |E| ≤ 2^t * 3^j ∧
      (2:ℤ)^j * cutValue (shortcut^[i+j] y) t =
        3^p * cutValue (shortcut^[i] y) t + E := by
  obtain ⟨hd,hs⟩ := cut_shift_cost (shortcut^[i] y) t j
  refine ⟨_,_,prefix_odds_le j (shortcut^[t] (shortcut^[i] y)),hd,hs,?_⟩
  rw [add_comm i j,iterate_add_apply]
  exact cut_shift_link (shortcut^[i] y) t j

/-- 一条真实轨道上两处同词，使用局部清分母后，共享偏移和跨切口的
非零差异方向同时成立。平移 r 不要求和相邻区间一致。 -/
theorem cut_local_copy {x a r l : ℕ}
    (hne : shortcut^[a] x ≠ shortcut^[a+r] x)
    (hw : ∀ i < l, shortcut^[i+a] x % 2 = shortcut^[i+a+r] x % 2) :
    cutError x a l = cutError (shortcut^[r] x) a l ∧
    cutValue x (a+l) - cutValue (shortcut^[r] x) (a+l) ≠ 0 ∧
    cutValue x (a+l) - cutValue (shortcut^[r] x) (a+l) =
      3^oddSteps l (shortcut^[a] x) * (cutValue x a - cutValue (shortcut^[r] x) a) := by
  have he : ∀ i < l, shortcut^[i+a] x % 2 =
      shortcut^[i+a] (shortcut^[r] x) % 2 := by
    intro i hi
    rw [← iterate_add_apply]
    exact hw i hi
  rw [iterate_add_apply] at hne
  exact ⟨(cutError_shared he).2,cutValue_crossing hne he⟩

end FormalDerivativeCollatz.Coupling
