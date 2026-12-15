import FormalDerivativeCollatz.CoupledLowAnchor

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 两轨在同一细步时钟上的奇步数差。允许任一方向领先。 -/
def pairDelta (x y t : ℕ) : ℤ := (oddSteps t x : ℤ) - oddSteps t y

theorem pairDelta_return_iff (x y a g : ℕ) :
    pairDelta x y (a+g) = pairDelta x y a ↔
      oddSteps g (shortcut^[a] x) = oddSteps g (shortcut^[a] y) := by
  unfold pairDelta
  rw [oddSteps_concat,oddSteps_concat]
  omega

/-- 水平区间与两轨逐位同词等价，末端也须回到该水平。 -/
theorem pairDelta_constant_iff (x y l : ℕ) :
    (∀ t ≤ l, pairDelta x y t = 0) ↔
    (∀ t < l, shortcut^[t] x % 2 = shortcut^[t] y % 2) := by
  constructor
  · intro h t ht
    have ha := h t ht.le
    have hb := h (t+1) ht
    unfold pairDelta at ha hb
    rw [oddSteps_succ,oddSteps_succ] at hb
    omega
  intro h t ht
  have he := (fine_same_word (k := t) (n := x) (m := y) (fun i hi => h i (by omega))).1
  simp [pairDelta,he]

/-- 间隔中两条轨道可以任意错位。奇步总数相同才使绝对高度项消去。 -/
theorem balancedGap_identity {x y g : ℕ} (hb : oddSteps g x = oddSteps g y) :
    (2:ℤ)^g * ((shortcut^[g] x : ℤ) - shortcut^[g] y) =
      3^oddSteps g x * ((x:ℤ) - y) + ((fineOffset g x : ℤ) - fineOffset g y) := by
  have hx : (2:ℤ)^g * (shortcut^[g] x : ℤ) = 3^oddSteps g x * (x:ℤ) + fineOffset g x := by
    exact_mod_cast fine_affine g x
  have hy : (2:ℤ)^g * (shortcut^[g] y : ℤ) = 3^oddSteps g y * (y:ℤ) + fineOffset g y := by
    exact_mod_cast fine_affine g y
  rw [← hb] at hy
  linear_combination hx - hy

/-- 同词段入口的二进整除与出口的三进差共用同一非零整数。 -/
theorem balancedGap_copy {x y l : ℕ} (hne : x ≠ y)
    (hw : ∀ i < l, shortcut^[i] x % 2 = shortcut^[i] y % 2) :
    ∃ z : ℤ, z ≠ 0 ∧ (x:ℤ) - y = 2^l * z ∧
      (shortcut^[l] x : ℤ) - shortcut^[l] y = 3^oddSteps l x * z := by
  have hv := (lowAnchor_of_copy hne hw).2.2
  rw [one_mul] at hv
  obtain ⟨z,hz⟩ := hv
  refine ⟨z,?_,hz,?_⟩
  · intro he
    rw [he,mul_zero] at hz
    exact hne (by exact_mod_cast sub_eq_zero.mp hz)
  obtain ⟨ho,hf⟩ := fine_same_word hw
  have h := balancedGap_identity ho
  rw [hf,sub_self,add_zero,hz,mul_left_comm] at h
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^l ≠ 0) h

end FormalDerivativeCollatz.Coupling
