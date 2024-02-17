import FormalDerivative

/-!
# 整数上的零导子

整数到环的加法映射若满足 Leibniz 律，则该映射为零。
证明只用加法同态性与 `1 * 1 = 1`：`f 1 = 0`，再由 `ℤ`-标量作用得 `f n = n • f 1 = 0`。
-/

namespace FormalDerivativeElementary

/-- 整数出发的加法导子恒为零。 -/
theorem int_additive_derivation_zero {R : Type*} [Ring R] (f : ℤ →+ R)
    (hleibniz : ∀ a b : ℤ, f (a * b) = f a * (b : R) + (a : R) * f b)
    (n : ℤ) : f n = 0 := by
  have h1 : f 1 = 0 := by
    have h := hleibniz 1 1
    simp only [Int.cast_one, mul_one, one_mul] at h
    have h' : f 1 + f 1 = f 1 + 0 := by simpa using h.symm
    exact add_left_cancel h'
  have h := map_zsmul f n (1 : ℤ)
  have hz : n • (1 : ℤ) = n := by
    rw [zsmul_eq_mul, mul_one]
    simp
  rw [hz] at h
  rw [h, h1, smul_zero]

end FormalDerivativeElementary
