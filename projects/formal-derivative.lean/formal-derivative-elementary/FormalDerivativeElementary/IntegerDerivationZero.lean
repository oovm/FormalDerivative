import FormalDerivative

/-!
# 整数上的零导子

整数到环的加法映射若满足 Leibniz 律，则该映射为零。
证明只用加法同态性与 `1 * 1 = 1`：`f 1 = 0`，再由 `ℤ`-标量作用得 `f n = n • f 1 = 0`。
-/

namespace FormalDerivativeElementary

open FormalDerivative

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

/-- 选择通常整数加法后的求值，将乘法基向量 `[n]` 解释为整数 `n`。 -/
noncomputable def evalIntegerSymbol : MonoidAlgebra ℤ NatPos →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ NatPos
    { toFun := fun n => (n.1 : ℤ)
      map_one' := rfl
      map_mul' := fun a b => Nat.cast_mul a.1 b.1 }

private theorem eval_single_integer (n : NatPos) (r : ℤ) :
    evalIntegerSymbol (MonoidAlgebra.single n r) = r * (n.1 : ℤ) := by
  rw [evalIntegerSymbol, MonoidAlgebra.lift_single]
  rfl

/-- 数值关系 `[2] − 2[1]` 属于求值核，但其二进 Euler 导数不属于核。 -/
theorem euler_two_escapes_integer_kernel :
    ∃ r : MonoidAlgebra ℤ NatPos, evalIntegerSymbol r = 0 ∧
      evalIntegerSymbol (eulerDerivation ℤ 2 r) = 2 := by
  let t : NatPos := ⟨2, by decide⟩
  refine ⟨MonoidAlgebra.single t 1 - MonoidAlgebra.single 1 2, ?_, ?_⟩
  · rw [map_sub, eval_single_integer, eval_single_integer]
    decide
  · rw [map_sub, eulerDerivation_single, eulerDerivation_single, map_sub,
        eval_single_integer, eval_single_integer]
    change (1 * (((2 : ℕ).factorization 2 : ℕ) : ℤ)) * 2 -
      (2 * (((1 : ℕ).factorization 2 : ℕ) : ℤ)) * 1 = 2
    simp [Nat.prime_two.factorization]

/-- 在形式线性化上非零的导子，不能沿通常整数求值下降为一个整数导子。 -/
theorem no_integer_descent_of_euler_two :
    ¬ ∃ f : ℤ →+ ℤ, (∀ a b : ℤ, f (a*b) = f a * b + a * f b) ∧
      ∀ r, f (evalIntegerSymbol r) = evalIntegerSymbol (eulerDerivation ℤ 2 r) := by
  rintro ⟨f, hmul, hcomm⟩
  obtain ⟨r, hr, hd⟩ := euler_two_escapes_integer_kernel
  have h := hcomm r
  rw [hr, int_additive_derivation_zero f hmul 0, hd] at h
  norm_num at h

end FormalDerivativeElementary
