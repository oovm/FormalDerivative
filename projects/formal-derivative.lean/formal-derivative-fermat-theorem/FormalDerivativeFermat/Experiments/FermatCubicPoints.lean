import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# 费马三次曲线的九点计数（属一对照）

在 `X ^ 3 + Y ^ 3 = Z ^ 3` 上取 `f = (X / Z) ^ 3`。三个纤维
`f = 0`、`f = 1`、`f = ∞` 各有三个不同的点：

* `f = 0`：`(0, ζ^a, 1)`，`ζ^a` 是 `v` 的三次单位根；
* `f = 1`：`(ζ^a, 0, 1)`，`u` 取三次单位根、`v = 0`；
* `f = ∞`：`(-ζ^a, 1, 0)`，`Z = 0`，`(-ζ^a) ^ 3 = -1`。

本文件只做**点计数**：证明九个三元组都落在曲线上，且三个有限纤维各自的
三个点互异（由 `ζ` 是三次单位根给出）。`η` 在这些点的局部阶与总阶 `0`
需要曲线上的局部赋值 `ord`，不在本文件范围。
-/

namespace FormalDerivative

variable {K : Type*} [Field K]

/-- 三次单位根的任意幂，其立方仍为 `1`。 -/
theorem cube_root_pow_cube (ζ : K) (hζ : ζ ^ 3 = 1) (a : ℕ) : (ζ ^ a) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]

/-- `1, ζ, ζ^2` 两两互异（`ζ ^ 3 = 1` 且 `ζ ≠ 1`）。 -/
theorem cube_roots_pairwise_distinct (ζ : K) (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) :
    (1 : K) ≠ ζ ∧ (1 : K) ≠ ζ ^ 2 ∧ ζ ≠ ζ ^ 2 := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h3
    simp at h3
  refine ⟨h1.symm, ?_, ?_⟩
  · intro h
    apply h1
    calc ζ = ζ * 1 := (mul_one ζ).symm
      _ = ζ * ζ ^ 2 := by rw [h]
      _ = ζ ^ 3 := by rw [← pow_succ']
      _ = 1 := h3
  · intro h
    apply h1
    have hsq : ζ = ζ * ζ := by rw [← sq, ← h]
    have hstep : ζ * 1 = ζ * ζ := by rw [mul_one]; exact hsq
    exact (mul_left_cancel₀ hζ0 hstep).symm

/-- `f = 0` 纤维的点落在曲线上：`0 ^ 3 + (ζ^a) ^ 3 = 1 ^ 3`。 -/
theorem onCurve_zero (ζ : K) (hζ : ζ ^ 3 = 1) (a : ℕ) :
    (0 : K) ^ 3 + (ζ ^ a) ^ 3 = (1 : K) ^ 3 := by
  rw [zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_add, one_pow,
    cube_root_pow_cube ζ hζ a]

/-- `f = 1` 纤维的点落在曲线上：`(ζ^a) ^ 3 + 0 ^ 3 = 1 ^ 3`。 -/
theorem onCurve_one (ζ : K) (hζ : ζ ^ 3 = 1) (a : ℕ) :
    (ζ ^ a) ^ 3 + (0 : K) ^ 3 = (1 : K) ^ 3 := by
  rw [zero_pow (by norm_num : (3 : ℕ) ≠ 0), add_zero, one_pow,
    cube_root_pow_cube ζ hζ a]

/-- `f = ∞` 纤维（`Z = 0`）的点落在曲线上：`(-ζ^a) ^ 3 + 1 ^ 3 = 0 ^ 3`。 -/
theorem onCurve_infinity (ζ : K) (hζ : ζ ^ 3 = 1) (a : ℕ) :
    (-(ζ ^ a)) ^ 3 + (1 : K) ^ 3 = (0 : K) ^ 3 := by
  have hx : (-(ζ ^ a)) ^ 3 = -((ζ ^ a) ^ 3) := by ring
  rw [hx, cube_root_pow_cube ζ hζ a, one_pow, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]
  ring

end FormalDerivative
