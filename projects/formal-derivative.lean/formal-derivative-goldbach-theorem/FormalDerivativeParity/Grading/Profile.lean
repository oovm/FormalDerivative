import FormalDerivativeParity.Families.Finite

/-!
# 次数直方图与符号投影

直方图 `H` 记录每个次数向量上的样本权重，`H (1, …, 1)` 就是目标质量。
生成多项式只是 `H` 的一种表示；这里直接使用直方图，不引入符号计算。

Liouville 符号 `λ n = (-1) ^ Ω n` 只读出次数的奇偶。`(1, 1)` 与 `(2, 2)`
在符号投影下符号都是 `+1`，因此一次符号求和不能恢复目标系数。
-/

namespace FormalDerivativeParity

namespace Sample

variable {k : ℕ} {ι : Type*}

/-- 次数直方图：次数向量逐坐标等于 `g` 的样本权重和。 -/
def profile (S : Sample k ι) (g : Fin k → ℕ) : ℕ :=
  (S.support.filter fun i => ∀ j, omega (S.coord i j) = g j).sum S.weight

/-- 目标质量正是直方图在 `(1, …, 1)` 处的系数。 -/
theorem profile_one (S : Sample k ι) :
    S.profile (fun _ => 1) = S.targetMass := rfl

/-- 单点配对样本的直方图只取 `0` 或 `1`。 -/
theorem profile_pairSingleton (a b : ℕ) (g : Fin 2 → ℕ) :
    (pairSingleton a b).profile g =
      if omega a = g 0 ∧ omega b = g 1 then 1 else 0 := by
  simp [profile, pairSingleton, Fin.forall_fin_two]
  split_ifs <;> simp

end Sample

/-- Liouville 符号：`λ n = (-1) ^ Ω n`。 -/
def liouville (n : ℕ) : ℤ := (-1 : ℤ) ^ omega n

/-- Liouville 符号在乘法上是乘性的。 -/
theorem liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouville (a * b) = liouville a * liouville b := by
  unfold liouville
  rw [omega_mul ha hb, pow_add]

/-- 符号投影只取两个值。 -/
theorem liouville_eq_one_or_neg_one (n : ℕ) :
    liouville n = 1 ∨ liouville n = -1 := by
  unfold liouville
  exact neg_one_pow_eq_or ℤ (omega n)

theorem liouville_two : liouville 2 = -1 := by
  unfold liouville
  rw [omega_prime (by decide : Nat.Prime 2)]
  norm_num

theorem liouville_three : liouville 3 = -1 := by
  unfold liouville
  rw [omega_prime (by decide : Nat.Prime 3)]
  norm_num

theorem liouville_four : liouville 4 = 1 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, liouville, omega_pow (by decide : (2 : ℕ) ≠ 0),
    omega_prime (by decide : Nat.Prime 2)]
  norm_num

theorem liouville_nine : liouville 9 = 1 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, liouville, omega_pow (by decide : (3 : ℕ) ≠ 0),
    omega_prime (by decide : Nat.Prime 3)]
  norm_num

/-- 配对样本的符号相关和 `Σ λ(a) λ(b)`。 -/
def signedPairMass {ι : Type*} (S : Sample 2 ι) : ℤ :=
  S.support.sum fun i =>
    (S.weight i : ℤ) * liouville (S.coord i (0 : Fin 2)) * liouville (S.coord i (1 : Fin 2))

end FormalDerivativeParity
