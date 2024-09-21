import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

/-!
# Dedekind ζ 的算术读数：`ℓ(I) = log N I`

对 Dedekind 整环 `R`（带有限商），定义理想读数

    ℓ(I) = log N(I),    N(I) = #(R / I).

本模块形式化形式 Euler 乘积对数导数的**算术系数**部分：

- `idealLogNorm_pow`：`ℓ(I ^ k) = k · ℓ(I)`；
- `idealLogNorm_prime_pow`：`ℓ(p ^ k) = k · log N(p)`，
  所以素理想 `p` 的每一次幂贡献 `log N(p)`；
- `normAggregate` 与 `normAggregate_eq_card_mul_log`：只保留整数范数的读法
  把范数为 `n` 的全部理想聚合成

      (#{I | N(I) = n}) · log n,

  也就是说，聚合后唯一剩下的信息是纤维的基数与 `log n`；
  理想符号本身（例如 `(2+i)` 与 `(2-i)`）被丢掉了。

## 未形式化的解析接口

Dedekind ζ 的形式 Euler 乘积取对数导数后是

    -ζ'/ζ(s) = Σ_p Σ_{k≥1} log N(p) · N(p)^{-k s}.

本模块只给出右侧的算术系数（素理想幂贡献 `log N p`，非素理想幂贡献零），
不形式化无穷乘积/级数的解析恒等式。零点界与素理想分布误差不能从这条
形式恒等式直接取得，也不在此声称。
-/

namespace FormalDerivativeParity

open Ideal

section IdealReadings

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- 理想读数 `ℓ(I) = log N(I)`。 -/
noncomputable def idealLogNorm (I : Ideal R) : ℝ :=
  Real.log (Ideal.absNorm I)

/-- `ℓ(I ^ k) = k · ℓ(I)`。 -/
theorem idealLogNorm_pow (I : Ideal R) (k : ℕ) :
    idealLogNorm (R := R) (I ^ k) = k * idealLogNorm (R := R) I := by
  unfold idealLogNorm
  rw [map_pow, Nat.cast_pow, Real.log_pow]

/-- 素理想 `p` 的第 `k` 次幂贡献 `k · log N(p)`；每增加一次幂贡献 `log N(p)`。 -/
theorem idealLogNorm_prime_pow (p : Ideal R) (k : ℕ) :
    idealLogNorm (R := R) (p ^ k) = k * Real.log (Ideal.absNorm p) := by
  rw [idealLogNorm_pow]
  unfold idealLogNorm
  ring

end IdealReadings

section Aggregate

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

/-- 只保留整数范数的聚合读数：把范数为 `n` 的全部理想的 `ℓ` 相加。 -/
noncomputable def normAggregate (n : ℕ) : ℝ := by
  classical
  letI := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := R) n).fintype
  exact ∑ I : {I : Ideal R // Ideal.absNorm I = n}, idealLogNorm (R := R) I.1

/-- 聚合后只剩纤维基数乘以 `log n`。 -/
theorem normAggregate_eq_card_mul_log (n : ℕ) :
    @normAggregate R _ _ _ n =
      (Nat.card {I : Ideal R // Ideal.absNorm I = n}) * Real.log n := by
  classical
  letI := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := R) n).fintype
  unfold normAggregate
  have hlog : ∀ I : {I : Ideal R // Ideal.absNorm I = n},
      idealLogNorm (R := R) I.1 = Real.log n := by
    intro I
    unfold idealLogNorm
    rw [I.2]
  rw [Finset.sum_congr rfl (fun I _ => hlog I), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

end Aggregate

section GaussianCollision

/-- `2+i` 与 `2-i` 是不同的高斯整数，却具有相同的元素范数 `5`。
在理想层面它们生成两个不同素理想；只保留范数的读法无法区分二者。 -/
theorem gaussian_split_same_norm :
    (2 + Zsqrtd.sqrtd : GaussianInt).norm = 5 ∧
      (2 - Zsqrtd.sqrtd : GaussianInt).norm = 5 ∧
      (2 + Zsqrtd.sqrtd : GaussianInt) ≠ 2 - Zsqrtd.sqrtd := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Zsqrtd.norm]
  · simp [Zsqrtd.norm]
  · intro h
    have := congrArg Zsqrtd.im h
    simp at this

end GaussianCollision

end FormalDerivativeParity
