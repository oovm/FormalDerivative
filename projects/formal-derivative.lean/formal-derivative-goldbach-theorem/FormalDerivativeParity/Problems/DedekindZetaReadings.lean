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
- `idealLogNorm_prime_pow`：`ℓ(p ^ k) = k · log N(p)`；
- `idealLogNorm_prime_pow_succ_sub`：相邻幂的读数差为 `log N(p)`，
  这才是 Euler 乘积对数导数中每个素理想幂的权重。两种读数不要混用；
- `normAggregate` 与 `normAggregate_eq_card_mul_log`：只保留整数范数的读法
  把范数为 `n` 的全部理想聚合成

      (#{I | N(I) = n}) · log n,

  也就是说，聚合后唯一剩下的信息是纤维的基数与 `log n`；
  理想符号本身（例如 `(2+i)` 与 `(2-i)`，它们不相伴、主理想不同，
  却同元素范数）被丢掉了。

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

/-- 素理想 `p` 的第 `k` 次幂的**理想读数**是 `k · log N(p)`。 -/
theorem idealLogNorm_prime_pow (p : Ideal R) (k : ℕ) :
    idealLogNorm (R := R) (p ^ k) = k * Real.log (Ideal.absNorm p) := by
  rw [idealLogNorm_pow]
  unfold idealLogNorm
  ring

/-- 相邻幂的读数差是 `log N(p)`；这正是 Euler 乘积**对数导数**中
每个素理想幂的权重，区别于上式中的 `k · log N(p)`。 -/
theorem idealLogNorm_prime_pow_succ_sub (p : Ideal R) (k : ℕ) :
    idealLogNorm (R := R) (p ^ (k + 1)) - idealLogNorm (R := R) (p ^ k)
      = Real.log (Ideal.absNorm p) := by
  rw [idealLogNorm_prime_pow, idealLogNorm_prime_pow]
  push_cast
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

/-- `2+i` 与 `2-i` 不相伴：若相伴，则存在单位 `u` 使
`(2+i) * u = 2-i`；比较实部与虚部得到两条整数线性方程，`omega` 导出矛盾。 -/
theorem gaussian_two_add_i_not_associated :
    ¬ Associated (2 + Zsqrtd.sqrtd : GaussianInt) (2 - Zsqrtd.sqrtd) := by
  rintro ⟨u, hu⟩
  have hre := congrArg Zsqrtd.re hu
  have him := congrArg Zsqrtd.im hu
  simp at hre him
  omega

/-- 两个主理想不同：`(2+i) ≠ (2-i)`。 -/
theorem gaussian_span_two_add_i_ne_span_two_sub_i :
    Ideal.span ({2 + Zsqrtd.sqrtd} : Set GaussianInt) ≠
      Ideal.span ({2 - Zsqrtd.sqrtd} : Set GaussianInt) := by
  intro h
  exact gaussian_two_add_i_not_associated
    (Ideal.span_singleton_eq_span_singleton.mp h)

/-- `2+i` 与 `2-i` 有不同的理想标签，却具有相同的元素范数 `5`；
只保留范数的读法无法区分二者。 -/
theorem gaussian_split_same_norm :
    (2 + Zsqrtd.sqrtd : GaussianInt).norm = 5 ∧
      (2 - Zsqrtd.sqrtd : GaussianInt).norm = 5 ∧
      Ideal.span ({2 + Zsqrtd.sqrtd} : Set GaussianInt) ≠
        Ideal.span ({2 - Zsqrtd.sqrtd} : Set GaussianInt) :=
  ⟨by simp [Zsqrtd.norm], by simp [Zsqrtd.norm],
    gaussian_span_two_add_i_ne_span_two_sub_i⟩

end GaussianCollision

end FormalDerivativeParity
