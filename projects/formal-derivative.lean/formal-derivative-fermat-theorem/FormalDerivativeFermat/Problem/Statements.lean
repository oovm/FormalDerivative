import FormalDerivativeFermat.RationalFunction

/-!
# 费马问题的统一陈述

本文件区分三种常被混用的“非平凡”：

1. 非零解 `a^n + b^n = c^n`，且 `a b c ≠ 0`；
2. 射影点 `u^n + v^n = 1`，由 `c ≠ 0` 时的 `(a / c, b / c)` 得到；
3. 相对常数域 `k` 的射影非常数：`u` 或 `v` 不来自 `k`。

分量非常数不等于射影非常数。`K⟮X⟯` 中把常数解整体乘以 `X`，
三个分量都非常数，但归一化后的 `(a / c, b / c)` 仍是常数。
`projectively_nonconstant_false_of_scaled` 记录这一点。
-/

namespace FormalDerivative

open scoped RatFunc

/-- 固定指数 `n` 的非零费马解。 -/
def FermatTriple {K : Type*} [Field K] (n : ℕ) (a b c : K) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ n + b ^ n = c ^ n

/-- 归一化 `c = 1` 后的射影费马点。 -/
def ProjectiveFermatPoint {K : Type*} [Field K] (n : ℕ) (u v : K) : Prop :=
  u ^ n + v ^ n = 1

/-- 相对于常数域 `k`，射影点 `(u, v)` 是射影非常数的：至少一个坐标不来自 `k`。 -/
def ProjectiveNonconstant {k K : Type*} [Field k] [Field K] [Algebra k K]
    (u v : K) : Prop :=
  (¬ ∃ c : k, u = algebraMap k K c) ∨ (¬ ∃ c : k, v = algebraMap k K c)

/-- 非零解与射影点的对应，前提是 `c ≠ 0`。 -/
theorem fermatTriple_iff_projective {K : Type*} [Field K] {n : ℕ} {a b c : K}
    (hc : c ≠ 0) :
    FermatTriple n a b c ↔
      a ≠ 0 ∧ b ≠ 0 ∧ ProjectiveFermatPoint n (a / c) (b / c) := by
  constructor
  · rintro ⟨ha, hb, _, h⟩
    refine ⟨ha, hb, ?_⟩
    unfold ProjectiveFermatPoint
    rw [div_pow, div_pow, ← add_div, h, div_self (pow_ne_zero n hc)]
  · rintro ⟨ha, hb, h⟩
    unfold ProjectiveFermatPoint at h
    refine ⟨ha, hb, hc, ?_⟩
    have hcne : c ^ n ≠ 0 := pow_ne_zero n hc
    have h' := congrArg (fun t => t * c ^ n) h
    rw [div_pow, div_pow, add_mul, div_mul_cancel₀ _ hcne,
      div_mul_cancel₀ _ hcne, one_mul] at h'
    exact h'

/-- 非零解对整体缩放封闭。 -/
theorem fermatTriple_smul_iff {K : Type*} [Field K] {n : ℕ} {a b c t : K}
    (ht : t ≠ 0) :
    FermatTriple n (t * a) (t * b) (t * c) ↔ FermatTriple n a b c := by
  constructor
  · rintro ⟨ha, hb, hc, h⟩
    refine ⟨(mul_ne_zero_iff.mp ha).2, (mul_ne_zero_iff.mp hb).2,
      (mul_ne_zero_iff.mp hc).2, ?_⟩
    have htne : t ^ n ≠ 0 := pow_ne_zero n ht
    have h' : t ^ n * (a ^ n + b ^ n) = t ^ n * c ^ n := by
      rw [mul_add]
      simpa [mul_pow] using h
    exact mul_left_cancel₀ htne h'
  · rintro ⟨ha, hb, hc, h⟩
    refine ⟨mul_ne_zero ht ha, mul_ne_zero ht hb, mul_ne_zero ht hc, ?_⟩
    have h' : t ^ n * (a ^ n + b ^ n) = t ^ n * c ^ n := by rw [h]
    simpa [mul_pow, mul_add] using h'

/-- 常数解乘 `X` 后，归一化坐标仍是常数：分量非常数不等于射影非常数。 -/
theorem ratFunc_scaled_projective_constant {K : Type*} [Field K] {a b c : K} :
    ∃ u v : K,
      (RatFunc.C a * RatFunc.X : K⟮X⟯) / (RatFunc.C c * RatFunc.X) = RatFunc.C u ∧
      (RatFunc.C b * RatFunc.X : K⟮X⟯) / (RatFunc.C c * RatFunc.X) = RatFunc.C v := by
  refine ⟨a / c, b / c, ?_, ?_⟩
  · rw [mul_div_mul_right _ _ RatFunc.X_ne_zero, map_div₀]
  · rw [mul_div_mul_right _ _ RatFunc.X_ne_zero, map_div₀]

/-- 缩放后的解不是射影非常数。 -/
theorem projectively_nonconstant_false_of_scaled {K : Type*} [Field K] {a b c : K} :
    ¬ ProjectiveNonconstant (k := K) (K := K⟮X⟯)
      ((RatFunc.C a * RatFunc.X) / (RatFunc.C c * RatFunc.X))
      ((RatFunc.C b * RatFunc.X) / (RatFunc.C c * RatFunc.X)) := by
  obtain ⟨u, v, hu, hv⟩ := ratFunc_scaled_projective_constant (K := K) (a := a) (b := b) (c := c)
  rintro (hbad | hbad)
  · exact hbad ⟨u, hu⟩
  · exact hbad ⟨v, hv⟩

end FormalDerivative
