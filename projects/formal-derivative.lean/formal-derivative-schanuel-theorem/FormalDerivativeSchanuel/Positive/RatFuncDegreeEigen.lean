import Mathlib.FieldTheory.RatFunc.Degree

/-!
# 有理函数次数排除正幂差分特征向量

对 \(\sigma\) 保持 `intDegree` 的系数扭转，若 `a ≠ 0` 且 `intDegree a ≠ 0`，
则 `σ x = a^n*x` 在 `n ≠ 0` 时只有零解。这是 Kubota 同权归一化中
`hpos` 的直接算术验证，不需要完美闭包或有理数值阶。
-/

namespace FormalDerivativeSchanuel
namespace Kubota

open RatFunc

variable {K : Type*} [Field K]

/-- 非零有理函数的整数次数乘法公式。 -/
theorem intDegree_pow {a : RatFunc K} (ha : a ≠ 0) (n : ℕ) :
    intDegree (a ^ n) = (n : ℤ) * intDegree a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, intDegree_mul (pow_ne_zero n ha) ha, ih, Nat.cast_succ]
      ring

/-- **次数非零乘子排除正幂特征向量**。 -/
theorem no_eigen_positive_power_of_intDegree
    (σ : RatFunc K →+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a : RatFunc K} (ha : a ≠ 0) (hda : intDegree a ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {x : RatFunc K}
    (hx : σ x = a ^ n * x) : x = 0 := by
  by_contra hx0
  have hpow : a ^ n ≠ 0 := pow_ne_zero n ha
  have he := congrArg intDegree hx
  rw [hσ, intDegree_mul hpow hx0, intDegree_pow ha] at he
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  exact hda (mul_eq_zero.mp (by linarith) |>.resolve_left hn')

/-- `t - θ` 的次数为一，其中 `θ` 是外层有理函数中的常数。 -/
@[simp]
theorem intDegree_X_sub_C (θ : K) :
    intDegree (RatFunc.X - RatFunc.C θ : RatFunc K) = 1 := by
  have hC : (RatFunc.C θ : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C θ) := by
    rw [RatFunc.algebraMap_C]
  rw [← RatFunc.algebraMap_X, hC, ← map_sub, intDegree_polynomial]
  simp

/-- `(t-θ)⁻¹` 的次数为 `-1`。 -/
@[simp]
theorem intDegree_inv_X_sub_C (θ : K) :
    intDegree ((RatFunc.X - RatFunc.C θ)⁻¹ : RatFunc K) = -1 := by
  rw [intDegree_inv, intDegree_X_sub_C]

/-- 两个有理函数次数不同且 `deg y < deg x` 时，相加不会抵消 `x` 的顶项。 -/
theorem intDegree_add_eq_left_of_gt {x y : RatFunc K}
    (hx : x ≠ 0) (_hy : y ≠ 0) (hlt : intDegree y < intDegree x) :
    intDegree (x + y) = intDegree x := by
  have hxy : x + y ≠ 0 := by
    intro hzero
    have hxneg : x = -y := eq_neg_of_add_eq_zero_left hzero
    rw [hxneg, intDegree_neg] at hlt
    exact lt_irrefl _ hlt
  have hle := intDegree_add_le hxy
  rw [max_eq_left hlt.le] at hle
  by_contra hne
  have hltx : intDegree (x + y) < intDegree x := lt_of_le_of_ne hle hne
  have hback_ne : (x + y) + (-y) ≠ 0 := by
    have hid : (x + y) + (-y) = x := by ring
    rw [hid]
    exact hx
  have hback := intDegree_add_le hback_ne
  have hid : (x + y) + (-y) = x := by ring
  rw [hid, intDegree_neg] at hback
  have hmax : max (intDegree (x + y)) (intDegree y) < intDegree x :=
    max_lt hltx hlt
  exact (lt_irrefl _ (lt_of_le_of_lt hback hmax))

/-- 次数不同的两个非零有理函数，其和的次数等于较大者。 -/
theorem intDegree_add_eq_max_of_ne {x y : RatFunc K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : intDegree x ≠ intDegree y) :
    intDegree (x + y) = max (intDegree x) (intDegree y) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le, add_comm]
    exact intDegree_add_eq_left_of_gt hy hx hlt
  · rw [max_eq_left hgt.le]
    exact intDegree_add_eq_left_of_gt hx hy hgt

/-- **权重 `-1` 的非齐次差分方程的次数二分**：
`a*u = σu+R`、`deg a=-1` 且 `σ` 保次数时，`R=0` 迫使 `u=0`；否则
`u≠0` 且 `deg u=deg R`。第二种情形允许顶项抵消，不能进一步断言 `u` 为常数。 -/
theorem weight_equation_dichotomy
    (σ : RatFunc K →+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u R : RatFunc K} (hda : intDegree a = -1)
    (hu : a * u = σ u + R) :
    (R = 0 ∧ u = 0) ∨ (R ≠ 0 ∧ u ≠ 0 ∧ intDegree u = intDegree R) := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, intDegree_zero] at hda
    norm_num at hda
  by_cases hR : R = 0
  · left
    subst R
    have hu' : σ u = a ^ 1 * u := by simpa using hu.symm
    exact ⟨rfl, no_eigen_positive_power_of_intDegree σ hσ ha
      (by rw [hda]; norm_num) (n := 1) one_ne_zero hu'⟩
  · right
    have hu0 : u ≠ 0 := by
      intro h
      subst u
      simp at hu
      exact hR hu.symm
    have hσu0 : σ u ≠ 0 := by
      intro h
      exact hu0 (RingHom.injective σ (by rw [h, map_zero]))
    refine ⟨hR, hu0, ?_⟩
    by_contra hne
    have hne' : intDegree (σ u) ≠ intDegree R := by
      rw [hσ]
      exact hne
    have hadd := intDegree_add_eq_max_of_ne hσu0 hR hne'
    have hdeg := congrArg intDegree hu
    rw [intDegree_mul ha hu0, hda, hadd, hσ] at hdeg
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le] at hdeg
      linarith
    · rw [max_eq_left hgt.le] at hdeg
      linarith

/-- 若已知非齐次项的 `t`-次数为 `0`，非零解也有次数 `0`。 -/
theorem weight_equation_degree_zero
    (σ : RatFunc K →+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u R : RatFunc K} (hda : intDegree a = -1)
    (hu : a * u = σ u + R) (hR : R ≠ 0) (hdR : intDegree R = 0) :
    u ≠ 0 ∧ intDegree u = 0 := by
  obtain ⟨_, hu0, hdu⟩ := (weight_equation_dichotomy σ hσ hda hu).resolve_left
    (fun h => hR h.1)
  exact ⟨hu0, hdu.trans hdR⟩

end Kubota
end FormalDerivativeSchanuel
