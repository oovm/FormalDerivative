import FormalDerivative.Algebra.FunctionFieldCanonicalAssembly

/-!
# 由函数域 Mason–Stothers 得到费马解的高度界

对 `u^n + v^n = 1`，把 Mason 用于 `a=u^n`、`b=v^n`、`c=1`。
三个逐点阶是 `n·ord u`、`n·ord v`、`0`，因此离散度若非零就至少为 `n`。
结合次数配平 `spreadDegree = 3h(u^n)` 与乘积公式，得到

`(n-3) h(u) ≤ 2*twoChartArithmeticGenus - 2`，

其中 `h(u,v) = -minOrderDegree u v 1` 是 abc 最小阶高度。
在 `FermatAbcConsequences` 中，费马关系将进一步证明它等于通常真实除子的负极部次数。
本文件只使用现有两图算术亏格；一般几何亏格与映射次数 `e` 的识别另属后续工作。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-- `1` 的真实除子为零。无穷远图只保留 `X = ∞` 上方的位置，
因此这里直接使用无穷远部分除子的零化定理。 -/
@[simp]
theorem trueDivisorFinsupp_one : trueDivisorFinsupp F K (1 : K) = 0 := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp [trueDivisorFinsupp_inl, principalDivisor_one]
  · simp [trueDivisorFinsupp_inr, infinityPartFinsupp_one]

/-- 真实除子对幂的公式。 -/
theorem trueDivisorFinsupp_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    trueDivisorFinsupp F K (x ^ n) = n • trueDivisorFinsupp F K x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, trueDivisorFinsupp_mul F K (pow_ne_zero n hx) hx, ih,
        succ_nsmul]

/-- 非负整数倍与三个数的最小值可交换。 -/
theorem min_three_natCast_mul (a b : ℤ) (n : ℕ) :
    min ((n : ℤ) * a) (min ((n : ℤ) * b) 0) =
      (n : ℤ) * min a (min b 0) := by
  have hn : 0 ≤ (n : ℤ) := by positivity
  calc
    min ((n : ℤ) * a) (min ((n : ℤ) * b) 0) =
        min ((n : ℤ) * a) (min ((n : ℤ) * b) ((n : ℤ) * 0)) := by rw [mul_zero]
    _ = min ((n : ℤ) * a) ((n : ℤ) * min b 0) := by
      rw [mul_min_of_nonneg b 0 hn]
    _ = (n : ℤ) * min a (min b 0) := by
      rw [mul_min_of_nonneg a (min b 0) hn]

/-- 三个主除子的最小值在幂次共同伸缩下的公式。 -/
theorem divisorMin_pow_right {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    divisorMin F K (trueDivisorFinsupp F K (u ^ n))
        (trueDivisorFinsupp F K (v ^ n)) (trueDivisorFinsupp F K 1) =
      n • divisorMin F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) := by
  rw [trueDivisorFinsupp_pow F K hu, trueDivisorFinsupp_pow F K hv,
    trueDivisorFinsupp_one]
  apply Finsupp.ext
  intro P
  simp only [divisorMin_apply, Finsupp.smul_apply, Finsupp.zero_apply,
    nsmul_eq_mul]
  rcases P with P | P
  · simp only [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P hu,
      principalDivisor_eq_placeOrder F K P hv]
    exact min_three_natCast_mul (placeOrder F K P u) (placeOrder F K P v) n
  · simp only [trueDivisorFinsupp_inr, infinityPartFinsupp_apply]
    split_ifs with hmem
    · simp only [infinityPrincipalDivisor_eq_infinityOrder F K P hu,
        infinityPrincipalDivisor_eq_infinityOrder F K P hv]
      exact min_three_natCast_mul (infinityOrder F K P u)
        (infinityOrder F K P v) n
    · simp

/-- 真实除子的幂在任意位置的系数都是原系数的 `n` 倍。 -/
theorem trueDivisorFinsupp_pow_apply {u : K} (hu : u ≠ 0) (n : ℕ) (P : Place F K) :
    trueDivisorFinsupp F K (u ^ n) P =
      (n : ℤ) * trueDivisorFinsupp F K u P := by
  rw [trueDivisorFinsupp_pow F K hu]
  simp

/-- 幂次解在每个位置的离散度是原离散度的 `n` 倍。 -/
theorem divisorSpread_pow_right_apply {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (n : ℕ) (P : Place F K) :
    divisorSpread F K (trueDivisorFinsupp F K (u ^ n))
        (trueDivisorFinsupp F K (v ^ n)) (trueDivisorFinsupp F K 1) P =
      (n : ℤ) * divisorSpread F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) P := by
  rw [divisorSpread_apply, divisorSpread_apply]
  simp only [trueDivisorFinsupp_pow_apply F K hu n P,
    trueDivisorFinsupp_pow_apply F K hv n P,
    show trueDivisorFinsupp F K (1 : K) P = 0 by
      rw [trueDivisorFinsupp_one]
      rfl]
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hmax :
      max ((n : ℤ) * trueDivisorFinsupp F K u P)
          (max ((n : ℤ) * trueDivisorFinsupp F K v P) 0) =
        (n : ℤ) * max (trueDivisorFinsupp F K u P)
          (max (trueDivisorFinsupp F K v P) 0) := by
    rw [mul_max_of_nonneg _ _ hn, mul_max_of_nonneg _ _ hn, mul_zero]
  rw [hmax, min_three_natCast_mul, ← mul_sub]

/-- 若费马幂次解在某位置有离散度，则该离散度至少为 `n`。 -/
theorem natCast_le_divisorSpread_pow {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (n : ℕ) (P : Place F K)
    (hP : divisorSpread F K (trueDivisorFinsupp F K (u ^ n))
      (trueDivisorFinsupp F K (v ^ n)) (trueDivisorFinsupp F K 1) P ≠ 0) :
    (n : ℤ) ≤ divisorSpread F K (trueDivisorFinsupp F K (u ^ n))
      (trueDivisorFinsupp F K (v ^ n)) (trueDivisorFinsupp F K 1) P := by
  rw [divisorSpread_pow_right_apply F K hu hv n P] at hP ⊢
  have hnonneg := divisorSpread_nonneg F K (trueDivisorFinsupp F K u)
    (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) P
  have hpos : 0 < divisorSpread F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) P := by
    rcases lt_or_eq_of_le hnonneg with h | h
    · exact h
    · exact False.elim (hP (by rw [← h, mul_zero]))
  have hone : 1 ≤ divisorSpread F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) P := by omega
  nlinarith

/-- `n · R ≤ spreadDegree`，其中 `R=spreadSupportDegree` 按剩余域次数加权。 -/
theorem n_mul_spreadSupportDegree_le_spreadDegree {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    (n : ℤ) * spreadSupportDegree F K (u ^ n) (v ^ n) 1 ≤
      spreadDegree F K (u ^ n) (v ^ n) 1 := by
  let D := divisorSpread F K (trueDivisorFinsupp F K (u ^ n))
    (trueDivisorFinsupp F K (v ^ n)) (trueDivisorFinsupp F K 1)
  rw [spreadSupportDegree, spreadDegree, fullDivisorDegree_eq_sum_support]
  have hsum : (n : ℤ) * supportDegree F K D =
      ∑ P ∈ D.support, (n : ℤ) * (placeDegreeFull F K P : ℤ) := by
    rw [supportDegree, Finset.mul_sum]
  rw [hsum]
  clear hsum
  refine Finset.sum_le_sum ?_
  intro P hP
  have hP0 : D P ≠ 0 := Finsupp.mem_support_iff.mp hP
  have hle := natCast_le_divisorSpread_pow F K hu hv n P hP0
  have hdeg : 0 ≤ (placeDegreeFull F K P : ℤ) := by positivity
  exact mul_le_mul_of_nonneg_right hle hdeg

/-- 全除子次数对自然数数乘是线性的。 -/
theorem fullDivisorDegree_nsmul (n : ℕ) (D : Place F K →₀ ℤ) :
    fullDivisorDegree F K (n • D) = (n : ℤ) * fullDivisorDegree F K D := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, fullDivisorDegree_add, ih]
      push_cast
      ring

/-- 最小阶次数在取 `n` 次幂时乘以 `n`。 -/
theorem minOrderDegree_pow_right {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    minOrderDegree F K (u ^ n) (v ^ n) 1 = n * minOrderDegree F K u v 1 := by
  unfold minOrderDegree
  rw [divisorMin_pow_right F K hu hv n, fullDivisorDegree_nsmul]

/-- abc 最小阶高度 `h(u,v)=-minOrderDegree u v 1`。
在费马关系下它等于 `FermatAbcConsequences.poleDegree u`。 -/
noncomputable def poleHeight (u v : K) : ℤ := -minOrderDegree F K u v 1

/-- 幂次解的高度齐次性。 -/
theorem poleHeight_pow {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    poleHeight F K (u ^ n) (v ^ n) = n * poleHeight F K u v := by
  rw [poleHeight, poleHeight, minOrderDegree_pow_right F K hu hv n]
  ring

/-- 费马关系给出 `spreadDegree (u^n,v^n,1) = 3*h(u^n,v^n)`。 -/
theorem spreadDegree_pow_eq_three_mul_poleHeight {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u ^ n + v ^ n = 1) :
    spreadDegree F K (u ^ n) (v ^ n) 1 =
      3 * poleHeight F K (u ^ n) (v ^ n) := by
  have hnp : u ^ n ≠ 0 := pow_ne_zero n hu
  have hnq : v ^ n ≠ 0 := pow_ne_zero n hv
  have hbal := three_mul_minOrderDegree_add_spreadDegree F K hnp hnq h one_ne_zero
  rw [poleHeight]
  linarith

/-- **特征零费马高度界（两图算术亏格形式）**。

若 `D(u^n) ≠ 0`（特征零且 `u^n` 非常数时成立），则
`(n-3) h(u,v) ≤ 2g_a-2`，其中 `h(u,v)=poleHeight u v` 是 abc 最小阶高度。 -/
theorem functionField_fermat_height_bound (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : D (u ^ n) ≠ 0) :
    ((n : ℤ) - 3) * poleHeight F K u v ≤
      2 * twoChartArithmeticGenus F K - 2 := by
  have hnp : u ^ n ≠ 0 := pow_ne_zero n hu
  have hnq : v ^ n ≠ 0 := pow_ne_zero n hv
  have hWform : D (u ^ n) =
      1 * D (u ^ n) - (u ^ n) * D (1 : K) := by
    rw [hD.map_one]
    ring
  have hab : u ^ n + v ^ n = 1 := h
  have hmason := mason_classical_unconditional F K D hD hDmap
    hnp hnq one_ne_zero hab hWform hW
  have hsupport := n_mul_spreadSupportDegree_le_spreadDegree F K hu hv n
  have hbalance := spreadDegree_pow_eq_three_mul_poleHeight F K hu hv h
  have hpow := poleHeight_pow F K hu hv n
  have hmin : minOrderDegree F K (u ^ n) (v ^ n) 1 =
      -poleHeight F K (u ^ n) (v ^ n) := by
    simp [poleHeight]
  rw [hmin] at hmason
  have hnpos : 0 < (n : ℤ) := by positivity
  rw [hbalance, hpow] at hsupport
  nlinarith [hmason, hsupport]

#print axioms functionField_fermat_height_bound
#print axioms n_mul_spreadSupportDegree_le_spreadDegree
#print axioms poleHeight_pow

end

end FormalDerivative
