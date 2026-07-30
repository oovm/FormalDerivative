import FormalDerivative.Algebra.FunctionFieldDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldPole

/-!
# 导数逐点看见高重数（一般函数域，蓝图第 3 条）

把 `Multiplicity.lean` 里 `F[X]` 的
`divRadical (A³ − B²) ∣ Wronskian(A³, −B²)` 提升到两图函数域框架的
逐点版本。对 Mordell 关系 `w = u³ − v²` 与任意导子 `D`：

* `mordell_wronskian_factor`：Wronskian 的纯代数因子化
  `w·D(u³) − u³·D(w) = u²·v·(2u·Dv − 3v·Du)`，
  说明 `w` 的重数信息全部由导数项 `G = 2u·Dv − 3v·Du` 承载；
* `mordell_wronskian_symm`：对称形式 `v²·D(w) − w·D(v²) = −(w·D(u³) − u³·D(w))`；
* `mordell_wronskian_placeOrder_ge`：**逐点重数界**——在 `u` 为单位的有限位 `P`，
  `ord_P(W) ≥ ord_P(w) − 1 − v_P(𝔇)`，其中 `𝔇` 是 `K/F(X)` 的不同；
  证明只用核心的 `placeOrder_derivative_unit_ge` 与
  `placeOrder_derivative_ge_sub_one`，特征任意（Frobenius 位由
  `D(u³) = 0` 分支自动处理，此时 `W = −u³·D(w)` 直接给出界）；
* `mordell_high_mult_wronskian_pos`：推论——`ord_P(w) ≥ 2 + v_P(𝔇)` 的
  高重数位必落在 `W` 的支撑里，即重数超额部分被导数（不同修正后的
  Wronskian 除子）逐点控制。

这是骨干不等式 `szpiro_backbone` 到导体口径之间的逐点桥：
求和后得到「`w` 的超额重数除子 ≤ div(W) + 不同除子」。
-/

namespace FormalDerivative.Szpiro

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

/-- **Mordell Wronskian 因子化**：`w = u³ − v²` 时
`w·D(u³) − u³·D(w) = u²·v·(2u·Dv − 3v·Du)`。 -/
theorem mordell_wronskian_factor (D : K → K) (hD : IsDerivation D)
    {u v w : K} (hrel : u ^ 3 - v ^ 2 = w) :
    w * D (u ^ 3) - u ^ 3 * D w = u ^ 2 * v * (2 * u * D v - 3 * v * D u) := by
  have h2u : D (u ^ 2) = (2 : K) * u * D u := by
    rw [show u ^ 2 = u * u by rw [pow_two], hD.map_mul]
    ring
  have h3u : D (u ^ 3) = (3 : K) * u ^ 2 * D u := by
    rw [show u ^ 3 = u * u ^ 2 by ring, hD.map_mul, h2u]
    ring
  have h2v : D (v ^ 2) = (2 : K) * v * D v := by
    rw [show v ^ 2 = v * v by rw [pow_two], hD.map_mul]
    ring
  have hdw : D w = D (u ^ 3) - D (v ^ 2) := by
    rw [← hrel, hD.map_sub]
  rw [hdw, h3u, h2v, ← hrel]
  ring

/-- **Wronskian 对称形式**：`v²·D(w) − w·D(v²) = −(w·D(u³) − u³·D(w))`。 -/
theorem mordell_wronskian_symm (D : K → K) (hD : IsDerivation D)
    {u v w : K} (hrel : u ^ 3 - v ^ 2 = w) :
    v ^ 2 * D w - w * D (v ^ 2) = -(w * D (u ^ 3) - u ^ 3 * D w) := by
  have h2u : D (u ^ 2) = (2 : K) * u * D u := by
    rw [show u ^ 2 = u * u by rw [pow_two], hD.map_mul]
    ring
  have h3u : D (u ^ 3) = (3 : K) * u ^ 2 * D u := by
    rw [show u ^ 3 = u * u ^ 2 by ring, hD.map_mul, h2u]
    ring
  have h2v : D (v ^ 2) = (2 : K) * v * D v := by
    rw [show v ^ 2 = v * v by rw [pow_two], hD.map_mul]
    ring
  have hdw : D w = D (u ^ 3) - D (v ^ 2) := by
    rw [← hrel, hD.map_sub]
  rw [hdw, h3u, h2v, ← hrel]
  ring

/-- **逐点重数界（有限位）**：在 `u` 为单位的有限位 `P`，Mordell Wronskian
`W = w·D(u³) − u³·D(w)` 满足

`ord_P(W) ≥ ord_P(w) − 1 − v_P(𝔇)`。

`D(u³) = 0` 的分支覆盖 Frobenius 型坏化：此时 `W = −u³·D(w)`，
界由 `placeOrder_derivative_ge_sub_one` 直接给出。 -/
theorem mordell_wronskian_placeOrder_ge
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {u w : K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hu0 : placeOrder F K P u = 0)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0) :
    placeOrder F K P (w * D (u ^ 3) - u ^ 3 * D w) ≥
      placeOrder F K P w - 1 - (differentExponent F K P : ℤ) := by
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hu30 : placeOrder F K P (u ^ 3) = 0 := by
    rw [placeOrder_pow F K P hu 3, hu0, mul_zero]
  by_cases hd : D (u ^ 3) = 0
  · have hdw : D w ≠ 0 := by
      intro hh
      rw [hh, hd, mul_zero, mul_zero, sub_zero] at hW0
      exact hW0 rfl
    rw [hd, mul_zero, zero_sub, placeOrder_neg,
      placeOrder_mul F K P hu3 hdw, hu30, zero_add]
    exact placeOrder_derivative_ge_sub_one F K θ hmon hmono D hD hDmap P hw hdw
  · have hdu : placeOrder F K P (D (u ^ 3)) ≥ -(differentExponent F K P : ℤ) :=
      placeOrder_derivative_unit_ge F K θ hmon hmono D hD hDmap P hu3 hu30
    by_cases hdw0 : D w = 0
    · rw [hdw0, mul_zero, sub_zero, placeOrder_mul F K P hw hd]
      omega
    · have hdw : D w ≠ 0 := hdw0
      have hx : placeOrder F K P w - 1 - (differentExponent F K P : ℤ) ≤
          placeOrder F K P (w * D (u ^ 3)) := by
        rw [placeOrder_mul F K P hw hd]
        omega
      have hy : placeOrder F K P w - 1 - (differentExponent F K P : ℤ) ≤
          placeOrder F K P (-(u ^ 3 * D w)) := by
        rw [placeOrder_neg, placeOrder_mul F K P hu3 hdw, hu30, zero_add]
        exact placeOrder_derivative_ge_sub_one F K θ hmon hmono D hD hDmap P hw hdw
      have hsum : w * D (u ^ 3) + -(u ^ 3 * D w) ≠ 0 := by
        rw [← sub_eq_add_neg]
        exact hW0
      have hmin := placeOrder_add_ge_min F K P
        (x := w * D (u ^ 3)) (y := -(u ^ 3 * D w)) hsum
      rw [sub_eq_add_neg]
      linarith [le_min hx hy, hmin]

/-- **高重数被导数看见**：`u` 为单位、`ord_P(w) ≥ 2 + v_P(𝔇)` 的有限位上，
Wronskian 在 `P` 处消失（`ord_P(W) ≥ 1`）。 -/
theorem mordell_high_mult_wronskian_pos
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {u w : K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hu0 : placeOrder F K P u = 0)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0)
    (hm : placeOrder F K P w ≥ 2 + (differentExponent F K P : ℤ)) :
    placeOrder F K P (w * D (u ^ 3) - u ^ 3 * D w) ≥ 1 :=
  le_trans (by omega)
    (mordell_wronskian_placeOrder_ge F K θ hmon hmono D hD hDmap P hu hw hu0 hW0)

/-- 有限位上真实除子的值就是 `placeOrder`。 -/
theorem trueDivisorFinsupp_inl_eq (P : FinitePlace F K) {x : K} (hx : x ≠ 0) :
    trueDivisorFinsupp F K x (Sum.inl P) = placeOrder F K P x := by
  rw [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P hx]

/-- **逐点重数界（真实除子口径）**：与 `mordell_wronskian_placeOrder_ge`
同一内容在 `trueDivisorFinsupp` 语言下的表述，可直接与骨干不等式拼接。 -/
theorem mordell_wronskian_ge_sub_one_trueDivisor
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {u w : K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hu0 : trueDivisorFinsupp F K u (Sum.inl P) = 0)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0) :
    trueDivisorFinsupp F K (w * D (u ^ 3) - u ^ 3 * D w) (Sum.inl P) ≥
      trueDivisorFinsupp F K w (Sum.inl P) - 1 - (differentExponent F K P : ℤ) := by
  have hu0' : placeOrder F K P u = 0 := by
    rw [← trueDivisorFinsupp_inl_eq F K P hu]
    exact hu0
  rw [trueDivisorFinsupp_inl_eq F K P hW0, trueDivisorFinsupp_inl_eq F K P hw]
  exact mordell_wronskian_placeOrder_ge F K θ hmon hmono D hD hDmap P hu hw hu0' hW0

end

end FormalDerivative.Szpiro
