import FormalDerivativeFermat.Experiments.FermatCubicLocalization
import FormalDerivativeFermat.Experiments.FermatCurveDerivation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# 属一费马三次曲线上 `η` 的点态阶

验收目标 `div(η) = -S_0 - S_1 + 2 S_∞` 的逐点内容：

* 函数域归约：切向导子 `D`（`D u = v^2`，`D v = -u^2`）满足
  `3 (D u / u - D v / v) = 3 / (u v)`，且 `D u / v^2 = 1`，
  即 `η = (3/(uv)) · ω` 在 `ω(D) = 1` 处的取值；
* 分裂恒等式：`(v-1)(v-ζ)(v-ζ²) = v³ - 1` 在任意交换 `K`-代数元素上成立；
* 纤维穷尽（仿射图，素理想）：含 `u` 的素理想必含某个 `v - ζ`；
* Taylor 展开：`g - g(a,b) ∈ (X₀ - a, X₁ - b)`。
-/

namespace FormalDerivative

open MvPolynomial

set_option maxHeartbeats 4000000

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-! ## Taylor 展开 -/

/-- 两变量 Taylor：`g - g(a,b) ∈ (X₀ - a, X₁ - b)`。 -/
theorem taylor_mem_span (g : MvPolynomial (Fin 2) K) (a b : K) :
    g - C (eval ![a, b] g) ∈
      Ideal.span {X 0 - C a, X 1 - C b} := by
  refine MvPolynomial.induction_on
      (motive := fun h => h - C (eval ![a, b] h) ∈
        Ideal.span {X 0 - C a, X 1 - C b})
      g (fun c => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · simp
  · have hcadd : (C : K →+* MvPolynomial (Fin 2) K) (eval ![a, b] (p + q)) =
      C (eval ![a, b] p) + C (eval ![a, b] q) := by
      simp only [map_add]
    have h : (p + q) - C (eval ![a, b] (p + q)) =
      (p - C (eval ![a, b] p)) + (q - C (eval ![a, b] q)) := by
      rw [hcadd]
      abel
    rw [h]
    exact Ideal.add_mem _ hp hq
  · have hev : eval ![a, b] (p * X i) = eval ![a, b] p * eval ![a, b] (X i) :=
      map_mul _ _ _
    have hkey : p * X i - C (eval ![a, b] p * eval ![a, b] (X i)) =
        (p - C (eval ![a, b] p)) * X i +
          C (eval ![a, b] p) * (X i - C (eval ![a, b] (X i))) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel, map_mul]
    rw [hev, hkey]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    have hmem : X i - C (eval ![a, b] (X i)) ∈
        Ideal.span {X 0 - C a, X 1 - C b} := by
      match i with
      | 0 =>
          rw [show eval ![a, b] (X 0) = a from by simp]
          exact Ideal.subset_span (Or.inl rfl)
      | 1 =>
          rw [show eval ![a, b] (X 1) = b from by simp]
          exact Ideal.subset_span (Or.inr rfl)
    exact Ideal.mul_mem_left _ _ hmem

/-! ## 函数域归约 `η(D) = 3/(uv)` -/

/-- `ω(D) = 1`：`ω = du / v^2` 在切向导子处取值 `1`。 -/
theorem curveOmega_on_D :
    curveFunctionFieldDerivation K (curveU K) / (curveV K) ^ 2 = 1 := by
  rw [curveFunctionFieldDerivation_u]
  exact div_self (pow_ne_zero 2 (curveV_ne_zero K))

/-- `η(D) = 3/(uv)`：对数微分差在切向导子处等于乘法因子。 -/
theorem curveEta_on_D :
    3 * (curveFunctionFieldDerivation K (curveU K) / curveU K -
        curveFunctionFieldDerivation K (curveV K) / curveV K) =
      3 / (curveU K * curveV K) := by
  rw [curveFunctionFieldDerivation_u, curveFunctionFieldDerivation_v]
  have hu : curveU K ≠ 0 := curveU_ne_zero K
  have hv : curveV K ≠ 0 := curveV_ne_zero K
  field_simp [hu, hv]
  have h := curveU_pow_add_curveV_pow K
  have h2 : curveV K ^ 3 - -curveU K ^ 3 = curveU K ^ 3 + curveV K ^ 3 := by ring
  rw [h2, h]
  ring

/-! ## 分裂恒等式与纤维穷尽 -/

/-- 非平凡三次单位根满足 `1 + ζ + ζ² = 0`。 -/
theorem cube_root_sum_zero {ζ : K} (hζ : ζ ^ 3 = 1) (h1 : ζ ≠ 1) :
    (1 : K) + ζ + ζ ^ 2 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
    rw [show (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 by ring, hζ]
    ring
  rcases mul_eq_zero.mp h with hc | hc
  · exact absurd hc (sub_ne_zero_of_ne h1)
  · exact hc

/-- 分裂恒等式：任意交换 `K`-代数元素 `v` 满足
`(v-1)(v-ζ)(v-ζ²) = v³ - 1`（`ζ` 为非平凡三次单位根）。 -/
theorem cube_one_factor {A : Type*} [CommRing A] [Algebra K A]
    {ζ : K} (hζ : ζ ^ 3 = 1) (h1 : ζ ≠ 1) (v : A) :
    (v - 1) * (v - algebraMap K A ζ) * (v - algebraMap K A (ζ ^ 2)) = v ^ 3 - 1 := by
  have hz : (1 : K) + ζ + ζ ^ 2 = 0 := cube_root_sum_zero hζ h1
  have hz2 : ζ * ζ ^ 2 = (1 : K) := by
    calc ζ * ζ ^ 2 = ζ ^ 3 := by rw [← pow_succ']
      _ = 1 := hζ
  have hsum0 : (1 : A) + algebraMap K A ζ + algebraMap K A (ζ ^ 2) = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (algebraMap K A) hz
  have hc2 : algebraMap K A ζ * algebraMap K A (ζ ^ 2) = 1 := by
    simpa only [map_mul, map_one] using congrArg (algebraMap K A) hz2
  have hc3 : algebraMap K A ζ + algebraMap K A (ζ ^ 2) + 1 = 0 := by
    rw [add_comm, ← add_assoc, hsum0]
  calc (v - 1) * (v - algebraMap K A ζ) * (v - algebraMap K A (ζ ^ 2))
      = v ^ 3 - (1 + algebraMap K A ζ + algebraMap K A (ζ ^ 2)) * v ^ 2
          + (algebraMap K A ζ + algebraMap K A (ζ ^ 2)
              + algebraMap K A ζ * algebraMap K A (ζ ^ 2)) * v
          - algebraMap K A ζ * algebraMap K A (ζ ^ 2) := by ring
    _ = v ^ 3 - (1 + algebraMap K A ζ + algebraMap K A (ζ ^ 2)) * v ^ 2
          + (algebraMap K A ζ + algebraMap K A (ζ ^ 2) + 1) * v - 1 := by rw [hc2]
    _ = v ^ 3 - 1 := by rw [hsum0, hc3]; simp

/-- 代数闭域上存在非平凡三次单位根。 -/
theorem exists_primitive_cube_root [IsAlgClosed K] :
    ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have hdeg : ((Polynomial.X : Polynomial K) ^ 2 + Polynomial.X + 1).degree = 2 :=
    by compute_degree!
  obtain ⟨ω, hω⟩ :=
    IsAlgClosed.exists_root (p := (Polynomial.X : Polynomial K) ^ 2 + Polynomial.X + 1)
      (by rw [hdeg]; simp)
  have hroot : ω ^ 2 + ω + 1 = 0 := by
    simpa using hω
  refine ⟨ω, ?_, ?_⟩
  · have h : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
    rw [hroot, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro h1
    rw [h1] at hroot
    norm_num at hroot

/-- 纤维穷尽（`f = 0`）：含关系与 `X₀` 的素理想必含某个 `X₁ - z`（`z³ = 1`）。 -/
theorem fiber_zero_exhaustive [IsAlgClosed K]
    {P : Ideal (MvPolynomial (Fin 2) K)} (hP : P.IsPrime)
    (hF : curveRelation K 3 ∈ P) (hu : X 0 ∈ P) :
    ∃ z : K, z ^ 3 = 1 ∧ X 1 - C z ∈ P := by
  obtain ⟨ω, hω3, hω1⟩ :=
    (exists_primitive_cube_root : ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1)
  have hfac : (X 1 : MvPolynomial (Fin 2) K) ^ 3 - 1 =
      (X 1 - C 1) * (X 1 - C ω) * (X 1 - C (ω ^ 2)) :=
    (cube_one_factor hω3 hω1 (X 1)).symm
  have h13 : X 1 ^ 3 - 1 ∈ P := by
    have h : (X 1 : MvPolynomial (Fin 2) K) ^ 3 - 1 =
        curveRelation K 3 - X 0 ^ 3 := by
      show X 1 ^ 3 - 1 = (X 0 ^ 3 + X 1 ^ 3 - 1) - X 0 ^ 3
      ring
    have hX02 : X 0 * X 0 ∈ P := Ideal.mul_mem_left _ (X 0) hu
    have hX03 : X 0 ^ 3 ∈ P := by
      have hx : (X 0 : MvPolynomial (Fin 2) K) ^ 3 = X 0 * (X 0 * X 0) := by ring
      rw [hx]
      exact Ideal.mul_mem_left _ (X 0) hX02
    rw [h]
    exact Ideal.sub_mem _ hF hX03
  rw [hfac] at h13
  rcases hP.mem_or_mem h13 with hprod | h3
  · rcases hP.mem_or_mem hprod with h | h2
    · exact ⟨1, one_pow 3, h⟩
    · exact ⟨ω, hω3, h2⟩
  · exact ⟨ω ^ 2, by
      have h6 : (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      rw [h6, hω3, one_pow], h3⟩

/-- 纤维穷尽（`f = 1`）：含关系与 `X₁` 的素理想必含某个 `X₀ - z`（`z³ = 1`）。 -/
theorem fiber_one_exhaustive [IsAlgClosed K]
    {P : Ideal (MvPolynomial (Fin 2) K)} (hP : P.IsPrime)
    (hF : curveRelation K 3 ∈ P) (hv : X 1 ∈ P) :
    ∃ z : K, z ^ 3 = 1 ∧ X 0 - C z ∈ P := by
  obtain ⟨ω, hω3, hω1⟩ :=
    (exists_primitive_cube_root : ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1)
  have hfac : (X 0 : MvPolynomial (Fin 2) K) ^ 3 - 1 =
      (X 0 - C 1) * (X 0 - C ω) * (X 0 - C (ω ^ 2)) :=
    (cube_one_factor hω3 hω1 (X 0)).symm
  have h03 : X 0 ^ 3 - 1 ∈ P := by
    have h : (X 0 : MvPolynomial (Fin 2) K) ^ 3 - 1 =
        curveRelation K 3 - X 1 ^ 3 := by
      show X 0 ^ 3 - 1 = (X 0 ^ 3 + X 1 ^ 3 - 1) - X 1 ^ 3
      ring
    have hX12 : X 1 * X 1 ∈ P := Ideal.mul_mem_left _ (X 1) hv
    have hX13 : X 1 ^ 3 ∈ P := by
      have hx : (X 1 : MvPolynomial (Fin 2) K) ^ 3 = X 1 * (X 1 * X 1) := by ring
      rw [hx]
      exact Ideal.mul_mem_left _ (X 1) hX12
    rw [h]
    exact Ideal.sub_mem _ hF hX13
  rw [hfac] at h03
  rcases hP.mem_or_mem h03 with hprod | h3
  · rcases hP.mem_or_mem hprod with h | h2
    · exact ⟨1, one_pow 3, h⟩
    · exact ⟨ω, hω3, h2⟩
  · exact ⟨ω ^ 2, by
      have h6 : (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      rw [h6, hω3, one_pow], h3⟩

end FormalDerivative
