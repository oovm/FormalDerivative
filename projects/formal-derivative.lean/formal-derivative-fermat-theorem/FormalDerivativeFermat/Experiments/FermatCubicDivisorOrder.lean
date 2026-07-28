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
* 局部参数：点 `(0, z)` 处 `u` 非零、不可逆、不被 `u²` 整除，`v` 可逆，
  且 `v - z = -u³ · ε⁻¹`（`ε` 单位）；点 `(z, 0)` 对称；
* 无穷远图 `r³ + 1 = t³`：`r³ + 1 = t³` 给出 `(r - ρ)(r² + rρ + ρ²) = t³`
  （`ρ³ = -1`），即 `1/(uv) = t²/r` 的 `+2` 结构。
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

/-- `1/(uv) = u⁻¹ · v⁻¹`：乘法因子的单位分解。 -/
theorem inv_uv_split :
    1 / (curveU K * curveV K) =
      (curveU K)⁻¹ * (curveV K)⁻¹ := by
  rw [div_eq_mul_inv, mul_inv_rev]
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

/-- 代数闭域上存在 `ρ` 使 `ρ³ = -1`（无穷远图的三个点）。 -/
theorem exists_neg_cube_root [IsAlgClosed K] :
    ∃ ρ : K, ρ ^ 3 = -1 := by
  obtain ⟨ρ, hρ⟩ :=
    IsAlgClosed.exists_root (p := (Polynomial.X : Polynomial K) ^ 3 + 1)
      (by
        have hdeg : ((Polynomial.X : Polynomial K) ^ 3 + 1).degree = 3 :=
          by compute_degree!
        rw [hdeg]
        simp)
  refine ⟨ρ, ?_⟩
  have : ρ ^ 3 + 1 = 0 := by simpa using hρ
  linear_combination this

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

/-! ## 局部环、单位与局部参数 -/

/-- `(0, z)` 在曲线上（`z³ = 1`）。 -/
theorem point_on_curve_zero (z : K) (hz : z ^ 3 = 1) :
    (0 : K) ^ 3 + z ^ 3 = 1 := by
  rw [show (0 : K) ^ 3 = 0 from by norm_num, zero_add]
  exact hz

/-- `(z, 0)` 在曲线上（`z³ = 1`）。 -/
theorem point_on_curve_one (z : K) (hz : z ^ 3 = 1) :
    z ^ 3 + (0 : K) ^ 3 = 1 := by
  rw [show (0 : K) ^ 3 = 0 from by norm_num, add_zero]
  exact hz

/-- 点 `(a, b)` 处的坐标环局部化。 -/
noncomputable abbrev curvePointLocal (a b : K) (h : a ^ 3 + b ^ 3 = 1) : Type _ :=
  Localization (@Ideal.primeCompl (CurveRing K) _ (curvePointIdeal K a b h)
    (curvePointIdeal_isPrime K a b h))

/-- 局部环中的 `u`。 -/
noncomputable def curveLocalU (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    curvePointLocal a b h :=
  algebraMap (CurveRing K) _ (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
    (MvPolynomial.X 0))

/-- 局部环中的 `v`。 -/
noncomputable def curveLocalV (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    curvePointLocal a b h :=
  algebraMap (CurveRing K) _ (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
    (MvPolynomial.X 1))

/-- 坐标环中的关系 `ū³ + v̄³ = 1`。 -/
theorem curveUq_pow_add_curveVq_pow :
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) :
        CurveRing K) ^ 3 +
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) ^ 3 = 1 := by
  have h0 : Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
      (curveRelation K 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  unfold curveRelation at h0
  rw [map_sub, map_add, map_pow, map_pow, map_one, sub_eq_zero] at h0
  exact h0

/-- 坐标环中 `(v̄ - z)(v̄² + v̄·z + z²) = -ū³`（`z³ = 1`）。 -/
theorem v_minus_z_factor (z : K) (hz : z ^ 3 = 1) :
    ((Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) :
        CurveRing K) - algebraMap K (CurveRing K) z) *
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) ^ 2 +
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) *
          algebraMap K (CurveRing K) z +
            (algebraMap K (CurveRing K) z) ^ 2) =
      -(Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0)) ^ 3 := by
  have hrel := curveUq_pow_add_curveVq_pow (K := K)
  have hz3 : (algebraMap K (CurveRing K) z) ^ 3 = 1 := by
    rw [← map_pow, hz, map_one]
  have h1 : ((Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) :
      CurveRing K) - algebraMap K (CurveRing K) z) *
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) ^ 2 +
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) *
          algebraMap K (CurveRing K) z +
            (algebraMap K (CurveRing K) z) ^ 2) =
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) ^ 3 -
        (algebraMap K (CurveRing K) z) ^ 3 := by ring
  rw [h1, hz3]
  linear_combination hrel

/-- 坐标环中 `(ū - z)(ū² + ū·z + z²) = -v̄³`（`z³ = 1`）。 -/
theorem u_minus_z_factor (z : K) (hz : z ^ 3 = 1) :
    ((Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) :
        CurveRing K) - algebraMap K (CurveRing K) z) *
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) ^ 2 +
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) *
          algebraMap K (CurveRing K) z +
            (algebraMap K (CurveRing K) z) ^ 2) =
      -(Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1)) ^ 3 := by
  have hrel := curveUq_pow_add_curveVq_pow (K := K)
  have hz3 : (algebraMap K (CurveRing K) z) ^ 3 = 1 := by
    rw [← map_pow, hz, map_one]
  have h1 : ((Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) :
      CurveRing K) - algebraMap K (CurveRing K) z) *
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) ^ 2 +
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) *
          algebraMap K (CurveRing K) z +
            (algebraMap K (CurveRing K) z) ^ 2) =
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) ^ 3 -
        (algebraMap K (CurveRing K) z) ^ 3 := by ring
  rw [h1, hz3]
  have h : Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0) ^ 3 - 1 =
      -(Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1)) ^ 3 := by
    linear_combination hrel
  rw [h]

/-- 点 `(0, z)`（`z³ = 1`）处 `v` 是可逆元。 -/
theorem curveLocalV_isUnit_zero (z : K) (hz : z ^ 3 = 1) :
    IsUnit (curveLocalV (K := K) 0 z (point_on_curve_zero z hz)) := by
  haveI : (curvePointIdeal K 0 z (point_on_curve_zero z hz)).IsPrime :=
    curvePointIdeal_isPrime K 0 z (point_on_curve_zero z hz)
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; norm_num at hz
  change IsUnit (algebraMap (CurveRing K)
    (curvePointLocal (K := K) 0 z (point_on_curve_zero z hz))
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1)))
  rw [isUnit_algebraMap_iff K 0 z (point_on_curve_zero z hz),
    curveEvalQuotient_X1]
  exact hz0

/-- 点 `(0, z)`（`z³ = 1`）处 `u` 不是可逆元：它是局部参数。 -/
theorem curveLocalU_not_isUnit_zero (z : K) (hz : z ^ 3 = 1) :
    ¬ IsUnit (curveLocalU (K := K) 0 z (point_on_curve_zero z hz)) := by
  haveI : (curvePointIdeal K 0 z (point_on_curve_zero z hz)).IsPrime :=
    curvePointIdeal_isPrime K 0 z (point_on_curve_zero z hz)
  change ¬ IsUnit (algebraMap (CurveRing K)
    (curvePointLocal (K := K) 0 z (point_on_curve_zero z hz))
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0)))
  rw [isUnit_algebraMap_iff K 0 z (point_on_curve_zero z hz),
    curveEvalQuotient_X0]
  intro h; exact h rfl

/-- 点 `(0, z)` 处 `u` 不被 `u²` 整除：`u` 的阶恰为 `1`。 -/
theorem curveLocalU_not_dvd_sq_zero (z : K) (hz : z ^ 3 = 1) :
    ∀ h : curvePointLocal (K := K) 0 z (point_on_curve_zero z hz),
      curveLocalU (K := K) 0 z (point_on_curve_zero z hz) ≠
        curveLocalU (K := K) 0 z (point_on_curve_zero z hz) *
          curveLocalU (K := K) 0 z (point_on_curve_zero z hz) * h := by
  have hneq : (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
      (MvPolynomial.X 0) : CurveRing K) ≠ 0 := by
    intro hmem
    rw [Ideal.Quotient.eq_zero_iff_mem] at hmem
    have := curveEvalAt_eq_zero_of_mem_span K (a := (1 : K)) (b := (0 : K))
      (curveEvalAt_relation_three K 1 0 (by norm_num)) hmem
    rw [curveEvalAt_X0] at this
    exact one_ne_zero this
  have hinj : Function.Injective (algebraMap (CurveRing K)
      (curvePointLocal (K := K) 0 z (point_on_curve_zero z hz))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mp inferInstance
  have hu_ne_zero : curveLocalU (K := K) 0 z (point_on_curve_zero z hz) ≠ 0 := by
    intro h
    exact hneq (hinj (by simpa [curveLocalU] using h))
  intro h1 h2
  have hmul : curveLocalU (K := K) 0 z (point_on_curve_zero z hz) *
      (1 - curveLocalU (K := K) 0 z (point_on_curve_zero z hz) * h1) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← h2]
    ring
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with hu | hf
  · exact hu_ne_zero hu
  · have h1u : curveLocalU (K := K) 0 z (point_on_curve_zero z hz) * h1 = 1 := by
      linear_combination -hf
    exact curveLocalU_not_isUnit_zero z hz (IsUnit.of_mul_eq_one h1 h1u)

/-- 点 `(0, z)` 处 `v - z = -u³ · ε'`，其中 `ε` 是单位且 `ε * ε' = 1`。 -/
theorem curveLocalV_sub_zero (z : K) (hz : z ^ 3 = 1) :
    ∃ ε ε' : curvePointLocal (K := K) 0 z (point_on_curve_zero z hz),
      IsUnit ε ∧ ε * ε' = 1 ∧
        curveLocalV (K := K) 0 z (point_on_curve_zero z hz) -
            algebraMap (CurveRing K) (curvePointLocal (K := K) 0 z (point_on_curve_zero z hz))
              (algebraMap K (CurveRing K) z) =
          -(curveLocalU (K := K) 0 z (point_on_curve_zero z hz)) ^ 3 * ε' := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; norm_num at hz
  let R := curvePointLocal (K := K) 0 z (point_on_curve_zero z hz)
  let fac : CurveRing K :=
    (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) :
      CurveRing K) ^ 2 +
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1) *
        algebraMap K (CurveRing K) z + (algebraMap K (CurveRing K) z) ^ 2
  haveI : (curvePointIdeal K 0 z (point_on_curve_zero z hz)).IsPrime :=
    curvePointIdeal_isPrime K 0 z (point_on_curve_zero z hz)
  have hfac_unit : IsUnit (algebraMap (CurveRing K) R fac) := by
    rw [isUnit_algebraMap_iff K 0 z (point_on_curve_zero z hz)]
    show curveEvalQuotient K 0 z (point_on_curve_zero z hz) fac ≠ 0
    simp only [fac, map_add, map_mul, map_pow,
      curveEvalQuotient_mk, curveEvalAt_X1]
    have hz_eval : curveEvalQuotient K 0 z (point_on_curve_zero z hz)
        (algebraMap K (CurveRing K) z) = z := by
      rw [show algebraMap K (CurveRing K) z =
        Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.C z) from rfl]
      rw [curveEvalQuotient_mk, curveEvalAt_C]
    rw [hz_eval]
    have h3 : (3 : K) ≠ 0 := by norm_num
    have hz2 : z ^ 2 + z * z + z ^ 2 = (3 : K) * z ^ 2 := by ring
    rw [hz2]
    exact mul_ne_zero h3 (pow_ne_zero 2 hz0)
  obtain ⟨u, hu⟩ := hfac_unit
  refine ⟨algebraMap (CurveRing K) R fac, ↑u⁻¹, ⟨u, hu⟩, ?_, ?_⟩
  · rw [← hu]
    exact u.mul_inv
  have h5 : (curveLocalV (K := K) 0 z (point_on_curve_zero z hz) -
      algebraMap (CurveRing K) R (algebraMap K (CurveRing K) z)) *
        algebraMap (CurveRing K) R fac =
      -(curveLocalU (K := K) 0 z (point_on_curve_zero z hz)) ^ 3 := by
    have hmap := congrArg (algebraMap (CurveRing K) R) (v_minus_z_factor (K := K) z hz)
    simpa [curveLocalU, curveLocalV, fac, map_sub, map_mul, map_pow] using hmap
  have hfac_mul : algebraMap (CurveRing K) R fac * ↑u⁻¹ = 1 := by
    rw [← hu]
    exact u.mul_inv
  calc curveLocalV (K := K) 0 z (point_on_curve_zero z hz) -
        algebraMap (CurveRing K) R (algebraMap K (CurveRing K) z)
      = (curveLocalV (K := K) 0 z (point_on_curve_zero z hz) -
          algebraMap (CurveRing K) R (algebraMap K (CurveRing K) z)) *
            algebraMap (CurveRing K) R fac * ↑u⁻¹ := by
        rw [mul_assoc, hfac_mul, mul_one]
    _ = -(curveLocalU (K := K) 0 z (point_on_curve_zero z hz)) ^ 3 *
          ↑u⁻¹ := by rw [h5]

/-- 点 `(0, z)`（`z³ = 1`）处的单位与局部参数结构：
`v` 可逆、`u` 不可逆、`u` 不被 `u²` 整除，
且 `v - z = -u³ · ε⁻¹`（`ε` 为单位）。 -/
theorem uniformizer_at_zero (z : K) (hz : z ^ 3 = 1) :
    IsUnit (curveLocalV (K := K) 0 z (point_on_curve_zero z hz)) ∧
      ¬ IsUnit (curveLocalU (K := K) 0 z (point_on_curve_zero z hz)) ∧
      (∀ h : curvePointLocal (K := K) 0 z (point_on_curve_zero z hz),
        curveLocalU (K := K) 0 z (point_on_curve_zero z hz) ≠
          curveLocalU (K := K) 0 z (point_on_curve_zero z hz) *
            curveLocalU (K := K) 0 z (point_on_curve_zero z hz) * h) ∧
      ∃ ε ε' : curvePointLocal (K := K) 0 z (point_on_curve_zero z hz),
        IsUnit ε ∧ ε * ε' = 1 ∧
          curveLocalV (K := K) 0 z (point_on_curve_zero z hz) -
              algebraMap (CurveRing K) (curvePointLocal (K := K) 0 z (point_on_curve_zero z hz))
                (algebraMap K (CurveRing K) z) =
            -(curveLocalU (K := K) 0 z (point_on_curve_zero z hz)) ^ 3 * ε' :=
  ⟨curveLocalV_isUnit_zero z hz, curveLocalU_not_isUnit_zero z hz,
    curveLocalU_not_dvd_sq_zero z hz, curveLocalV_sub_zero z hz⟩

/-- 无穷远图 `r³ + 1 = t³`：`(r - ρ)(r² + r·ρ + ρ²) - t³` 属于关系理想
（`ρ³ = -1`）。这就是 `1/(uv) = t²/r` 的 `+2` 结构来源：
每个无穷远点处 `r - ρ ∈ (t³)`，`t` 为局部参数，`r` 为单位。 -/
theorem infinity_factor (ρ : K) (hρ : ρ ^ 3 = -1) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) - C ρ) *
      (X 0 ^ 2 + X 0 * C ρ + C (ρ ^ 2)) - X 1 ^ 3 ∈
      Ideal.span {X 0 ^ 3 + 1 - X 1 ^ 3} := by
  have hC : (C (ρ ^ 3) : MvPolynomial (Fin 2) K) = C ρ ^ 3 := by rw [map_pow]
  have hC2 : (C (ρ ^ 2) : MvPolynomial (Fin 2) K) = C ρ ^ 2 := by rw [map_pow]
  have h1 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) - C ρ) *
      (X 0 ^ 2 + X 0 * C ρ + C (ρ ^ 2)) = X 0 ^ 3 - C (ρ ^ 3) := by
    rw [hC, hC2]
    ring
  rw [h1, hρ, map_neg, map_one]
  have hgen : (X 0 : MvPolynomial (Fin 2) K) ^ 3 - -1 - X 1 ^ 3 =
      X 0 ^ 3 + 1 - X 1 ^ 3 := by ring
  rw [hgen]
  exact Ideal.subset_span (Set.mem_singleton _)

end FormalDerivative
