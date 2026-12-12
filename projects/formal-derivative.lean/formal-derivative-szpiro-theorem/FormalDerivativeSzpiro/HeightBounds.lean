import FormalDerivativeSzpiro.Conductorized
import FormalDerivativeSzpiro.WronskianLocal

/-!
# 一般函数域 Mordell 三元组的三向高度界（六倍 bootstrap 前置）

把 conductor 校正 Mason 实例化到 Mordell 三元组的三个求和次序：

* `w = u³ + (−v²)`：`poleDeg w ≤ rU + rV + rW + c`（`szpiro_backbone_conductorized`）；
* `u³ = v² + w`：`3 · poleDeg u ≤ rU + rV + rW + c`（`szpiu_u_height_bound`）；
* `v² = u³ + (−w)`：`2 · poleDeg v ≤ rU + rV + rW + c`（`szpiro_v_height_bound`）。

三个 Wronskian 非零假设由 `mordell_wronskian_factor` 的恒等式
`u³·D(v²) − v²·D(u³) = w·D(u³) − u³·D(w)` 统一为一条 `hW0`。

配套基础设施：

* 通用求和三元组引理 `trueDivisor_sum_ge_min` / `divisorMin_sum_apply` /
  `poleDegree_le_neg_minOrder_sum`（任意 `a + b = c`）；
* `radicalDegree_le_two_mul_poleDegree`：支撑次数 ≤ 2·极点次数
  （逐点 `1 ≤ |ord|` 加乘积公式 `zeroDeg = poleDeg`）；
* `sixfold_bootstrap_general`：纯整数六倍引擎
  `d ≤ R, 3a ≤ R, 2b ≤ R, R ≤ a+b+r ⟹ d ≤ 6r`。

由 `3 · poleDeg u` 与 `rU ≤ 2 · poleDeg u` 相消得
`poleDeg u ≤ rV + rW + c`（`szpiro_poleDegree_u_le`）。
`v` 侧的同类相消需要把 `rV` 的零点计数与极点计数拆开——
即函数口径下零点与极点双计的 `5/3` 障碍，
其解决要依赖截面（线丛）口径，属下一里程碑。
-/

namespace FormalDerivative.Szpiro

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

/-- 导体校正不同除子的次数（骨干不等式的亏格替代项）。 -/
def conductorCorrection (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0) : ℤ :=
  fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
    (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
      Function.Embedding.inr)

/-! ## 通用求和三元组 -/

/-- 求和三元组的逐点下界：`a + b = c` 时 `ord c ≥ min(ord a, ord b)`。 -/
theorem trueDivisor_sum_ge_min {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b = c) (P : Place F K) :
    trueDivisorFinsupp F K c P ≥
      min (trueDivisorFinsupp F K a P) (trueDivisorFinsupp F K b P) := by
  rcases P with P | P
  · rw [trueDivisorFinsupp_inl, trueDivisorFinsupp_inl, trueDivisorFinsupp_inl,
      principalDivisor_eq_placeOrder F K P hc,
      principalDivisor_eq_placeOrder F K P ha,
      principalDivisor_eq_placeOrder F K P hb, ← hab]
    exact placeOrder_add_ge_min F K P (x := a) (y := b) (by rw [hab]; exact hc)
  · rw [trueDivisorFinsupp_inr, trueDivisorFinsupp_inr, trueDivisorFinsupp_inr,
      infinityPartFinsupp_apply, infinityPartFinsupp_apply, infinityPartFinsupp_apply]
    split_ifs with hmem
    · rw [infinityPrincipalDivisor_eq_infinityOrder F K P hc,
        infinityPrincipalDivisor_eq_infinityOrder F K P ha,
        infinityPrincipalDivisor_eq_infinityOrder F K P hb, ← hab]
      exact infinityOrder_add_ge_min F K P (x := a) (y := b) (by rw [hab]; exact hc)
    · simp

/-- 求和三元组的逐点最小阶。 -/
theorem divisorMin_sum_apply {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b = c) (P : Place F K) :
    divisorMin F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
        (trueDivisorFinsupp F K c) P =
      min (trueDivisorFinsupp F K a P) (trueDivisorFinsupp F K b P) := by
  rw [divisorMin_apply,
    min_three_eq_min_left (trueDivisor_sum_ge_min F K ha hb hc hab P)]

/-- 求和三元组的逐点极点控制。 -/
theorem poleDegree_le_neg_minOrder_sum {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a + b = c)
    (hmin : ∀ P, min (trueDivisorFinsupp F K a P)
      (trueDivisorFinsupp F K b P) ≤ 0) :
    poleDegree F K c ≤ -minOrderDegree F K a b c := by
  unfold poleDegree minOrderDegree
  rw [← fullDivisorDegree_neg]
  refine fullDivisorDegree_le_of_apply_le F K ?_
  intro P
  rw [divisorNegPart_apply, Finsupp.neg_apply,
    divisorMin_sum_apply F K ha hb hc hab P]
  exact max_zero_neg_le_neg_min (trueDivisor_sum_ge_min F K ha hb hc hab P) (hmin P)

/-! ## Mordell 三元组的逐点非正性 -/

/-- `u³ = v² + w` 次序下逐点最小阶非正（无公共零点）。 -/
theorem minOrder_mordell_u3_nonpos {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P))
    (P : Place F K) :
    min (trueDivisorFinsupp F K (v ^ 2) P) (trueDivisorFinsupp F K w P) ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hv1 : trueDivisorFinsupp F K v P ≥ 1 := by
    have h2 : trueDivisorFinsupp F K (v ^ 2) P > 0 := (lt_min_iff.mp h).1
    rw [trueDivisorFinsupp_pow F K hv 2, Finsupp.smul_apply, nsmul_eq_mul] at h2
    omega
  have hsum : v ^ 2 + w = u ^ 3 := by
    rw [← hrel]
    ring
  have hu3 : trueDivisorFinsupp F K (u ^ 3) P ≥ 1 := by
    have hge := trueDivisor_sum_ge_min F K (pow_ne_zero 2 hv) hw (pow_ne_zero 3 hu) hsum P
    omega
  have hu1 : trueDivisorFinsupp F K u P ≥ 1 := by
    rw [trueDivisorFinsupp_pow F K hu 3, Finsupp.smul_apply, nsmul_eq_mul] at hu3
    omega
  exact hcop P ⟨hu1, hv1⟩

/-- `v² = u³ + (−w)` 次序下逐点最小阶非正（无公共零点）。 -/
theorem minOrder_mordell_v2_nonpos {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P))
    (P : Place F K) :
    min (trueDivisorFinsupp F K (u ^ 3) P) (trueDivisorFinsupp F K (-w) P) ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hu1 : trueDivisorFinsupp F K u P ≥ 1 := by
    have h3 : trueDivisorFinsupp F K (u ^ 3) P > 0 := (lt_min_iff.mp h).1
    rw [trueDivisorFinsupp_pow F K hu 3, Finsupp.smul_apply, nsmul_eq_mul] at h3
    omega
  have hsum : u ^ 3 + (-w) = v ^ 2 := by
    rw [← hrel]
    ring
  have hv2 : trueDivisorFinsupp F K (v ^ 2) P ≥ 1 := by
    have hge := trueDivisor_sum_ge_min F K (pow_ne_zero 3 hu) (neg_ne_zero.mpr hw)
      (pow_ne_zero 2 hv) hsum P
    omega
  have hv1 : trueDivisorFinsupp F K v P ≥ 1 := by
    rw [trueDivisorFinsupp_pow F K hv 2, Finsupp.smul_apply, nsmul_eq_mul] at hv2
    omega
  exact hcop P ⟨hu1, hv1⟩

/-! ## Wronskian 非零假设的统一 -/

/-- `u³·D(v²) − v²·D(u³) = w·D(u³) − u³·D(w)`：三个次序共用一条非零假设。 -/
theorem mordell_wronskian_uv (D : K → K) (hD : IsDerivation D)
    {u v w : K} (hrel : u ^ 3 - v ^ 2 = w) :
    u ^ 3 * D (v ^ 2) - v ^ 2 * D (u ^ 3) = w * D (u ^ 3) - u ^ 3 * D w := by
  have h2v : D (v ^ 2) = (2 : K) * v * D v := by
    rw [show v ^ 2 = v * v by rw [pow_two], hD.map_mul]
    ring
  have h3u : D (u ^ 3) = (3 : K) * u ^ 2 * D u := by
    rw [show u ^ 3 = u * u ^ 2 by ring, hD.map_mul,
      show u ^ 2 = u * u by rw [pow_two], hD.map_mul]
    ring
  have hdw : D w = D (u ^ 3) - D (v ^ 2) := by
    rw [← hrel, hD.map_sub]
  rw [hdw, h3u, h2v, ← hrel]
  ring

/-! ## 支撑次数与极点次数 -/

/-- 全支撑根基次数不超过两倍极点次数（乘积公式：`zeroDeg = poleDeg`）。 -/
theorem radicalDegree_le_two_mul_poleDegree {x : K} (hx : x ≠ 0) :
    radicalDegree F K x ≤ 2 * poleDegree F K x := by
  classical
  set D := trueDivisorFinsupp F K x with hDdef
  have habs : ∀ P ∈ D.support, (1 : ℤ) ≤ |D P| := by
    intro P hP
    have hne : D P ≠ 0 := Finsupp.mem_support_iff.mp hP
    rcases lt_trichotomy (D P) 0 with h | h | h
    · rw [abs_of_nonpos (by linarith)]
      omega
    · exact absurd h hne
    · rw [abs_of_nonneg (by linarith)]
      omega
  have hdeg : ∀ P, 0 ≤ (placeDegreeFull F K P : ℤ) := fun P => Int.natCast_nonneg _
  have hsplit : ∀ P, |D P| * (placeDegreeFull F K P : ℤ) =
      (divisorPosPart F K D) P * (placeDegreeFull F K P : ℤ) +
        (divisorNegPart F K D) P * (placeDegreeFull F K P : ℤ) := by
    intro P
    rw [divisorPosPart_apply, divisorNegPart_apply]
    rcases lt_trichotomy (D P) 0 with h | h | h
    · rw [max_eq_left (by linarith : D P ≤ 0),
        max_eq_right (by linarith : (0 : ℤ) ≤ -D P),
        abs_of_nonpos (by linarith)]
      ring
    · rw [h]
      simp
    · rw [max_eq_right (by linarith : (0 : ℤ) ≤ D P),
        max_eq_left (by linarith : -D P ≤ 0),
        abs_of_nonneg (by linarith)]
      ring
  have hpos : fullDivisorDegree F K (divisorPosPart F K D) =
      ∑ P ∈ D.support, (divisorPosPart F K D) P * (placeDegreeFull F K P : ℤ) := by
    unfold fullDivisorDegree
    refine Finset.sum_subset ?_ fun P hP hmem => ?_
    · intro P hP
      have hne : (divisorPosPart F K D) P ≠ 0 := Finsupp.mem_support_iff.mp hP
      rw [Finsupp.mem_support_iff]
      intro hD
      exact hne (by rw [divisorPosPart_apply, hD]; simp)
    · exact mul_eq_zero_of_left
        (Classical.byContradiction fun h => hmem (Finsupp.mem_support_iff.mpr h)) _
  have hneg : fullDivisorDegree F K (divisorNegPart F K D) =
      ∑ P ∈ D.support, (divisorNegPart F K D) P * (placeDegreeFull F K P : ℤ) := by
    unfold fullDivisorDegree
    refine Finset.sum_subset ?_ fun P hP hmem => ?_
    · intro P hP
      have hne : (divisorNegPart F K D) P ≠ 0 := Finsupp.mem_support_iff.mp hP
      rw [Finsupp.mem_support_iff]
      intro hD
      exact hne (by rw [divisorNegPart_apply, hD]; simp)
    · exact mul_eq_zero_of_left
        (Classical.byContradiction fun h => hmem (Finsupp.mem_support_iff.mpr h)) _
  unfold radicalDegree supportDegree
  calc ∑ P ∈ D.support, (placeDegreeFull F K P : ℤ)
      ≤ ∑ P ∈ D.support, |D P| * (placeDegreeFull F K P : ℤ) :=
        Finset.sum_le_sum fun P hP => by
          exact (one_mul (placeDegreeFull F K P : ℤ)).symm.le.trans
            (mul_le_mul_of_nonneg_right (habs P hP) (hdeg P))
    _ = ∑ P ∈ D.support, ((divisorPosPart F K D) P * (placeDegreeFull F K P : ℤ) +
          (divisorNegPart F K D) P * (placeDegreeFull F K P : ℤ)) :=
        Finset.sum_congr rfl fun P hP => hsplit P
    _ = fullDivisorDegree F K (divisorPosPart F K D) +
        fullDivisorDegree F K (divisorNegPart F K D) := by
        rw [Finset.sum_add_distrib, hpos, hneg]
    _ = poleDegree F K x + poleDegree F K x := by
        have h1 : fullDivisorDegree F K
            (divisorPosPart F K (trueDivisorFinsupp F K x)) = poleDegree F K x :=
          zeroPartDegree_eq_poleDegree F K hx
        have h2 : fullDivisorDegree F K
            (divisorNegPart F K (trueDivisorFinsupp F K x)) = poleDegree F K x := rfl
        rw [← hDdef] at h1 h2
        rw [h1, h2]
    _ = 2 * poleDegree F K x := by ring

/-! ## 三向高度界 -/

/-- **u 侧高度界**：`3 · poleDeg u ≤ rU + rV + rW + c`。 -/
theorem szpiro_u_height_bound
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P)) :
    3 * poleDegree F K u ≤
      radicalDegree F K u + radicalDegree F K v + radicalDegree F K w +
        conductorCorrection F K θ cond hcond0 θ' cond' hcond0' := by
  have hWuv : u ^ 3 * D (v ^ 2) - v ^ 2 * D (u ^ 3) ≠ 0 := by
    rw [mordell_wronskian_uv K D hD hrel]
    exact hW0
  have hsum : v ^ 2 + w = u ^ 3 := by
    rw [← hrel]
    ring
  have h1 := poleDegree_le_neg_minOrder_sum F K (pow_ne_zero 2 hv) hw
    (pow_ne_zero 3 hu) hsum (minOrder_mordell_u3_nonpos F K hu hv hw hrel hcop)
  have h2 := mason_conductorized_full_general_unconditional F K θ cond hcond0
    θ' cond' hcond0' D hD hDmap (pow_ne_zero 2 hv) hw (pow_ne_zero 3 hu) hsum rfl hWuv
  have h3 := spreadSupportDegree_le_radical_triple F K (v ^ 2) w (u ^ 3)
  have h4 : radicalDegree F K (v ^ 2) = radicalDegree F K v :=
    radicalDegree_pow F K hv (by decide)
  have h5 : radicalDegree F K (u ^ 3) = radicalDegree F K u :=
    radicalDegree_pow F K hu (by decide)
  have hp : poleDegree F K (u ^ 3) = 3 * poleDegree F K u :=
    poleDegree_pow F K hu 3
  rw [hp] at h1
  rw [h4, h5] at h3
  unfold conductorCorrection
  linarith

/-- **v 侧高度界**：`2 · poleDeg v ≤ rU + rV + rW + c`。 -/
theorem szpiro_v_height_bound
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P)) :
    2 * poleDegree F K v ≤
      radicalDegree F K u + radicalDegree F K v + radicalDegree F K w +
        conductorCorrection F K θ cond hcond0 θ' cond' hcond0' := by
  have hWvu : v ^ 2 * D (u ^ 3) - u ^ 3 * D (v ^ 2) ≠ 0 := by
    rw [show v ^ 2 * D (u ^ 3) - u ^ 3 * D (v ^ 2) =
        -(u ^ 3 * D (v ^ 2) - v ^ 2 * D (u ^ 3)) from by ring,
      neg_ne_zero, mordell_wronskian_uv K D hD hrel]
    exact hW0
  have hsum : u ^ 3 + (-w) = v ^ 2 := by
    rw [← hrel]
    ring
  have h1 := poleDegree_le_neg_minOrder_sum F K (pow_ne_zero 3 hu)
    (neg_ne_zero.mpr hw) (pow_ne_zero 2 hv) hsum
    (minOrder_mordell_v2_nonpos F K hu hv hw hrel hcop)
  have h2 := mason_conductorized_full_general_unconditional F K θ cond hcond0
    θ' cond' hcond0' D hD hDmap (pow_ne_zero 3 hu) (neg_ne_zero.mpr hw)
    (pow_ne_zero 2 hv) hsum rfl hWvu
  have h3 := spreadSupportDegree_le_radical_triple F K (u ^ 3) (-w) (v ^ 2)
  have h4 : radicalDegree F K (u ^ 3) = radicalDegree F K u :=
    radicalDegree_pow F K hu (by decide)
  have h5 : radicalDegree F K (-w) = radicalDegree F K w :=
    radicalDegree_neg F K hw
  have h6 : radicalDegree F K (v ^ 2) = radicalDegree F K v :=
    radicalDegree_pow F K hv (by decide)
  have hp : poleDegree F K (v ^ 2) = 2 * poleDegree F K v :=
    poleDegree_pow F K hv 2
  rw [hp] at h1
  rw [h4, h5, h6] at h3
  unfold conductorCorrection
  linarith

/-- **u 侧相消**：`poleDeg u ≤ rV + rW + c`。 -/
theorem szpiro_poleDegree_u_le
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P)) :
    poleDegree F K u ≤
      radicalDegree F K v + radicalDegree F K w +
        conductorCorrection F K θ cond hcond0 θ' cond' hcond0' := by
  have h1 := szpiro_u_height_bound F K θ cond hcond0 θ' cond' hcond0' D hD hDmap
    hu hv hw hrel hW0 hcop
  have h2 := radicalDegree_le_two_mul_poleDegree F K hu
  linarith

/-! ## 六倍引擎（一般口径） -/

/-- **一般六倍引擎**（纯整数）：`d ≤ R`、`3a ≤ R`、`2b ≤ R`、`R ≤ a + b + r`
蕴含 `d ≤ 6r`。 -/
theorem sixfold_bootstrap_general {d a b r R : ℤ}
    (hd : d ≤ R) (ha : 3 * a ≤ R) (hb : 2 * b ≤ R) (hR : R ≤ a + b + r) :
    d ≤ 6 * r := by
  linarith

end

end FormalDerivative.Szpiro
