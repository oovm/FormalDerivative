import FormalDerivative.Algebra.FunctionFieldCanonicalAssembly

/-!
# 一般函数域上的 Szpiro 骨干

在两图函数域框架（任意亏格、`K/F(X)` 有限可分）里，把无条件经典 Mason
`mason_classical_unconditional` 实例化到 Mordell 三元组 `(u³, −v², w)`，
`w = u³ − v² ≠ 0`，并把两个结构量拆开：

* 极点次数被最小阶除子控制（无公共零点假设下）；
* 离散度支撑被三个主除子的支撑之并控制。

组合得到一般函数域 Szpiro 骨干不等式

`poleDeg w ≤ rU + rV + rW + 2g_a − 2`，

其中 `rX = supportDegree(div X)` 是全支撑根基次数。
六倍 bootstrap 在此口径下系数和为 `2/3 + 1 = 5/3 > 1`（零点与极点各计一次），
一般亏格的尖锐六倍界需要导体线丛桥接，属本包后续里程碑。
-/

namespace FormalDerivative.Szpiro

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

@[simp]
theorem trueDivisorFinsupp_one : trueDivisorFinsupp F K (1 : K) = 0 := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp [trueDivisorFinsupp_inl, principalDivisor_one]
  · simp [trueDivisorFinsupp_inr, infinityPartFinsupp_one]

theorem trueDivisorFinsupp_neg_one : trueDivisorFinsupp F K (-1 : K) = 0 := by
  have h : trueDivisorFinsupp F K ((-1 : K) * (-1 : K)) =
      trueDivisorFinsupp F K (-1) + trueDivisorFinsupp F K (-1) :=
    trueDivisorFinsupp_mul F K (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg, mul_one, trueDivisorFinsupp_one] at h
  refine Finsupp.ext fun P => ?_
  have := congrArg (fun D : Place F K →₀ ℤ => D P) h.symm
  simp at this
  exact this

/-- 真实除子对幂的公式。 -/
theorem trueDivisorFinsupp_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    trueDivisorFinsupp F K (x ^ n) = n • trueDivisorFinsupp F K x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, trueDivisorFinsupp_mul F K (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem trueDivisorFinsupp_neg {x : K} (hx : x ≠ 0) :
    trueDivisorFinsupp F K (-x) = trueDivisorFinsupp F K x := by
  rw [show (-x) = (-1 : K) * x from by ring,
    trueDivisorFinsupp_mul F K (neg_ne_zero.mpr one_ne_zero) hx,
    trueDivisorFinsupp_neg_one F K, zero_add]

/-- 除子负极部：逐点 `max 0 (-D P)`。 -/
def divisorNegPart (D : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => max 0 (-D P)) (by
    refine Set.Finite.subset D.support.finite_toSet ?_
    intro P hP
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hD
    apply hP
    simp [hD])

@[simp]
theorem divisorNegPart_apply (D : Place F K →₀ ℤ) (P : Place F K) :
    divisorNegPart F K D P = max 0 (-D P) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 通常的极点次数。 -/
def poleDegree (u : K) : ℤ :=
  fullDivisorDegree F K (divisorNegPart F K (trueDivisorFinsupp F K u))

/-- 全支撑根基次数。 -/
def radicalDegree (u : K) : ℤ :=
  supportDegree F K (trueDivisorFinsupp F K u)

/-- **Mordell 三元组的 Mason 实例化（一般函数域）**。 -/
theorem mason_mordell_triple (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0) :
    2 - 2 * twoChartArithmeticGenus F K ≤
      minOrderDegree F K (u ^ 3) (-v ^ 2) w +
        spreadSupportDegree F K (u ^ 3) (-v ^ 2) w :=
  mason_classical_unconditional F K D hD hDmap
    (pow_ne_zero 3 hu) (neg_ne_zero.mpr (pow_ne_zero 2 hv)) hw
    ((sub_eq_add_neg (u ^ 3 : K) (v ^ 2)).symm.trans hrel) rfl hW0

/-- 逐点最小阶在 `γ ≥ min(α, β)` 下等于 `min(α, β)`。 -/
theorem min_three_eq_min_left {α β γ : ℤ} (h : γ ≥ min α β) :
    min α (min β γ) = min α β :=
  le_antisymm (min_le_min (le_refl _) (min_le_left β γ))
    (le_min (min_le_left α β) (le_min (min_le_right α β) h))

/-- Mordell 关系下 `w` 的逐点阶不低于两项最小值。 -/
theorem trueDivisor_w_ge_min {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w) (P : Place F K) :
    trueDivisorFinsupp F K w P ≥
      min (trueDivisorFinsupp F K (u ^ 3) P)
        (trueDivisorFinsupp F K (-v ^ 2) P) := by
  have hsum : u ^ 3 + (-v ^ 2) = w :=
    (sub_eq_add_neg (u ^ 3 : K) (v ^ 2)).symm.trans hrel
  have hne : u ^ 3 + (-v ^ 2) ≠ 0 := by
    rw [hsum]
    exact hw
  rcases P with P | P
  · rw [trueDivisorFinsupp_inl, trueDivisorFinsupp_inl, trueDivisorFinsupp_inl,
      principalDivisor_eq_placeOrder F K P hw,
      principalDivisor_eq_placeOrder F K P (pow_ne_zero 3 hu),
      principalDivisor_eq_placeOrder F K P (neg_ne_zero.mpr (pow_ne_zero 2 hv)),
      ← hsum]
    exact placeOrder_add_ge_min F K P hne
  · rw [trueDivisorFinsupp_inr, trueDivisorFinsupp_inr, trueDivisorFinsupp_inr,
      infinityPartFinsupp_apply, infinityPartFinsupp_apply, infinityPartFinsupp_apply]
    split_ifs with hmem
    · rw [infinityPrincipalDivisor_eq_infinityOrder F K P hw,
        infinityPrincipalDivisor_eq_infinityOrder F K P (pow_ne_zero 3 hu),
        infinityPrincipalDivisor_eq_infinityOrder F K P
          (neg_ne_zero.mpr (pow_ne_zero 2 hv)), ← hsum]
      exact infinityOrder_add_ge_min F K P hne
    · simp

/-- Mordell 三元组的逐点最小阶。 -/
theorem divisorMin_mordell_apply {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w) (P : Place F K) :
    divisorMin F K (trueDivisorFinsupp F K (u ^ 3))
        (trueDivisorFinsupp F K (-v ^ 2)) (trueDivisorFinsupp F K w) P =
      min (trueDivisorFinsupp F K (u ^ 3) P)
        (trueDivisorFinsupp F K (-v ^ 2) P) := by
  rw [divisorMin_apply, min_three_eq_min_left (trueDivisor_w_ge_min F K hu hv hw hrel P)]

/-- 无公共零点时 Mordell 最小阶逐点非正。 -/
theorem minOrder_mordell_apply_nonpos {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hrel : u ^ 3 - v ^ 2 = w)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P))
    (P : Place F K) :
    min (trueDivisorFinsupp F K (u ^ 3) P)
      (trueDivisorFinsupp F K (-v ^ 2) P) ≤ 0 := by
  have hor : trueDivisorFinsupp F K u P ≤ 0 ∨ trueDivisorFinsupp F K v P ≤ 0 := by
    by_cases h : 0 < trueDivisorFinsupp F K u P
    · right
      by_cases h' : 0 < trueDivisorFinsupp F K v P
      · exfalso
        exact hcop P ⟨h, h'⟩
      · linarith
    · left
      linarith
  rcases hor with hu0 | hv0
  · exact le_trans (min_le_left _ _) (by
      rw [trueDivisorFinsupp_pow F K hu 3, Finsupp.smul_apply, nsmul_eq_mul]
      nlinarith)
  · exact le_trans (min_le_right _ _) (by
      rw [trueDivisorFinsupp_neg F K (pow_ne_zero 2 hv),
        trueDivisorFinsupp_pow F K hv 2, Finsupp.smul_apply, nsmul_eq_mul]
      nlinarith)

/-- 逐点极点控制。 -/
theorem max_zero_neg_le_neg_min {α β γ : ℤ} (h1 : γ ≥ min α β) (h2 : min α β ≤ 0) :
    max 0 (-γ) ≤ -(min α β) := by
  rcases lt_trichotomy γ 0 with h | h | h
  · rw [max_eq_right (by linarith)]
    exact neg_le_neg h1
  · rw [h, max_eq_left (by linarith)]
    linarith
  · rw [max_eq_left (by linarith)]
    linarith

/-- **Mordell 三元组极点界**：无公共零点时 `poleDeg w ≤ −minOrd`。 -/
theorem poleDegree_le_neg_minOrder {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P)) :
    poleDegree F K w ≤ -minOrderDegree F K (u ^ 3) (-v ^ 2) w := by
  unfold poleDegree minOrderDegree
  rw [← fullDivisorDegree_neg]
  refine fullDivisorDegree_le_of_apply_le F K ?_
  intro P
  rw [divisorNegPart_apply, Finsupp.neg_apply,
    divisorMin_mordell_apply F K hu hv hw hrel P]
  exact max_zero_neg_le_neg_min (trueDivisor_w_ge_min F K hu hv hw hrel P)
    (minOrder_mordell_apply_nonpos F K hu hv hw hrel hcop P)

/-- 离散度支撑的任一点至少落在三个主除子支撑之一。 -/
theorem mem_support_divisorSpread (x y z : K) {P : Place F K}
    (hP : P ∈ (divisorSpread F K (trueDivisorFinsupp F K x)
      (trueDivisorFinsupp F K y) (trueDivisorFinsupp F K z)).support) :
    (trueDivisorFinsupp F K x) P ≠ 0 ∨ (trueDivisorFinsupp F K y) P ≠ 0 ∨
      (trueDivisorFinsupp F K z) P ≠ 0 := by
  simp only [Finsupp.mem_support_iff] at hP
  rw [divisorSpread_apply] at hP
  by_cases hx : trueDivisorFinsupp F K x P ≠ 0
  · exact Or.inl hx
  · by_cases hy : trueDivisorFinsupp F K y P ≠ 0
    · exact Or.inr (Or.inl hy)
    · by_cases hz : trueDivisorFinsupp F K z P ≠ 0
      · exact Or.inr (Or.inr hz)
      · simp only [not_ne_iff] at hx hy hz
        exfalso
        apply hP
        rw [hx, hy, hz]
        simp

/-- 指示和的求和不超过全支撑求和。 -/
private theorem sum_ite_le_supportDegree (x : K) (D : Finset (Place F K))
    (hn : ∀ P, 0 ≤ (placeDegreeFull F K P : ℤ)) :
    ∑ P ∈ D, (if (trueDivisorFinsupp F K x) P ≠ 0 then (placeDegreeFull F K P : ℤ) else 0) ≤
      radicalDegree F K x := by
  classical
  unfold radicalDegree supportDegree
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hn P)
  intro P hP
  simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hP ⊢
  exact hP.2

/-- **Mordell 三元组支撑分解**：离散度支撑次数不超过三个根基次数之和。 -/
theorem spreadSupportDegree_le_radical_triple (x y z : K) :
    spreadSupportDegree F K x y z ≤
      radicalDegree F K x + radicalDegree F K y + radicalDegree F K z := by
  unfold spreadSupportDegree
  set S := (divisorSpread F K (trueDivisorFinsupp F K x)
    (trueDivisorFinsupp F K y) (trueDivisorFinsupp F K z)).support
  set f := fun P : Place F K => (placeDegreeFull F K P : ℤ)
  have hn : ∀ P, 0 ≤ f P := fun P => Int.natCast_nonneg _
  have hstep : ∀ P ∈ S,
      f P ≤ (if (trueDivisorFinsupp F K x) P ≠ 0 then f P else 0) +
        (if (trueDivisorFinsupp F K y) P ≠ 0 then f P else 0) +
        (if (trueDivisorFinsupp F K z) P ≠ 0 then f P else 0) := by
    intro P hP
    have hit : ∀ (u : K), 0 ≤ (if (trueDivisorFinsupp F K u) P ≠ 0 then f P else 0) := by
      intro u
      split_ifs <;> simp [hn]
    rcases mem_support_divisorSpread F K x y z hP with h | h | h
    · rw [if_pos h]
      nlinarith [hit y, hit z]
    · rw [if_pos h]
      nlinarith [hit x, hit z]
    · rw [if_pos h]
      nlinarith [hit x, hit y]
  calc ∑ P ∈ S, f P
      ≤ ∑ P ∈ S, ((if (trueDivisorFinsupp F K x) P ≠ 0 then f P else 0) +
          (if (trueDivisorFinsupp F K y) P ≠ 0 then f P else 0) +
          (if (trueDivisorFinsupp F K z) P ≠ 0 then f P else 0)) :=
        Finset.sum_le_sum hstep
    _ = (∑ P ∈ S, (if (trueDivisorFinsupp F K x) P ≠ 0 then f P else 0)) +
        (∑ P ∈ S, (if (trueDivisorFinsupp F K y) P ≠ 0 then f P else 0)) +
        (∑ P ∈ S, (if (trueDivisorFinsupp F K z) P ≠ 0 then f P else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ radicalDegree F K x + radicalDegree F K y + radicalDegree F K z :=
        add_le_add (add_le_add (sum_ite_le_supportDegree F K x S hn)
          (sum_ite_le_supportDegree F K y S hn)) (sum_ite_le_supportDegree F K z S hn)

private theorem support_nsmul_ne_zero {D : Place F K →₀ ℤ} {n : ℕ} (hn : n ≠ 0) :
    (n • D).support = D.support := by
  ext P
  simp [Finsupp.mem_support_iff, nsmul_eq_mul, Int.mul_eq_zero, hn]

/-- 根基次数对幂不变。 -/
theorem radicalDegree_pow {x : K} (hx : x ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    radicalDegree F K (x ^ n) = radicalDegree F K x := by
  unfold radicalDegree
  rw [trueDivisorFinsupp_pow F K hx, supportDegree, supportDegree,
    support_nsmul_ne_zero F K hn]

theorem radicalDegree_neg {x : K} (hx : x ≠ 0) :
    radicalDegree F K (-x) = radicalDegree F K x := by
  unfold radicalDegree
  rw [trueDivisorFinsupp_neg F K hx]

/-- **一般函数域 Szpiro 骨干**：极点次数不超过三根基之和加亏格项。 -/
theorem szpiro_backbone (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P)) :
    poleDegree F K w ≤
      radicalDegree F K u + radicalDegree F K v + radicalDegree F K w +
        (2 * twoChartArithmeticGenus F K - 2) := by
  have h1 := poleDegree_le_neg_minOrder F K hu hv hw hrel hcop
  have h2 := mason_mordell_triple F K D hD hDmap hu hv hw hrel hW0
  have h3 := spreadSupportDegree_le_radical_triple F K (u ^ 3) (-v ^ 2) w
  have h4 : radicalDegree F K (u ^ 3) = radicalDegree F K u :=
    radicalDegree_pow F K hu (by decide)
  have h5 : radicalDegree F K (-v ^ 2) = radicalDegree F K v := by
    rw [radicalDegree_neg F K (pow_ne_zero 2 hv), radicalDegree_pow F K hv (by decide)]
  linarith

end

end FormalDerivative.Szpiro
