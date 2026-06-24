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

/-! ## 非齐次方程的有限迭代 -/

variable {U : Type*} [Field U]

/-- 前向权重乘积 `Q_n=∏_{j<n} σ^j(a)`。 -/
noncomputable def iterWeightProd (σ : U ≃+* U) (a : U) (n : ℕ) : U :=
  ∏ j ∈ Finset.range n, σ^[j] a

@[simp]
theorem iterWeightProd_zero (σ : U ≃+* U) (a : U) : iterWeightProd σ a 0 = 1 := by
  simp [iterWeightProd]

theorem iterWeightProd_succ (σ : U ≃+* U) (a : U) (n : ℕ) :
    iterWeightProd σ a (n + 1) = iterWeightProd σ a n * σ^[n] a := by
  rw [iterWeightProd, Finset.prod_range_succ, iterWeightProd]

theorem iterate_map_mul (σ : U ≃+* U) (n : ℕ) (x y : U) :
    σ^[n] (x * y) = σ^[n] x * σ^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_mul]

theorem iterate_map_add (σ : U ≃+* U) (n : ℕ) (x y : U) :
    σ^[n] (x + y) = σ^[n] x + σ^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_add]

theorem iterate_map_ne_zero (σ : U ≃+* U) (n : ℕ) {x : U} (hx : x ≠ 0) :
    σ^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (map_ne_zero σ).mpr ih

/-- 若 `σ` 保持 `intDegree`，迭代也保持。 -/
theorem intDegree_iterate {K : Type*} [Field K] (σ : RatFunc K ≃+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x) (n : ℕ) (x : RatFunc K) :
    intDegree (σ^[n] x) = intDegree x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [hσ, ih]

/-- 权重乘积的次数为各次迭代次数之和。 -/
theorem intDegree_iterWeightProd {K : Type*} [Field K] (σ : RatFunc K ≃+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x) {a : RatFunc K} (ha : a ≠ 0) (n : ℕ) :
    intDegree (iterWeightProd σ a n) = (n : ℤ) * intDegree a := by
  induction n with
  | zero => simp [iterWeightProd]
  | succ n ih =>
      rw [iterWeightProd_succ, intDegree_mul (by
        exact Finset.prod_ne_zero_iff.mpr fun j hj => iterate_map_ne_zero σ j ha)
        (iterate_map_ne_zero σ n ha), ih, intDegree_iterate σ hσ n a]
      push_cast
      ring

/-- 权重乘积之逆的次数为 `-(n : ℤ) * intDegree a`。 -/
theorem intDegree_iterWeightProd_inv {K : Type*} [Field K] (σ : RatFunc K ≃+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x) {a : RatFunc K} (ha : a ≠ 0) (n : ℕ) :
    intDegree (iterWeightProd σ a n)⁻¹ = -(n : ℤ) * intDegree a := by
  rw [intDegree_inv, intDegree_iterWeightProd σ hσ ha n]
  ring

/-- 若第 `j` 项次数至多 `j+1`，则前 `n` 项之和的次数至多 `n`。 -/
theorem intDegree_sum_range_le {K : Type*} [Field K] (f : ℕ → RatFunc K)
    (hf : ∀ j, intDegree (f j) ≤ (j + 1 : ℤ)) (n : ℕ) :
    intDegree (∑ j ∈ Finset.range n, f j) ≤ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases hzero : ∑ j ∈ Finset.range n, f j + f n = 0
      · rw [hzero, intDegree_zero]
        exact Int.natCast_nonneg _
      · exact le_trans (intDegree_add_le hzero) (by
          exact max_le (le_trans ih (by push_cast; omega)) (by simpa using hf n))

/-- Pellarin 迭代中第 `j` 个源项的次数：`Q_{j+1}⁻¹σ^j(R)`。 -/
theorem intDegree_iterRemainderTerm {K : Type*} [Field K] (σ : RatFunc K ≃+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x) {a R : RatFunc K} (ha : a ≠ 0)
    (haDeg : intDegree a = -1) (hR : intDegree R = 0) (j : ℕ) :
    intDegree ((iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R) ≤ ((j + 1 : ℕ) : ℤ) := by
  by_cases hR0 : R = 0
  · subst R
    have hz : σ^[j] (0 : RatFunc K) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => simp [Function.iterate_succ_apply', ih]
    rw [hz, mul_zero, intDegree_zero]
    positivity
  · have hRj : σ^[j] R ≠ 0 := iterate_map_ne_zero σ j hR0
    have hQ : iterWeightProd σ a (j + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk => iterate_map_ne_zero σ k ha
    rw [intDegree_mul (inv_ne_zero hQ) hRj,
      intDegree_iterWeightProd_inv σ hσ ha (j + 1), intDegree_iterate σ hσ j R, hR, haDeg]
    simp

/-- 式 (8) 的有限余项和：`deg(Σ_{j<n}Q_{j+1}⁻¹σ^j R)≤n`。 -/
theorem intDegree_iterRemainderSum_le {K : Type*} [Field K] (σ : RatFunc K ≃+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x) {a R : RatFunc K} (ha : a ≠ 0)
    (haDeg : intDegree a = -1) (hR : intDegree R = 0) (n : ℕ) :
    intDegree (∑ j ∈ Finset.range n,
      (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R) ≤ (n : ℤ) := by
  apply intDegree_sum_range_le
  intro j
  exact intDegree_iterRemainderTerm σ hσ ha haDeg hR j

/-- 式 (8) 的首项次数：`deg(Q_n⁻¹σ^n u)=n+deg u`。 -/
theorem intDegree_iterLeadingTerm {K : Type*} [Field K] (σ : RatFunc K ≃+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x) {a u : RatFunc K}
    (ha : a ≠ 0) (hu : u ≠ 0) (n : ℕ) :
    intDegree ((iterWeightProd σ a n)⁻¹ * σ^[n] u) =
      -(n : ℤ) * intDegree a + intDegree u := by
  have hQ : iterWeightProd σ a n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => iterate_map_ne_zero σ j ha
  rw [intDegree_mul (inv_ne_zero hQ) (iterate_map_ne_zero σ n hu),
    intDegree_iterWeightProd_inv σ hσ ha n, intDegree_iterate σ hσ n u]

/-- Pellarin 首项的次数简化为 `n+deg u`。 -/
theorem intDegree_iterLeadingTerm_pellarin {K : Type*} [Field K]
    (σ : RatFunc K ≃+* RatFunc K) (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u : RatFunc K} (ha : a ≠ 0) (haDeg : intDegree a = -1) (hu : u ≠ 0) (n : ℕ) :
    intDegree ((iterWeightProd σ a n)⁻¹ * σ^[n] u) = (n : ℤ) + intDegree u := by
  rw [intDegree_iterLeadingTerm σ hσ ha hu n, haDeg]
  ring

/-- **有限迭代公式**：`u=Q_n⁻¹σ^n(u)+∑_{j<n}Q_{j+1}⁻¹σ^j(R)`。 -/
theorem iterate_weight_equation (σ : U ≃+* U) {a u R : U} (ha : a ≠ 0)
    (hu : a * u = σ u + R) (n : ℕ) :
    u = (iterWeightProd σ a n)⁻¹ * σ^[n] u
      + ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R := by
  have hσne (j : ℕ) : σ^[j] a ≠ 0 := iterate_map_ne_zero σ j ha
  have hQne (n : ℕ) : iterWeightProd σ a n ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun j hj => hσne j
  induction n with
  | zero => simp
  | succ n ih =>
      have hn := congrArg (fun x => σ^[n] x) hu
      rw [iterate_map_mul, iterate_map_add] at hn
      have hcomm : σ^[n] (σ u) = σ^[n + 1] u :=
        (Function.iterate_succ_apply σ n u).symm
      have hstep :
          (iterWeightProd σ a n)⁻¹ * σ^[n] u
            = (iterWeightProd σ a (n + 1))⁻¹ * σ^[n + 1] u
              + (iterWeightProd σ a (n + 1))⁻¹ * σ^[n] R := by
        have hq : iterWeightProd σ a n =
            iterWeightProd σ a (n + 1) * (σ^[n] a)⁻¹ := by
          rw [iterWeightProd_succ]
          field_simp [hσne n]
        rw [hq]
        field_simp [hQne n, hσne n]
        rw [hn, hcomm]
      calc
        u = (iterWeightProd σ a n)⁻¹ * σ^[n] u
            + ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R := ih
        _ = (iterWeightProd σ a (n + 1))⁻¹ * σ^[n + 1] u
            + (iterWeightProd σ a (n + 1))⁻¹ * σ^[n] R
            + ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R := by
          rw [hstep]
        _ = (iterWeightProd σ a (n + 1))⁻¹ * σ^[n + 1] u
            + ((∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R)
              + (iterWeightProd σ a (n + 1))⁻¹ * σ^[n] R) := by ring
        _ = (iterWeightProd σ a (n + 1))⁻¹ * σ^[n + 1] u
            + ∑ j ∈ Finset.range (n + 1),
              (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R := by
          rw [Finset.sum_range_succ]

/-- 迭代公式与首项/余项次数界的打包形式。 -/
theorem iterate_weight_equation_with_degree_bounds {K : Type*} [Field K]
    (σ : RatFunc K ≃+* RatFunc K) (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u R : RatFunc K} (ha : a ≠ 0) (hu : u ≠ 0)
    (haDeg : intDegree a = -1) (hR : intDegree R = 0)
    (heq : a * u = σ u + R) (n : ℕ) :
    u = (iterWeightProd σ a n)⁻¹ * σ^[n] u +
      ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R ∧
    intDegree ((iterWeightProd σ a n)⁻¹ * σ^[n] u) = (n : ℤ) + intDegree u ∧
    intDegree (∑ j ∈ Finset.range n,
      (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R) ≤ (n : ℤ) := by
  refine ⟨iterate_weight_equation σ ha heq n, ?_,
    intDegree_iterRemainderSum_le σ hσ ha haDeg hR n⟩
  rw [intDegree_iterLeadingTerm σ hσ ha hu n, haDeg]
  ring

/-- 若首项次数严格高于余项，则和的次数等于首项次数且非零。 -/
theorem intDegree_leading_add_remainder {K : Type*} [Field K] {lead rem : RatFunc K}
    (hlead : lead ≠ 0) (hle : intDegree rem < intDegree lead) :
    lead + rem ≠ 0 ∧ intDegree (lead + rem) = intDegree lead := by
  have hne : lead + rem ≠ 0 := by
    intro h
    have hrem : rem = -lead := by
      exact eq_neg_of_add_eq_zero_right h
    rw [hrem, intDegree_neg] at hle
    exact (lt_self_iff_false _).mp hle
  refine ⟨hne, ?_⟩
  have hadd := intDegree_add_le hne
  by_contra hneDeg
  have hlt : intDegree (lead + rem) < intDegree lead :=
    lt_of_le_of_ne (le_trans hadd (max_le (le_refl _) hle.le)) hneDeg
  have hlead_eq : lead = (lead + rem) - rem := by ring
  have hsubne : (lead + rem) + (-rem) ≠ 0 := by
    have heq : (lead + rem) + (-rem) = lead := by ring
    rw [heq]
    exact hlead
  have hdeg := intDegree_add_le (x := lead + rem) (y := -rem) hsubne
  rw [intDegree_neg] at hdeg
  have hmax : max (intDegree (lead + rem)) (intDegree rem) < intDegree lead :=
    max_lt hlt hle
  have hleaddeg : intDegree lead ≤ max (intDegree (lead + rem)) (intDegree rem) := by
    have heq : (lead + rem) + (-rem) = lead := by abel
    have hdeg' := intDegree_add_le (x := lead + rem) (y := -rem) hsubne
    rw [heq, intDegree_neg] at hdeg'
    exact hdeg'
  exact (not_le_of_gt hmax) hleaddeg

/-- 若 `deg u≥0`，迭代首项严格高于有限余项，故迭代式非零且次数为 `n+deg u`。 -/
theorem iterate_leading_dominates_remainder {K : Type*} [Field K]
    (σ : RatFunc K ≃+* RatFunc K) (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u R : RatFunc K} (ha : a ≠ 0) (hu : u ≠ 0)
    (haDeg : intDegree a = -1) (hR : intDegree R = 0)
    (huDeg : 0 < intDegree u) (n : ℕ) :
    let lead := (iterWeightProd σ a n)⁻¹ * σ^[n] u
    let rem := ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R
    lead + rem ≠ 0 ∧ intDegree (lead + rem) = (n : ℤ) + intDegree u := by
  dsimp only
  have hlead := intDegree_iterLeadingTerm_pellarin σ hσ ha haDeg hu n
  have hrem := intDegree_iterRemainderSum_le σ hσ ha haDeg hR n
  have hleadne : (iterWeightProd σ a n)⁻¹ * σ^[n] u ≠ 0 := by
    exact mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      iterate_map_ne_zero σ j ha)) (iterate_map_ne_zero σ n hu)
  have hlt : intDegree (∑ j ∈ Finset.range n,
      (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R) <
      intDegree ((iterWeightProd σ a n)⁻¹ * σ^[n] u) := by
    rw [hlead]
    linarith
  obtain ⟨hne, hdeg⟩ := intDegree_leading_add_remainder hleadne hlt
  exact ⟨hne, by rw [hdeg, hlead]⟩

/-- **正次数分支排除**：`deg u>0` 时，Pellarin 型非齐次方程没有有理解。 -/
theorem no_positive_degree_solution {K : Type*} [Field K]
    (σ : RatFunc K ≃+* RatFunc K) (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u R : RatFunc K} (ha : a ≠ 0) (hu : u ≠ 0)
    (haDeg : intDegree a = -1) (hR : intDegree R = 0)
    (huDeg : 0 < intDegree u) (heq : a * u = σ u + R) : False := by
  have hdom := iterate_leading_dominates_remainder σ hσ ha hu haDeg hR huDeg 1
  have hiter := iterate_weight_equation σ ha heq 1
  obtain ⟨_, hdeg⟩ := hdom
  have huDegEq : intDegree u = 1 + intDegree u := by
    nth_rewrite 1 [hiter]
    exact hdeg
  omega

/-- **迭代顶项抵消的必要性**：若 `u` 是次数 `0` 的非零解且 `n>0`，
则有限余项和不能低于 `n` 次，否则 `u=lead+rem` 会有 `n` 次。
结合已有上界，余项和的次数恰为 `n`。 -/
theorem iterate_remainder_degree_eq_of_solution {K : Type*} [Field K]
    (σ : RatFunc K ≃+* RatFunc K) (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a u R : RatFunc K} (ha : a ≠ 0) (hu : u ≠ 0)
    (haDeg : intDegree a = -1) (hR : intDegree R = 0)
    (huDeg : intDegree u = 0) (heq : a * u = σ u + R)
    (n : ℕ) (hn : 0 < n) :
    intDegree (∑ j ∈ Finset.range n,
      (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R) = (n : ℤ) := by
  let lead := (iterWeightProd σ a n)⁻¹ * σ^[n] u
  let rem := ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R
  have hlead : intDegree lead = (n : ℤ) + intDegree u :=
    intDegree_iterLeadingTerm_pellarin σ hσ ha haDeg hu n
  have hrem : intDegree rem ≤ (n : ℤ) :=
    intDegree_iterRemainderSum_le σ hσ ha haDeg hR n
  have hleadne : lead ≠ 0 := by
    exact mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      iterate_map_ne_zero σ j ha)) (iterate_map_ne_zero σ n hu)
  have hiter : u = lead + rem := iterate_weight_equation σ ha heq n
  have hsumdeg : intDegree (lead + rem) = 0 := by rw [← hiter]; exact huDeg
  by_contra hne
  have hltn : intDegree rem < (n : ℤ) := lt_of_le_of_ne hrem hne
  have hltlead : intDegree rem < intDegree lead := by
    rw [hlead, huDeg]
    simpa using hltn
  have hdom := intDegree_leading_add_remainder hleadne hltlead
  rw [hdom.2] at hsumdeg
  rw [hlead, huDeg] at hsumdeg
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  omega

/-- 若第 `j` 个扭转权重为 `c_j⁻¹`，则前向权重乘积为 `(∏_{j<n}c_j)⁻¹`。 -/
theorem iterWeightProd_eq_inv_prod (σ : U ≃+* U) {a : U} (c : ℕ → U)
    (hc : ∀ j, σ^[j] a = (c j)⁻¹) (_hc0 : ∀ j, c j ≠ 0) (n : ℕ) :
    iterWeightProd σ a n = (∏ j ∈ Finset.range n, c j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iterWeightProd_succ, ih, hc n, Finset.prod_range_succ, mul_inv_rev]
      ring

/-- **无逆元的迭代公式**：当 `σ^j(a)=c_j⁻¹` 时，
`u=(∏_{j<n}c_j)σ^n(u)+∑_{j<n}(∏_{j≤k}c_k)σ^j(R)`。 -/
theorem iterate_weight_equation_of_reciprocals
    (σ : U ≃+* U) {a u R : U} (c : ℕ → U)
    (hc : ∀ j, σ^[j] a = (c j)⁻¹) (hc0 : ∀ j, c j ≠ 0)
    (hu : a * u = σ u + R) (n : ℕ) :
    u = (∏ j ∈ Finset.range n, c j) * σ^[n] u
      + ∑ j ∈ Finset.range n, (∏ k ∈ Finset.range (j + 1), c k) * σ^[j] R := by
  have h0 := hc 0
  simp only [Function.iterate_zero_apply] at h0
  have ha : a ≠ 0 := by
    rw [h0]
    exact inv_ne_zero (hc0 0)
  have hQ := iterWeightProd_eq_inv_prod σ c hc hc0
  calc
    u = (iterWeightProd σ a n)⁻¹ * σ^[n] u
        + ∑ j ∈ Finset.range n, (iterWeightProd σ a (j + 1))⁻¹ * σ^[j] R :=
      iterate_weight_equation σ ha hu n
    _ = (∏ j ∈ Finset.range n, c j) * σ^[n] u
        + ∑ j ∈ Finset.range n, (∏ k ∈ Finset.range (j + 1), c k) * σ^[j] R := by
      congr 1
      · rw [hQ n, inv_inv]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [hQ (j + 1), inv_inv]

end Kubota
end FormalDerivativeSchanuel
