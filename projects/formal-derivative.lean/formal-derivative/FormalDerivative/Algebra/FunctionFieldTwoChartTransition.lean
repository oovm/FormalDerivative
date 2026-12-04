import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree
import FormalDerivative.Algebra.FunctionFieldInfinityChart
import FormalDerivative.Algebra.FunctionFieldDegree
import FormalDerivative.Algebra.FunctionFieldTraceDualBasis

/-!
# 两图坐标格与基准 Euler/行列式接口

设 `b : Basis ι F[X] B0` 是有限图整数环的整基。本文件研究由同一族
`b i : K` 在无穷图多项式环 `F[Y]` 上张成的 `F[Y]`-格 `twoChartC`。

这里的坐标变换严格在同一个 `K` 中进行：`X = Y⁻¹`。因此，若
`X^n * z = ∑ p_i(X) b_i` 且 `p_i` 的次数小于 `n`，则 `Y^n*z ∈ C`，因为
`Y^n*p_i(X) = aeval Y (p_i.reflect n)`。这正是 `B01 = B0 + C` 的关键。

交 `B0 ∩ C` 则恰为 `F`-常数沿 `b` 的对角嵌入。直观上，若
`∑ p_i(X)b_i = ∑ q_i(Y)b_i`，把 `q_i(Y)` 写成 `X⁻¹` 的有理函数并取足够大的
`X`-分母，就得到两组 `F(X)`-坐标；`basisBase` 的唯一性说明 `p_i(X)` 与
`q_i(Y)` 在 `F(X)` 中相等。多项式与真分式同时成立只可能为常数。

本文件不定义 Euler 替换公式，也不接触判别式局部桥。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField Module

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

local instance twoChartTransitionFXB0KTower :
    IsScalarTower F[X] (ringOfIntegers F K) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

section FiniteChartBasis

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-- 有限图整基在 `K` 中的 `F[Y]`-张成。 -/
noncomputable def twoChartC : Submodule ↥(infinityPolynomials F K) K :=
  Submodule.span ↥(infinityPolynomials F K) (Set.range fun i => (b i : K))

/-- `C` 的基础生成元。 -/
theorem twoChartBasis_mem_C (i : ι) : (b i : K) ∈ twoChartC F K ι b :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `C` 也是同一族元素的 `F`-张成的标量扩张；此处只使用其 `F`-子模结构。 -/
noncomputable def twoChartCF : Submodule F K :=
  (twoChartC F K ι b).restrictScalars F

theorem twoChartCF_le_B01 : twoChartCF F K ι b ≤ (twoChartB01 F K).toSubmodule := by
  intro z hz
  change z ∈ twoChartC F K ι b at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact twoChartB0_le_B01 F K (b i).2
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
      change algebraMap ↥(infinityPolynomials F K) K a * x ∈ twoChartB01 F K
      apply (twoChartB01 F K).mul_mem _ hx
      exact twoChartBInf_le_B01 F K ((mem_twoChartBInf F K).mpr
        (isIntegral_algebraMap (R := ↥(infinityPolynomials F K)) (A := K)))

/-- `Y^n * p(X)` 在 `p` 为次数 `< n` 的余式时属于 `F[Y]`。 -/
theorem powXInv_mul_algebraMap_polynomial_mem_infinityPolynomials
    {n : ℕ} {r : Polynomial F} (hr : r.natDegree ≤ n) :
    ∃ y : ↥(infinityPolynomials F K),
      algebraMap ↥(infinityPolynomials F K) K y =
        functionFieldXInv F K ^ n * algebraMap F[X] K r := by
  let g : Polynomial F := r.reflect n
  let y : ↥(infinityPolynomials F K) := infinityPolynomialsAlgEquiv F K g
  refine ⟨y, ?_⟩
  have hdeg : r.natDegree ≤ n := hr
  letI : Invertible (functionFieldX F K) :=
    invertibleOfNonzero (functionFieldX_ne_zero F K)
  have hinv : ⅟(functionFieldX F K) = functionFieldXInv F K := by
    rw [invOf_eq_inv]
    rfl
  have hrefl := Polynomial.eval₂_reflect_mul_pow (algebraMap F K)
    (functionFieldX F K) n r hdeg
  rw [hinv, eval₂_functionFieldX F K r] at hrefl
  change (infinityPolynomialsAlgEquiv F K (r.reflect n) : K) = _
  rw [twoChart_infinityPolynomialsAlgEquiv_apply_coe F K]
  calc
    Polynomial.aeval (functionFieldXInv F K) (r.reflect n) =
        Polynomial.aeval (functionFieldXInv F K) (r.reflect n) *
          (functionFieldX F K ^ n * functionFieldXInv F K ^ n) := by
      rw [twoChart_functionFieldX_pow_mul_XInv_pow, mul_one]
    _ = (Polynomial.aeval (functionFieldXInv F K) (r.reflect n) *
          functionFieldX F K ^ n) * functionFieldXInv F K ^ n := by ring
    _ = algebraMap F[X] K r * functionFieldXInv F K ^ n :=
      congrArg (fun t : K => t * functionFieldXInv F K ^ n) hrefl
    _ = functionFieldXInv F K ^ n * algebraMap F[X] K r := by ring

/-- 反射多项式的精确求值公式。 -/
theorem powXInv_mul_aeval_reflect_eq
    {n : ℕ} {r : Polynomial F} (hr : r.natDegree ≤ n) :
    Polynomial.aeval (functionFieldXInv F K) (r.reflect n) =
      functionFieldXInv F K ^ n * algebraMap F[X] K r := by
  letI : Invertible (functionFieldX F K) :=
    invertibleOfNonzero (functionFieldX_ne_zero F K)
  have hinv : ⅟(functionFieldX F K) = functionFieldXInv F K := by
    rw [invOf_eq_inv]
    rfl
  have hrefl := Polynomial.eval₂_reflect_mul_pow (algebraMap F K)
    (functionFieldX F K) n r hr
  rw [hinv, eval₂_functionFieldX F K r] at hrefl
  calc
    Polynomial.aeval (functionFieldXInv F K) (r.reflect n) =
        Polynomial.aeval (functionFieldXInv F K) (r.reflect n) *
          (functionFieldX F K ^ n * functionFieldXInv F K ^ n) := by
      rw [twoChart_functionFieldX_pow_mul_XInv_pow, mul_one]
    _ = (Polynomial.aeval (functionFieldXInv F K) (r.reflect n) *
          functionFieldX F K ^ n) * functionFieldXInv F K ^ n := by ring
    _ = algebraMap F[X] K r * functionFieldXInv F K ^ n :=
      congrArg (fun t : K => t * functionFieldXInv F K ^ n) hrefl
    _ = functionFieldXInv F K ^ n * algebraMap F[X] K r := by ring

/-- 对有限图整基的每个坐标乘以 `Y^n`；余式次数条件保证系数进入 `F[Y]`。 -/
theorem powXInv_mul_sum_basis_mod_mem_C
    {n : ℕ} (p : ι → Polynomial F)
    (hp : ∀ i, (p i %ₘ (Polynomial.X ^ n)).natDegree < n) :
    functionFieldXInv F K ^ n *
        ∑ i, algebraMap F[X] K (p i %ₘ (Polynomial.X ^ n)) * (b i : K) ∈
      twoChartC F K ι b := by
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨y, hy⟩ := powXInv_mul_algebraMap_polynomial_mem_infinityPolynomials
    F K (Nat.le_of_lt (hp i))
  have hterm : functionFieldXInv F K ^ n *
      (algebraMap F[X] K (p i %ₘ (Polynomial.X ^ n)) * (b i : K)) =
      algebraMap ↥(infinityPolynomials F K) K y * (b i : K) := by
    rw [← mul_assoc, hy]
  rw [hterm]
  exact Submodule.smul_mem _ y (twoChartBasis_mem_C F K ι b i)

/-- 若 `X^n*z ∈ B0`，则 `z` 可分解为 `B0` 与 `C` 之和。

对每个 `F[X]`-坐标 `p_i` 使用 `p_i = q_i*X^n + r_i`。商 `q_i` 留在 `B0`，
余式 `r_i` 经反射后进入 `C`。 -/
theorem twoChartB01_le_B0_sup_CF :
    (twoChartB01 F K).toSubmodule ≤
      (twoChartB0 F K).toSubmodule ⊔ twoChartCF F K ι b := by
  intro z hz
  obtain ⟨n, hnz⟩ := (mem_twoChartB01_iff F K).mp hz
  by_cases hn0 : n = 0
  · subst n
    exact Submodule.mem_sup_left (by simpa using hnz)
  let w : ringOfIntegers F K := ⟨functionFieldX F K ^ n * z, hnz⟩
  let p : ι → Polynomial F := b.repr w
  have hw : w = ∑ i, p i • b i := by
    exact (b.sum_repr w).symm
  have hXpow_ne : functionFieldX F K ^ n ≠ 0 :=
    pow_ne_zero n (functionFieldX_ne_zero F K)
  have hz_eq : z = functionFieldXInv F K ^ n * (w : K) := by
    have hcancel : functionFieldXInv F K ^ n * functionFieldX F K ^ n = 1 :=
      twoChart_functionFieldXInv_pow_mul_X_pow F K n
    calc
      z = 1 * z := (one_mul z).symm
      _ = (functionFieldXInv F K ^ n * functionFieldX F K ^ n) * z := by rw [hcancel]
      _ = functionFieldXInv F K ^ n * (w : K) := by
        change _ = _ * (functionFieldX F K ^ n * z)
        ring
  let q : ι → Polynomial F := fun i => p i /ₘ (Polynomial.X ^ n)
  let r : ι → Polynomial F := fun i => p i %ₘ (Polynomial.X ^ n)
  let u : ringOfIntegers F K := ∑ i, q i • b i
  have huB0 : (u : K) ∈ twoChartB0 F K := u.2
  have hdeg : ∀ i, (r i).natDegree < n := by
    intro i
    have h := Polynomial.natDegree_modByMonic_lt (p i)
          (Polynomial.monic_X_pow n) (q := Polynomial.X ^ n) (by
            intro hOne
            have hdeg0 : (Polynomial.X ^ n : Polynomial F).natDegree = 0 := by
              rw [hOne]
              simp
            rw [Polynomial.natDegree_X_pow] at hdeg0
            omega)
    rw [Polynomial.natDegree_X_pow] at h
    exact h
  have hrC : functionFieldXInv F K ^ n *
      ∑ i, algebraMap F[X] K (r i) * (b i : K) ∈ twoChartC F K ι b :=
    powXInv_mul_sum_basis_mod_mem_C F K ι b p hdeg
  have hdiv : ∀ i, r i + Polynomial.X ^ n * q i = p i := fun i =>
    Polynomial.modByMonic_add_div (p i) _
  have hmapX : algebraMap F[X] K (Polynomial.X ^ n) =
      functionFieldX F K ^ n := by
    rw [map_pow, twoChart_algebraMap_X]
  have hwK : (w : K) =
      ∑ i, algebraMap F[X] K (p i) * (b i : K) := by
    rw [hw]
    change algebraMap (ringOfIntegers F K) K (∑ i, p i • b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Algebra.smul_def, map_mul]
    change algebraMap F[X] K (p i) * algebraMap (ringOfIntegers F K) K (b i) = _
    rw [IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    rfl
  have huK : (u : K) =
      ∑ i, algebraMap F[X] K (q i) * (b i : K) := by
    change algebraMap (ringOfIntegers F K) K (∑ i, q i • b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Algebra.smul_def, map_mul]
    change algebraMap F[X] K (q i) * algebraMap (ringOfIntegers F K) K (b i) = _
    rw [IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    rfl
  have hw_split : (w : K) = functionFieldX F K ^ n * (u : K) +
      ∑ i, algebraMap F[X] K (r i) * (b i : K) := by
    rw [hwK, huK, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_eq := hdiv i
    rw [← hi_eq, map_add, map_mul, hmapX]
    ring
  have hz_split : z = (u : K) + functionFieldXInv F K ^ n *
      ∑ i, algebraMap F[X] K (r i) * (b i : K) := by
    rw [hz_eq, hw_split, mul_add, ← mul_assoc,
      twoChart_functionFieldXInv_pow_mul_X_pow, one_mul]
  rw [hz_split]
  exact Submodule.add_mem_sup huB0 hrC

/-- `C ≤ B01` 且 `B01 = B0 + C`（`≤` 形式）。 -/
theorem twoChartB01_eq_B0_sup_CF :
    (twoChartB01 F K).toSubmodule =
      (twoChartB0 F K).toSubmodule ⊔ twoChartCF F K ι b := by
  apply le_antisymm
  · exact twoChartB01_le_B0_sup_CF F K ι b
  · exact sup_le (twoChartB0_le_B01 F K) (twoChartCF_le_B01 F K ι b)

/-! ## 交 `B0 ∩ C` 是常数对角格 -/

/-- `B0 ∩ C` 作为 `F`-子模。 -/
noncomputable def twoChartB0InfCF : Submodule F K :=
  (twoChartB0 F K).toSubmodule ⊓ twoChartCF F K ι b

/-- `F`-常数沿 `b` 的对角嵌入。 -/
noncomputable def twoChartConstants : Submodule F K :=
  Submodule.span F (Set.range fun c : ι → F =>
    ∑ i, algebraMap F K (c i) * (b i : K))

/-- 常数对角嵌入的坐标映射。 -/
noncomputable def twoChartConstantCoordinates : (ι → F) →ₗ[F] K where
  toFun c := ∑ i, algebraMap F K (c i) * (b i : K)
  map_add' c d := by
    simp only [Pi.add_apply, map_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    change (∑ i, algebraMap F K (a * c i) * (b i : K)) =
      a • ∑ i, algebraMap F K (c i) * (b i : K)
    rw [Algebra.smul_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul]
    ring

theorem twoChartConstantCoordinates_apply (c : ι → F) :
    twoChartConstantCoordinates F K ι b c =
      ∑ i, algebraMap F K (c i) * (b i : K) := rfl

theorem twoChartConstants_eq_range :
    twoChartConstants F K ι b = LinearMap.range (twoChartConstantCoordinates F K ι b) := by
  rw [twoChartConstants]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact LinearMap.mem_range_self _ c
  · rintro z ⟨c, rfl⟩
    exact Submodule.subset_span ⟨c, rfl⟩

/-- 常数坐标映射单射；这是 `basisBase` 在 `F(X)` 上线性无关的直接结果。 -/
theorem twoChartConstantCoordinates_injective :
    Function.Injective (twoChartConstantCoordinates F K ι b) := by
  rw [← LinearMap.ker_eq_bot]
  have hli := basisBase_linearIndependent F K ι b
  rw [linearIndependent_iff'] at hli
  have hker : LinearMap.ker (twoChartConstantCoordinates F K ι b) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hc0 : twoChartConstantCoordinates F K ι b c = 0 := hc
    have hsum : ∑ i, (algebraMap F F⟮X⟯ (c i)) • (b i : K) = 0 := by
      rw [← hc0]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F F⟮X⟯ K]
    have hzero := hli Finset.univ (fun i => algebraMap F F⟮X⟯ (c i)) hsum
    funext i
    have hi := hzero i (Finset.mem_univ i)
    exact (algebraMap F F⟮X⟯).injective (hi.trans (map_zero _).symm)
  exact hker

/-- `B0 ⊓ C` 的每个元素都有 `F[X]` 坐标。 -/
theorem mem_twoChartIntersection_coordinates {z : K}
    (hz : z ∈ (twoChartB0 F K).toSubmodule ⊓ twoChartCF F K ι b) :
    ∃ p : ι → Polynomial F,
      z = ∑ i, algebraMap F[X] K (p i) * (b i : K) := by
  obtain ⟨hb0, -⟩ := Submodule.mem_inf.mp hz
  let w : ringOfIntegers F K := ⟨z, hb0⟩
  let p : ι → Polynomial F := b.repr w
  refine ⟨p, ?_⟩
  have hw : w = ∑ i, p i • b i := (b.sum_repr w).symm
  have hwK : (w : K) = ∑ i, algebraMap F[X] K (p i) * (b i : K) := by
    rw [hw]
    change algebraMap (ringOfIntegers F K) K (∑ i, p i • b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Algebra.smul_def, map_mul]
    change algebraMap F[X] K (p i) * algebraMap (ringOfIntegers F K) K (b i) = _
    rw [IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    rfl
  exact hwK

/-- `C` 中元素的有限 `F[Y]`-坐标表示。 -/
theorem mem_twoChartC_exists_infinityPolynomial_coordinates {z : K}
    (hz : z ∈ twoChartC F K ι b) :
    ∃ q : ι → ↥(infinityPolynomials F K),
      z = ∑ i, algebraMap ↥(infinityPolynomials F K) K (q i) * (b i : K) := by
  rw [twoChartC, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨q, hq⟩ := hz
  refine ⟨q, ?_⟩
  rw [← hq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Algebra.smul_def]

/-- 给 `q i : F[Y]` 的次数一个共同上界 `n`。 -/
theorem exists_common_natDegree_bound {ι : Type*} [Fintype ι]
    (q : ι → Polynomial F) :
    ∃ n : ℕ, ∀ i, (q i).natDegree ≤ n := by
  classical
  refine ⟨Finset.univ.sup fun i => (q i).natDegree, fun i => ?_⟩
  exact Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_univ i)

/-- 对 `g : F[Y]`、`n ≥ deg g`，在同一个 `K` 中
`X^n * g(Y) = (g.reflect n)(X)`。 -/
theorem functionFieldX_pow_mul_infinityPolynomial_eq_reflect
    {n : ℕ} {g : Polynomial F} (hg : g.natDegree ≤ n) :
    functionFieldX F K ^ n *
        Polynomial.aeval (functionFieldXInv F K) g =
      algebraMap F[X] K (g.reflect n) := by
  letI : Invertible (functionFieldX F K) :=
    invertibleOfNonzero (functionFieldX_ne_zero F K)
  have hinv : ⅟(functionFieldX F K) = functionFieldXInv F K := by
    rw [invOf_eq_inv]
    rfl
  have hgdeg : (g.reflect n).natDegree ≤ n :=
    (Polynomial.natDegree_reflect_le).trans (by simp [hg])
  have hrefl := Polynomial.eval₂_reflect_mul_pow (algebraMap F K)
    (functionFieldX F K) n (g.reflect n) hgdeg
  rw [hinv, Polynomial.reflect_reflect] at hrefl
  change functionFieldX F K ^ n * Polynomial.eval₂ (algebraMap F K)
    (functionFieldXInv F K) g = algebraMap F[X] K (g.reflect n)
  rw [← eval₂_functionFieldX F K (g.reflect n)]
  rw [mul_comm]
  exact hrefl

/-- 若 `X^n z` 同时有两组整基坐标，则在 `F(X)` 上比较坐标。
这里先把等式两边都乘 `X^n`，避免构造 `F(Y) ≃ F(X)` 的中间域逆。 -/
theorem twoChart_intersection_coordinate_polynomial_eq
    {z : K} (p : ι → Polynomial F)
    (hpz : z = ∑ i, algebraMap F[X] K (p i) * (b i : K))
    (q : ι → Polynomial F)
    (hqz : z = ∑ i, Polynomial.aeval (functionFieldXInv F K) (q i) * (b i : K))
    {n : ℕ} (hn : ∀ i, (q i).natDegree ≤ n) :
    ∀ i, Polynomial.X ^ n * p i = (q i).reflect n := by
  have hzX : functionFieldX F K ^ n * z =
      ∑ i, algebraMap F[X] K (Polynomial.X ^ n * p i) * (b i : K) := by
    rw [hpz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← twoChart_algebraMap_X F K, ← map_pow, ← map_mul]
  have hzY : functionFieldX F K ^ n * z =
      ∑ i, algebraMap F[X] K ((q i).reflect n) * (b i : K) := by
    rw [hqz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, functionFieldX_pow_mul_infinityPolynomial_eq_reflect F K (hn i)]
  have hsum : ∑ i, algebraMap F[X] F⟮X⟯ (Polynomial.X ^ n * p i) • (b i : K) =
      ∑ i, algebraMap F[X] F⟮X⟯ ((q i).reflect n) • (b i : K) := by
    calc
      ∑ i, algebraMap F[X] F⟮X⟯ (Polynomial.X ^ n * p i) • (b i : K) =
          ∑ i, algebraMap F[X] K (Polynomial.X ^ n * p i) * (b i : K) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
      _ = functionFieldX F K ^ n * z := hzX.symm
      _ = ∑ i, algebraMap F[X] K ((q i).reflect n) * (b i : K) := hzY
      _ = ∑ i, algebraMap F[X] F⟮X⟯ ((q i).reflect n) • (b i : K) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
  let c₁ : ι → F⟮X⟯ := fun i => algebraMap F[X] F⟮X⟯ (Polynomial.X ^ n * p i)
  let c₂ : ι → F⟮X⟯ := fun i => algebraMap F[X] F⟮X⟯ ((q i).reflect n)
  have hv₁ : (∑ i, c₁ i • basisBase F K ι b i) =
      ∑ i, c₁ i • (b i : K) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [basisBase_apply]
  have hv₂ : (∑ i, c₂ i • basisBase F K ι b i) =
      ∑ i, c₂ i • (b i : K) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [basisBase_apply]
  have hrepr₁ := Basis.repr_sum_self (basisBase F K ι b) c₁
  have hrepr₂ := Basis.repr_sum_self (basisBase F K ι b) c₂
  have hvec : (∑ i, c₁ i • basisBase F K ι b i) =
      ∑ i, c₂ i • basisBase F K ι b i := by rw [hv₁, hv₂, hsum]
  intro i
  have hi : (basisBase F K ι b).repr
      (∑ j, c₁ j • basisBase F K ι b j) i =
      (basisBase F K ι b).repr
        (∑ j, c₂ j • basisBase F K ι b j) i := by rw [hvec]
  rw [hrepr₁, hrepr₂] at hi
  exact (RatFunc.algebraMap_injective F) hi

/-- 交格坐标中的每个 `p i` 必为常数。 -/
theorem twoChart_intersection_polynomial_natDegree_eq_zero
    {p q : ι → Polynomial F} {n : ℕ}
    (heq : ∀ i, Polynomial.X ^ n * p i = (q i).reflect n)
    (hn : ∀ i, (q i).natDegree ≤ n) (i : ι) :
    (p i).natDegree = 0 := by
  by_cases hp : p i = 0
  · rw [hp]
    simp
  · have hdeg : (p i).natDegree + n ≤ n := by
      calc
        (p i).natDegree + n = (Polynomial.X ^ n * p i).natDegree := by
          rw [Polynomial.natDegree_X_pow_mul (n := n) hp]
        _ = ((q i).reflect n).natDegree := by rw [heq i]
        _ ≤ n := (Polynomial.natDegree_reflect_le).trans (by simp [hn i])
    omega

/-- `B0 ⊓ C` 等于 `F`-常数沿 `b` 的对角嵌入。 -/
theorem twoChartB0_inf_CF_eq_constants :
    twoChartB0InfCF F K ι b = twoChartConstants F K ι b := by
  apply le_antisymm
  · intro z hz
    obtain ⟨p, hpz⟩ := mem_twoChartIntersection_coordinates F K ι b hz
    obtain ⟨qA, hqz⟩ := mem_twoChartC_exists_infinityPolynomial_coordinates F K ι b hz.2
    let q : ι → Polynomial F := fun i => (infinityPolynomialsAlgEquiv F K).symm (qA i)
    have hq_eval : ∀ i, algebraMap ↥(infinityPolynomials F K) K (qA i) =
        Polynomial.aeval (functionFieldXInv F K) (q i) := by
      intro i
      have hi := twoChart_infinityPolynomialsAlgEquiv_apply_coe F K (q i)
      rw [show infinityPolynomialsAlgEquiv F K (q i) = qA i from
        AlgEquiv.apply_symm_apply _ _] at hi
      exact hi
    have hqz' : z = ∑ i, Polynomial.aeval (functionFieldXInv F K) (q i) * (b i : K) := by
      rw [hqz]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hq_eval i]
    obtain ⟨n, hn⟩ := exists_common_natDegree_bound (F := F) (ι := ι) q
    have heq := twoChart_intersection_coordinate_polynomial_eq F K ι b p hpz q hqz' hn
    have hdeg := twoChart_intersection_polynomial_natDegree_eq_zero
      (F := F) (ι := ι) (p := p) (q := q) (n := n) heq hn
    let c : ι → F := fun i => (p i).coeff 0
    have hpC : ∀ i, p i = Polynomial.C (c i) := fun i =>
      Polynomial.eq_C_of_natDegree_eq_zero (hdeg i)
    have hzc : z = twoChartConstantCoordinates F K ι b c := by
      rw [hpz, twoChartConstantCoordinates_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpC i]
      have hC := eval₂_functionFieldX F K (Polynomial.C (c i))
      rw [Polynomial.eval₂_C] at hC
      exact congrArg (fun t : K => t * (b i : K)) hC.symm
    rw [twoChartConstants_eq_range]
    exact ⟨c, hzc.symm⟩
  · rw [twoChartConstants_eq_range]
    rintro z ⟨c, rfl⟩
    rw [twoChartConstantCoordinates_apply]
    have hsumB0 : ∑ i, algebraMap F K (c i) * (b i : K) ∈ twoChartB0 F K := by
      exact Submodule.sum_mem (twoChartB0 F K).toSubmodule fun i _ =>
        (twoChartB0 F K).mul_mem ((twoChartB0 F K).algebraMap_mem (c i)) (b i).2
    have hsumC : ∑ i, algebraMap F K (c i) * (b i : K) ∈ twoChartCF F K ι b := by
      refine Submodule.sum_mem _ fun i _ => ?_
      have hconst : algebraMap F K (c i) ∈ (infinityPolynomials F K : Subalgebra F K) :=
        (infinityPolynomials F K).algebraMap_mem (c i)
      exact Submodule.smul_mem (twoChartC F K ι b)
        (⟨algebraMap F K (c i), hconst⟩ : ↥(infinityPolynomials F K))
        (twoChartBasis_mem_C F K ι b i)
    exact ⟨hsumB0, hsumC⟩

/-- 交格到 `ι → F` 的坐标线性等价。 -/
noncomputable def twoChartIntersectionEquivFun :
    twoChartB0InfCF F K ι b ≃ₗ[F] (ι → F) := by
  let D : Submodule F K := twoChartB0InfCF F K ι b
  let f : (ι → F) →ₗ[F] D :=
    (twoChartConstantCoordinates F K ι b).codRestrict D (fun c => by
      change twoChartConstantCoordinates F K ι b c ∈ twoChartB0InfCF F K ι b
      rw [twoChartB0_inf_CF_eq_constants, twoChartConstants_eq_range]
      exact LinearMap.mem_range_self _ c)
  exact (LinearEquiv.ofBijective f ⟨by
    intro c d hcd
    apply twoChartConstantCoordinates_injective F K ι b
    exact congrArg Subtype.val hcd, by
    intro z
    have hzD : (z : K) ∈ twoChartB0InfCF F K ι b := z.2
    have hz : (z : K) ∈ twoChartConstants F K ι b := by
      rw [← twoChartB0_inf_CF_eq_constants F K ι b]
      exact hzD
    rw [twoChartConstants_eq_range] at hz
    obtain ⟨c, hc⟩ := hz
    exact ⟨c, Subtype.ext hc⟩⟩).symm

/-- `finrank F (B0 ⊓ C) = card ι`；取 `b = finBasis` 时即为 `r`。 -/
theorem finrank_twoChartB0_inf_CF :
    Module.finrank F (twoChartB0InfCF F K ι b) = Fintype.card ι := by
  rw [(twoChartIntersectionEquivFun F K ι b).finrank_eq]
  exact Module.finrank_pi F

end FiniteChartBasis

section InfinityIntegerBasis

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
  (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

/-- 每个无穷图整基元素都是 `B01` 的元素，故存在 `X^{n_j} bInf_j ∈ B0`。 -/
theorem exists_pow_mul_mem_B0_of_bInf_basis (j : ι) :
    ∃ n : ℕ, functionFieldX F K ^ n * (bInf j : K) ∈ twoChartB0 F K :=
  (mem_twoChartB01_iff F K).mp (twoChartBInf_le_B01 F K (bInf j).2)

/-- 逐基元素选取的分母指数。 -/
noncomputable def twoChartBInfDenominator (j : ι) : ℕ :=
  Classical.choose (exists_pow_mul_mem_B0_of_bInf_basis F K ι bInf j)

theorem twoChartBInfDenominator_spec (j : ι) :
    functionFieldX F K ^ twoChartBInfDenominator F K ι bInf j * (bInf j : K) ∈
      twoChartB0 F K :=
  Classical.choose_spec (exists_pow_mul_mem_B0_of_bInf_basis F K ι bInf j)

/-- `X^{n_j} bInf_j` 的有限图整基坐标。 -/
noncomputable def twoChartBInfXCoordinates (j : ι) : ι → Polynomial F :=
  let w : ringOfIntegers F K :=
    ⟨functionFieldX F K ^ twoChartBInfDenominator F K ι bInf j * (bInf j : K),
      twoChartBInfDenominator_spec F K ι bInf j⟩
  b0.repr w

/-- 所有坐标多项式次数的共同上界。 -/
noncomputable def twoChartBInfCoordinateDegreeBound : ℕ :=
  Finset.univ.sup fun j => Finset.univ.sup fun i =>
    (twoChartBInfXCoordinates F K ι b0 bInf j i).natDegree

theorem le_twoChartBInfCoordinateDegreeBound (i j : ι) :
    (twoChartBInfXCoordinates F K ι b0 bInf j i).natDegree ≤
      twoChartBInfCoordinateDegreeBound F K ι b0 bInf := by
  classical
  exact Finset.le_sup_of_le (Finset.mem_univ j)
    (Finset.le_sup (f := fun i =>
      (twoChartBInfXCoordinates F K ι b0 bInf j i).natDegree) (Finset.mem_univ i))

/-- 统一极点界 `N`；实际反射长度为 `N+n_j`。 -/
noncomputable def twoChartTransitionN : ℕ :=
  twoChartBInfCoordinateDegreeBound F K ι b0 bInf

/-- `Y^N bInf_j` 在 `b0` 下的 `F[Y]`-坐标矩阵。 -/
noncomputable def twoChartTransitionP : Matrix ι ι ↥(infinityPolynomials F K) :=
  fun i j => infinityPolynomialsAlgEquiv F K
    ((twoChartBInfXCoordinates F K ι b0 bInf j i).reflect
      (twoChartTransitionN F K ι b0 bInf +
        twoChartBInfDenominator F K ι bInf j))

/-- `X^{n_j} bInf_j` 的 `b0` 坐标展开。 -/
theorem twoChartBInfXCoordinate_sum (j : ι) :
    functionFieldX F K ^ twoChartBInfDenominator F K ι bInf j * (bInf j : K) =
      ∑ i, algebraMap F[X] K (twoChartBInfXCoordinates F K ι b0 bInf j i) *
        (b0 i : K) := by
  let w : ringOfIntegers F K :=
    ⟨functionFieldX F K ^ twoChartBInfDenominator F K ι bInf j * (bInf j : K),
      twoChartBInfDenominator_spec F K ι bInf j⟩
  have hw : w = ∑ i, twoChartBInfXCoordinates F K ι b0 bInf j i • b0 i :=
    (b0.sum_repr w).symm
  have hwK : (w : K) = ∑ i,
      algebraMap F[X] K (twoChartBInfXCoordinates F K ι b0 bInf j i) * (b0 i : K) := by
    rw [hw]
    change algebraMap (ringOfIntegers F K) K
      (∑ i, twoChartBInfXCoordinates F K ι b0 bInf j i • b0 i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Algebra.smul_def, map_mul]
    change algebraMap F[X] K (twoChartBInfXCoordinates F K ι b0 bInf j i) *
      algebraMap (ringOfIntegers F K) K (b0 i) = _
    rw [IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    rfl
  exact hwK

/-- **统一分母清除**：`Y^N bInf_j ∈ C`。 -/
theorem powY_twoChartBInf_basis_mem_C (j : ι) :
    functionFieldXInv F K ^ twoChartTransitionN F K ι b0 bInf * (bInf j : K) ∈
      twoChartC F K ι b0 := by
  let n : ℕ := twoChartBInfDenominator F K ι bInf j
  let N : ℕ := twoChartTransitionN F K ι b0 bInf
  let p : ι → Polynomial F := twoChartBInfXCoordinates F K ι b0 bInf j
  have hdeg : ∀ i, (p i).natDegree ≤ N + n := fun i =>
    (le_twoChartBInfCoordinateDegreeBound F K ι b0 bInf i j).trans (Nat.le_add_right N n)
  have hsum := twoChartBInfXCoordinate_sum F K ι b0 bInf j
  have hYbn : functionFieldXInv F K ^ N * (bInf j : K) =
      functionFieldXInv F K ^ (N + n) *
        (functionFieldX F K ^ n * (bInf j : K)) := by
    rw [pow_add]
    calc
      functionFieldXInv F K ^ N * (bInf j : K) =
          functionFieldXInv F K ^ N *
            (functionFieldXInv F K ^ n * functionFieldX F K ^ n) * (bInf j : K) := by
        rw [twoChart_functionFieldXInv_pow_mul_X_pow, mul_one]
      _ = functionFieldXInv F K ^ N * functionFieldXInv F K ^ n *
            (functionFieldX F K ^ n * (bInf j : K)) := by ring
  rw [hYbn, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨y, hy⟩ := powXInv_mul_algebraMap_polynomial_mem_infinityPolynomials
    F K (hdeg i)
  have hterm : functionFieldXInv F K ^ (N + n) *
      (algebraMap F[X] K (p i) * (b0 i : K)) =
      algebraMap ↥(infinityPolynomials F K) K y * (b0 i : K) := by
    rw [← mul_assoc, hy]
  rw [hterm]
  exact Submodule.smul_mem _ y (twoChartBasis_mem_C F K ι b0 i)

/-- `P` 的第 `j` 列在 `K` 中正是 `Y^N bInf_j` 关于 `b0` 的坐标。 -/
theorem twoChartTransitionP_column_K (j : ι) :
    ∑ i, algebraMap ↥(infinityPolynomials F K) K (twoChartTransitionP F K ι b0 bInf i j) *
        (b0 i : K) =
      functionFieldXInv F K ^ twoChartTransitionN F K ι b0 bInf * (bInf j : K) := by
  let n : ℕ := twoChartBInfDenominator F K ι bInf j
  let N : ℕ := twoChartTransitionN F K ι b0 bInf
  let m : ℕ := N + n
  have hdeg : ∀ i, (twoChartBInfXCoordinates F K ι b0 bInf j i).natDegree ≤ m := fun i =>
    (le_twoChartBInfCoordinateDegreeBound F K ι b0 bInf i j).trans (Nat.le_add_right N n)
  have hYbn : functionFieldXInv F K ^ N * (bInf j : K) =
      functionFieldXInv F K ^ m *
        (functionFieldX F K ^ n * (bInf j : K)) := by
    rw [show m = N + n from rfl, pow_add]
    calc
      functionFieldXInv F K ^ N * (bInf j : K) =
          functionFieldXInv F K ^ N *
            (functionFieldXInv F K ^ n * functionFieldX F K ^ n) * (bInf j : K) := by
        rw [twoChart_functionFieldXInv_pow_mul_X_pow, mul_one]
      _ = functionFieldXInv F K ^ N * functionFieldXInv F K ^ n *
            (functionFieldX F K ^ n * (bInf j : K)) := by ring
  rw [hYbn, twoChartBInfXCoordinate_sum F K ι b0 bInf j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change algebraMap ↥(infinityPolynomials F K) K
      (infinityPolynomialsAlgEquiv F K
        ((twoChartBInfXCoordinates F K ι b0 bInf j i).reflect m)) * (b0 i : K) = _
  have heval := twoChart_infinityPolynomialsAlgEquiv_apply_coe F K
    ((twoChartBInfXCoordinates F K ι b0 bInf j i).reflect m)
  calc
    algebraMap ↥(infinityPolynomials F K) K
          (infinityPolynomialsAlgEquiv F K
            ((twoChartBInfXCoordinates F K ι b0 bInf j i).reflect m)) * (b0 i : K) =
        (functionFieldXInv F K ^ m *
          algebraMap F[X] K (twoChartBInfXCoordinates F K ι b0 bInf j i)) * (b0 i : K) :=
      congrArg (fun t : K => t * (b0 i : K))
        (heval.trans (powXInv_mul_aeval_reflect_eq F K (hdeg i)))
    _ = functionFieldXInv F K ^ m *
          (algebraMap F[X] K (twoChartBInfXCoordinates F K ι b0 bInf j i) *
            (b0 i : K)) := mul_assoc _ _ _

/-- **统一包含**：`Y^N B∞ ≤ C`。 -/
theorem powY_mul_twoChartBInf_le_C
    (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K)) :
    ∃ N : ℕ, ∀ z ∈ twoChartBInf F K,
      functionFieldXInv F K ^ N * z ∈ twoChartC F K ι b0 := by
  refine ⟨twoChartTransitionN F K ι b0 bInf, ?_⟩
  intro z hz
  let zA : InfinityIntegers F K := ⟨z, hz⟩
  have hzsum : zA = ∑ j, bInf.repr zA j • bInf j := (bInf.sum_repr zA).symm
  rw [show z = (zA : K) from rfl, hzsum]
  change functionFieldXInv F K ^ twoChartTransitionN F K ι b0 bInf *
    algebraMap (InfinityIntegers F K) K (∑ j, bInf.repr zA j • bInf j) ∈ _
  rw [map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul]
  rw [mul_left_comm]
  exact (twoChartC F K ι b0).smul_mem (bInf.repr zA j)
    (powY_twoChartBInf_basis_mem_C F K ι b0 bInf j)

#print axioms powY_twoChartBInf_basis_mem_C
#print axioms twoChartTransitionP_column_K
#print axioms powY_mul_twoChartBInf_le_C

end InfinityIntegerBasis

end

end FormalDerivative
