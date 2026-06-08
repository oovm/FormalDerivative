import FormalDerivative.Algebra.FunctionFieldRatFuncInfinity

/-!
# 两图 Čech 初等模型：`H⁰`、`H¹` 与算术 Euler 特征

令 `B0 = ringOfIntegers F K`、`B∞ = InfinityIntegers F K`，并把它们看成 `K` 的
`F`-子代数。公共 Laurent 正则环采用 `B0[1/X]` 在 `K` 中的像：

`z ∈ B01` 当且仅当存在 `n : ℕ` 使得 `X^n * z ∈ B0`。

这个定义避免了从 `Localization.Away X` 到 `K` 构造商环映射时的额外 coercion；
它与 `B0`  adjoin `X⁻¹` 给出的子代数相同。两图之和为 `B0 + B∞`，于是

* `H0 = B0 ∩ B∞`；
* `H1 = B01 / (B0 + B∞)`（准确地说是除以该和在 `B01` 中的 comap）。

这里不假设 `H0 = F`。Euler 特征和算术 genus 分别为
`χ = finrank F H0 - finrank F H1`、`g = 1 - χ`。在有限维数尚未证明时，
这两个定义只是形式的整数值；无穷维数时 `finrank` 的约定使它们不能直接用于
Riemann–Roch 数值公式。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- `F → F[X] → K` 的标量塔。Mathlib 没有把它注册为全局实例。 -/
theorem twoChart_f_polynomial_k_tower : IsScalarTower F F[X] K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K c,
    IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K (algebraMap F F[X] c),
    IsScalarTower.algebraMap_apply F F[X] F⟮X⟯ c]

/-- `F → B0 → K` 的标量塔。 -/
theorem twoChart_f_b0_k_tower : IsScalarTower F (ringOfIntegers F K) K := by
  haveI := twoChart_f_polynomial_k_tower F K
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (ringOfIntegers F K) c =
      algebraMap F[X] (ringOfIntegers F K) (algebraMap F F[X] c) from rfl,
    ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K
      (algebraMap F F[X] c),
    ← IsScalarTower.algebraMap_apply F F[X] K c]

/-- `F → F[Y] → K` 的标量塔。 -/
theorem twoChart_f_infinityPolynomials_k_tower :
    IsScalarTower F ↥(infinityPolynomials F K) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `F → B∞ → K` 的标量塔。 -/
theorem twoChart_f_bInf_k_tower : IsScalarTower F (InfinityIntegers F K) K := by
  haveI := twoChart_f_infinityPolynomials_k_tower F K
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (InfinityIntegers F K) c =
      algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (algebraMap F ↥(infinityPolynomials F K) c) from rfl,
    ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
      (InfinityIntegers F K) K (algebraMap F ↥(infinityPolynomials F K) c),
    ← IsScalarTower.algebraMap_apply F ↥(infinityPolynomials F K) K c]

/-- `B0` 在 `K` 中的 `F`-子代数像。 -/
noncomputable def twoChartB0 : Subalgebra F K := by
  haveI := twoChart_f_polynomial_k_tower F K
  exact (ringOfIntegers F K).restrictScalars F

/-- `B∞` 在 `K` 中的 `F`-子代数像。 -/
noncomputable def twoChartBInf : Subalgebra F K := by
  haveI := twoChart_f_infinityPolynomials_k_tower F K
  exact (integralClosure ↥(infinityPolynomials F K) K).restrictScalars F

theorem mem_twoChartB0 {z : K} :
    z ∈ twoChartB0 F K ↔ IsIntegral F[X] z :=
  Iff.rfl

theorem mem_twoChartBInf {z : K} :
    z ∈ twoChartBInf F K ↔ IsIntegral ↥(infinityPolynomials F K) z := by
  change z ∈ integralClosure ↥(infinityPolynomials F K) K ↔
    IsIntegral ↥(infinityPolynomials F K) z
  exact Iff.rfl

/-- 标准坐标 `X` 属于 `B0`。 -/
theorem functionFieldX_mem_twoChartB0 : functionFieldX F K ∈ twoChartB0 F K := by
  rw [functionFieldX_eq_algebraMap_X F K]
  change algebraMap (ringOfIntegers F K) K
    (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) ∈
      (ringOfIntegers F K : Subalgebra F[X] K)
  exact (algebraMap F[X] (ringOfIntegers F K) Polynomial.X).2

/-- `F[X]` 中坐标 `X` 映入 `K` 就是 `functionFieldX`。 -/
theorem twoChart_algebraMap_X :
    algebraMap F[X] K Polynomial.X = functionFieldX F K := by
  rw [← eval₂_functionFieldX F K Polynomial.X, Polynomial.eval₂_X]

/-- 图表等价把 `p : F[X]` 送到 `aeval Y p`。 -/
theorem twoChart_infinityPolynomialsAlgEquiv_apply_coe (p : Polynomial F) :
    (infinityPolynomialsAlgEquiv F K p : K) =
      Polynomial.aeval (functionFieldXInv F K) p := by
  have hmem : functionFieldXInv F K ∈ (infinityPolynomials F K : Set K) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  show (Subalgebra.val (infinityPolynomials F K)
      (Polynomial.aeval ⟨functionFieldXInv F K, hmem⟩ p) : K) = _
  rw [← Polynomial.aeval_algHom_apply (Subalgebra.val (infinityPolynomials F K))
    ⟨functionFieldXInv F K, hmem⟩ p]
  rfl

/-- `X` 的正幂属于 `B0`。 -/
theorem functionFieldX_pow_mem_twoChartB0 (n : ℕ) :
    functionFieldX F K ^ n ∈ twoChartB0 F K :=
  (twoChartB0 F K).pow_mem (functionFieldX_mem_twoChartB0 F K) n

/-- `B0[1/X]` 在 `K` 中的像。 -/
noncomputable def twoChartB01 : Subalgebra F K where
  carrier := {z : K | ∃ n : ℕ, functionFieldX F K ^ n * z ∈ twoChartB0 F K}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simpa using one_mem (twoChartB0 F K)⟩
  add_mem' := by
    intro z w hz hw
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    refine ⟨n + m, ?_⟩
    have hx : functionFieldX F K ^ m ∈ twoChartB0 F K :=
      functionFieldX_pow_mem_twoChartB0 F K m
    have hx' : functionFieldX F K ^ n ∈ twoChartB0 F K :=
      functionFieldX_pow_mem_twoChartB0 F K n
    have hz' := (twoChartB0 F K).mul_mem hx hn
    have hw' := (twoChartB0 F K).mul_mem hx' hm
    convert (twoChartB0 F K).add_mem hz' hw' using 1
    rw [pow_add]
    ring
  mul_mem' := by
    intro z w hz hw
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    refine ⟨n + m, ?_⟩
    have hprod := (twoChartB0 F K).mul_mem hn hm
    convert hprod using 1
    rw [pow_add]
    ring
  algebraMap_mem' := by
    intro a
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_mul]
    exact (twoChartB0 F K).algebraMap_mem a

theorem mem_twoChartB01_iff {z : K} :
    z ∈ twoChartB01 F K ↔
      ∃ n : ℕ, functionFieldX F K ^ n * z ∈ twoChartB0 F K :=
  Iff.rfl

theorem twoChartB0_le_B01 : twoChartB0 F K ≤ twoChartB01 F K := by
  intro z hz
  exact ⟨0, by simpa using hz⟩

/-- 倒数坐标 `Y = X⁻¹` 属于 `B01`。 -/
theorem functionFieldXInv_mem_twoChartB01 :
    functionFieldXInv F K ∈ twoChartB01 F K := by
  refine ⟨1, ?_⟩
  rw [pow_one, functionFieldXInv, mul_inv_cancel₀ (functionFieldX_ne_zero F K)]
  exact one_mem _

/-! ## 清除 `F[Y]` 整方程的分母 -/

/-- 若 `z` 在 `F[Y]` 上整，则某个 `X^n * z` 在 `F[X]` 上整。

证明把整方程的系数从 `F[Y]` 提到 `F[X]`，再统一反射这些系数。所得的以 `T`
为外变量的多项式仍以 `z` 为根，其首系数为 `X^n`；于是
`RingHom.isIntegralElem_leadingCoeff_mul` 给出结论。 -/
theorem exists_pow_mul_isIntegral_FX_of_isIntegral_FY {z : K}
    (hz : IsIntegral ↥(infinityPolynomials F K) z) :
    ∃ n : ℕ, IsIntegral F[X] (functionFieldX F K ^ n * z) := by
  classical
  let A := infinityPolynomials F K
  let e : Polynomial F ≃ₐ[F] A := infinityPolynomialsAlgEquiv F K
  obtain ⟨p, hpm, hp0⟩ := hz
  let q : (Polynomial F)[X] := p.map e.symm.toRingHom
  have hqm : q.Monic := hpm.map e.symm.toRingHom
  have hq0 : Polynomial.eval₂ (Polynomial.aeval (functionFieldXInv F K)).toRingHom z q = 0 := by
    have hmapq : Polynomial.map e.toRingHom q = p := by
      rw [show q = Polynomial.map e.symm.toRingHom p from rfl,
        Polynomial.map_map]
      have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id A := by
        exact RingEquiv.toRingHom_comp_symm_toRingHom e.toRingEquiv
      rw [hcomp]
      simp
    have hcomp : (Polynomial.aeval (functionFieldXInv F K)).toRingHom =
          (algebraMap A K).comp e.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        change Polynomial.aeval (functionFieldXInv F K) (Polynomial.C a) =
          algebraMap A K (e (Polynomial.C a))
        rw [Polynomial.aeval_C]
        have he : e (Polynomial.C a) = algebraMap F A a := by
          change e (algebraMap F (Polynomial F) a) = algebraMap F A a
          exact e.commutes a
        rw [he, ← IsScalarTower.algebraMap_apply F A K]
      · change Polynomial.aeval (functionFieldXInv F K) Polynomial.X =
          algebraMap A K (e Polynomial.X)
        rw [Polynomial.aeval_X]
        change functionFieldXInv F K =
          (infinityPolynomialsAlgEquiv F K Polynomial.X : K)
        rw [infinityPolynomialsAlgEquiv,
          Polynomial.algEquivOfTranscendental_apply, Polynomial.aeval_X]
    rw [hcomp, ← Polynomial.eval₂_map, hmapq]
    exact hp0
  let N : ℕ := q.support.sup fun i => (q.coeff i).natDegree
  have hN : ∀ i : ℕ, (q.coeff i).natDegree ≤ N := by
    intro i
    by_cases hi : i ∈ q.support
    · exact Finset.le_sup (f := fun j => (q.coeff j).natDegree) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      simp
  let Q : (Polynomial F)[X] :=
    q.sum fun i r => Polynomial.C (r.reflect N) * Polynomial.X ^ i
  have hXmap : algebraMap F[X] K Polynomial.X = functionFieldX F K := by
    rw [← eval₂_functionFieldX F K Polynomial.X, Polynomial.eval₂_X]
  have href : ∀ i : ℕ,
      algebraMap F[X] K ((q.coeff i).reflect N) =
        functionFieldX F K ^ N *
          Polynomial.aeval (functionFieldXInv F K) (q.coeff i) := by
    intro i
    have hdeg : ((q.coeff i).reflect N).natDegree ≤ N :=
      (Polynomial.natDegree_reflect_le).trans (by simp [hN i])
    letI : Invertible (functionFieldX F K) :=
      invertibleOfNonzero (functionFieldX_ne_zero F K)
    have hinv : ⅟(functionFieldX F K) = functionFieldXInv F K := by
      rw [invOf_eq_inv]
      rfl
    have hr := Polynomial.eval₂_reflect_mul_pow (algebraMap F K)
      (functionFieldX F K) N ((q.coeff i).reflect N) hdeg
    rw [Polynomial.reflect_reflect, hinv] at hr
    rw [← eval₂_functionFieldX F K ((q.coeff i).reflect N)]
    rw [show Polynomial.aeval (functionFieldXInv F K) (q.coeff i) =
      Polynomial.eval₂ (algebraMap F K) (functionFieldXInv F K) (q.coeff i) from rfl]
    rw [← hr, mul_comm]
  have hQroot : Polynomial.eval₂ (algebraMap F[X] K) z Q = 0 := by
    have hsum : Polynomial.eval₂ (algebraMap F[X] K) z Q =
        functionFieldX F K ^ N *
          Polynomial.eval₂ (Polynomial.aeval (functionFieldXInv F K)).toRingHom z q := by
      rw [show Q = ∑ i ∈ q.support,
          Polynomial.C ((q.coeff i).reflect N) * Polynomial.X ^ i from rfl]
      rw [Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      calc
        ∑ i ∈ q.support, algebraMap F[X] K ((q.coeff i).reflect N) * z ^ i =
            ∑ i ∈ q.support,
              (functionFieldX F K ^ N *
                Polynomial.aeval (functionFieldXInv F K) (q.coeff i)) * z ^ i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [href i]
        _ = functionFieldX F K ^ N *
            Polynomial.eval₂ (Polynomial.aeval (functionFieldXInv F K)).toRingHom z q := by
          change ∑ i ∈ q.support, functionFieldX F K ^ N *
              Polynomial.aeval (functionFieldXInv F K) (q.coeff i) * z ^ i =
            functionFieldX F K ^ N *
              ∑ i ∈ q.support,
                (Polynomial.aeval (functionFieldXInv F K)).toRingHom (q.coeff i) * z ^ i
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ac_rfl
    rw [hsum, hq0, mul_zero]
  have hQdeg : Q.natDegree ≤ q.natDegree := by
    rw [show Q = ∑ i ∈ q.support,
        Polynomial.C ((q.coeff i).reflect N) * Polynomial.X ^ i from rfl]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ i).trans
      (Polynomial.le_natDegree_of_mem_supp i hi)
  have hQcoeff : Q.coeff q.natDegree = Polynomial.X ^ N := by
    rw [show Q = ∑ i ∈ q.support,
        Polynomial.C ((q.coeff i).reflect N) * Polynomial.X ^ i from rfl]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single q.natDegree]
    · rw [hqm.coeff_natDegree]
      change (Polynomial.C ((1 : Polynomial F).reflect N) *
        (Polynomial.X : (Polynomial F)[X]) ^ q.natDegree).coeff q.natDegree =
          Polynomial.X ^ N
      rw [show (1 : Polynomial F).reflect N = Polynomial.X ^ N from
        Polynomial.reflect_one N]
      simp only [Polynomial.coeff_C_mul_X_pow]
      simp
    · intro i hi hine
      have hil : i < q.natDegree :=
        (Polynomial.le_natDegree_of_mem_supp i hi).lt_of_ne hine
      simp [Ne.symm hine]
    · intro hn
      exact (hn (Polynomial.mem_support_iff.mpr (by
        rw [hqm.coeff_natDegree]
        exact one_ne_zero))).elim
  have hQnd : Q.natDegree = q.natDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hQdeg
    rw [hQcoeff]
    exact pow_ne_zero N Polynomial.X_ne_zero
  have hQlead : Q.leadingCoeff = Polynomial.X ^ N := by
    rw [Polynomial.leadingCoeff, hQnd, hQcoeff]
  have hint := (algebraMap F[X] K).isIntegralElem_leadingCoeff_mul Q z hQroot
  rw [hQlead, map_pow, hXmap] at hint
  exact ⟨N, hint⟩

/-- 负次数 Laurent 单项式 `X^{-k}`，这里用 `X⁻¹` 的幂表示。 -/
noncomputable def twoChartXInvPow (k : ℕ) : K :=
  functionFieldXInv F K ^ k

/-- `X^{-k}=Y^k` 属于无穷远多项式环 `F[Y]` 的像，因而属于 `B∞`。 -/
theorem twoChartXInvPow_mem_BInf (k : ℕ) :
    twoChartXInvPow F K k ∈ twoChartBInf F K := by
  let g : ↥(infinityPolynomials F K) := infinityChartX F K ^ k
  have hg : algebraMap ↥(infinityPolynomials F K) K g = twoChartXInvPow F K k := by
    rw [twoChartXInvPow]
    change (infinityPolynomials F K).val (infinityChartX F K ^ k) = _
    rw [map_pow]
    congr 1
    rw [show infinityChartX F K = infinityPolynomialsAlgEquiv F K Polynomial.X from rfl]
    exact (twoChart_infinityPolynomialsAlgEquiv_apply_coe F K Polynomial.X).trans
      (Polynomial.aeval_X (functionFieldXInv F K))
  rw [← hg]
  exact (mem_twoChartBInf F K).mpr (isIntegral_algebraMap
    (R := ↥(infinityPolynomials F K)) (A := K))

/-- 每个负次数 Laurent 单项式都属于公共环 `B01`。 -/
theorem twoChartXInvPow_mem_B01 (k : ℕ) :
    twoChartXInvPow F K k ∈ twoChartB01 F K := by
  refine ⟨k, ?_⟩
  rw [twoChartXInvPow, ← mul_pow, functionFieldXInv,
    mul_inv_cancel₀ (functionFieldX_ne_zero F K), one_pow]
  exact one_mem _

/-- `B∞ ⊆ B0[1/X]`。 -/
theorem twoChartBInf_le_B01 : twoChartBInf F K ≤ twoChartB01 F K := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_pow_mul_isIntegral_FX_of_isIntegral_FY F K
    ((mem_twoChartBInf F K).mp hz)
  exact ⟨n, (mem_twoChartB0 F K).mpr hn⟩

/-! ## `B0` 元素在无穷远图表的极点阶数 -/

/-- 在 `K` 中 `X * Y = 1`。 -/
theorem twoChart_functionFieldX_mul_inv :
    functionFieldX F K * functionFieldXInv F K = 1 :=
  mul_inv_cancel₀ (functionFieldX_ne_zero F K)

/-- `X⁻¹` 的幂就是 `Y` 的幂。 -/
theorem twoChart_functionFieldXInv_pow_eq_inv (n : ℕ) :
    functionFieldXInv F K ^ n = (functionFieldX F K ^ n)⁻¹ := by
  rw [functionFieldXInv, inv_pow]

/-- `X^n * Y^n = 1`。 -/
theorem twoChart_functionFieldX_pow_mul_XInv_pow (n : ℕ) :
    functionFieldX F K ^ n * functionFieldXInv F K ^ n = 1 := by
  rw [← mul_pow, twoChart_functionFieldX_mul_inv, one_pow]

/-- `Y^n * X^n = 1`。 -/
theorem twoChart_functionFieldXInv_pow_mul_X_pow (n : ℕ) :
    functionFieldXInv F K ^ n * functionFieldX F K ^ n = 1 := by
  rw [mul_comm, twoChart_functionFieldX_pow_mul_XInv_pow F K n]

/-- 固定 `b` 与极点界 `N` 时，可能贡献非零 H1 类的低次项
`Y^k * b`，`k < N`。 -/
noncomputable def twoChartLowPowers (b : K) (N : ℕ) : Finset K := by
  classical
  exact (Finset.range N).image fun k => functionFieldXInv F K ^ k * b

/-- 若 `b ∈ B0`，则存在统一的 `N`，使 `Y^N * b ∈ B∞`。

这里 `N` 可取 `b` 的某个 `F[X]`-首一整方程所有系数次数的最大值。注意不能对
`B0` 的所有元素取同一个 `N`：例如 `X^m` 的极点阶数随 `m` 增长。 -/
theorem exists_pow_functionFieldXInv_mul_mem_BInf_of_mem_B0 {b : K}
    (hb : b ∈ twoChartB0 F K) :
    ∃ N : ℕ, functionFieldXInv F K ^ N * b ∈ twoChartBInf F K := by
  classical
  obtain ⟨p, hpm, hp0⟩ := (mem_twoChartB0 F K).mp hb
  let d : ℕ := p.natDegree
  let N : ℕ := p.support.sup fun i => (p.coeff i).natDegree
  have hN : ∀ i : ℕ, (p.coeff i).natDegree ≤ N := by
    intro i
    by_cases hi : i ∈ p.support
    · exact Finset.le_sup (f := fun j => (p.coeff j).natDegree) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      simp
  let A := infinityPolynomials F K
  let e : Polynomial F ≃ₐ[F] A := infinityPolynomialsAlgEquiv F K
  let M : ℕ → ℕ := fun i => N * (d - i)
  let q : A[X] :=
    ∑ i ∈ p.support, Polynomial.C (e ((p.coeff i).reflect (M i))) * Polynomial.X ^ i
  have hcoeff_mul_X : ∀ i : ℕ,
      algebraMap A K (e ((p.coeff i).reflect (M i))) * functionFieldX F K ^ M i =
        algebraMap F[X] K (p.coeff i) := by
    intro i
    have hdeg : (p.coeff i).natDegree ≤ M i := by
      by_cases hid : i = d
      · subst i
        rw [show p.coeff d = 1 by simpa [d] using hpm.coeff_natDegree]
        simp [M]
      · by_cases hi : i ∈ p.support
        · have hidlt : i < d :=
            (Polynomial.le_natDegree_of_mem_supp i hi).lt_of_ne hid
          have hdi : 0 < d - i := Nat.sub_pos_of_lt hidlt
          have hfactor : N ≤ M i := by
            simpa [M, Nat.mul_comm] using Nat.le_mul_of_pos_left N hdi
          exact (hN i).trans hfactor
        · rw [Finsupp.notMem_support_iff.mp hi]
          simp
    letI : Invertible (functionFieldX F K) :=
      invertibleOfNonzero (functionFieldX_ne_zero F K)
    have hinv : ⅟(functionFieldX F K) = functionFieldXInv F K := by
      rw [invOf_eq_inv]
      rfl
    have hr := Polynomial.eval₂_reflect_mul_pow (algebraMap F K)
      (functionFieldX F K) (M i) (p.coeff i) hdeg
    rw [hinv, eval₂_functionFieldX F K (p.coeff i)] at hr
    change (e ((p.coeff i).reflect (M i)) : K) * functionFieldX F K ^ M i = _
    rw [show e = infinityPolynomialsAlgEquiv F K from rfl,
      twoChart_infinityPolynomialsAlgEquiv_apply_coe F K]
    exact hr
  have hMN : ∀ i ∈ p.support, N * i + M i = N * d := by
    intro i hi
    have hid : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
    rw [show M i = N * (d - i) from rfl, ← Nat.mul_add,
      Nat.add_comm i (d - i), Nat.sub_add_cancel hid]
  have hXYpow : ∀ m : ℕ, functionFieldX F K ^ m * functionFieldXInv F K ^ m = 1 := by
    intro m
    rw [← mul_pow, twoChart_functionFieldX_mul_inv, one_pow]
  have hC : ∀ i : ℕ,
      algebraMap A K (e ((p.coeff i).reflect (M i))) =
        algebraMap F[X] K (p.coeff i) * functionFieldXInv F K ^ M i := by
    intro i
    calc
      algebraMap A K (e ((p.coeff i).reflect (M i))) =
          algebraMap A K (e ((p.coeff i).reflect (M i))) *
            (functionFieldX F K ^ M i * functionFieldXInv F K ^ M i) := by
        rw [hXYpow, mul_one]
      _ = (algebraMap A K (e ((p.coeff i).reflect (M i))) *
            functionFieldX F K ^ M i) * functionFieldXInv F K ^ M i := by ring
      _ = algebraMap F[X] K (p.coeff i) * functionFieldXInv F K ^ M i := by
        rw [hcoeff_mul_X i]
  have hqroot : Polynomial.eval₂ (algebraMap A K) (functionFieldXInv F K ^ N * b) q = 0 := by
    have hsum : Polynomial.eval₂ (algebraMap A K) (functionFieldXInv F K ^ N * b) q =
        functionFieldXInv F K ^ (N * d) *
          Polynomial.eval₂ (algebraMap F[X] K) b p := by
      rw [show q = ∑ i ∈ p.support,
          Polynomial.C (e ((p.coeff i).reflect (M i))) * Polynomial.X ^ i from rfl]
      rw [Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      calc
        ∑ i ∈ p.support,
            algebraMap A K (e ((p.coeff i).reflect (M i))) *
              (functionFieldXInv F K ^ N * b) ^ i =
            ∑ i ∈ p.support, functionFieldXInv F K ^ (N * d) *
              (algebraMap F[X] K (p.coeff i) * b ^ i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_pow, ← pow_mul, hC i]
          have hpow : functionFieldXInv F K ^ (N * i) *
                functionFieldXInv F K ^ M i =
              functionFieldXInv F K ^ (N * d) := by
            rw [← pow_add, hMN i hi]
          calc
            algebraMap F[X] K (p.coeff i) * functionFieldXInv F K ^ M i *
                (functionFieldXInv F K ^ (N * i) * b ^ i) =
              (functionFieldXInv F K ^ (N * i) * functionFieldXInv F K ^ M i) *
                (algebraMap F[X] K (p.coeff i) * b ^ i) := by ring
            _ = functionFieldXInv F K ^ (N * d) *
                (algebraMap F[X] K (p.coeff i) * b ^ i) := by rw [hpow]
        _ = functionFieldXInv F K ^ (N * d) *
            Polynomial.eval₂ (algebraMap F[X] K) b p := by
          rw [← Finset.mul_sum]
          congr 1
    rw [hsum, hp0, mul_zero]
  have hqdeg : q.natDegree ≤ d := by
    rw [show q = ∑ i ∈ p.support,
        Polynomial.C (e ((p.coeff i).reflect (M i))) * Polynomial.X ^ i from rfl]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ i).trans
      (Polynomial.le_natDegree_of_mem_supp i hi)
  have hd_support : d ∈ p.support := by
    rw [Polynomial.mem_support_iff, hpm.coeff_natDegree]
    exact one_ne_zero
  have hqcoeff : q.coeff d = 1 := by
    rw [show q = ∑ i ∈ p.support,
        Polynomial.C (e ((p.coeff i).reflect (M i))) * Polynomial.X ^ i from rfl]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · have hdcoeff : p.coeff d = 1 := by simpa [d] using hpm.coeff_natDegree
      rw [show M d = 0 by simp [M], hdcoeff, Polynomial.reflect_one, pow_zero, map_one]
      change (Polynomial.C (1 : A) * Polynomial.X ^ d).coeff d = 1
      simp
    · intro i hi hid
      simp [Ne.symm hid]
    · intro hd
      exact (hd hd_support).elim
  have hqm : q.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d hqdeg hqcoeff
  exact ⟨N, (mem_twoChartBInf F K).mpr ⟨q, hqm, hqroot⟩⟩

/-- 两图之和 `B0 + B∞`，作为 `K` 的 `F`-子模。 -/
noncomputable def twoChartSum : Submodule F K :=
  (twoChartB0 F K).toSubmodule + (twoChartBInf F K).toSubmodule

theorem twoChartSum_le_B01 : twoChartSum F K ≤ (twoChartB01 F K).toSubmodule := by
  refine sup_le ?_ ?_
  · exact twoChartB0_le_B01 F K
  · exact twoChartBInf_le_B01 F K

/-- `B0` 中的 `b` 除以 `X^n` 后，必可写成 `B0`、`B∞` 与有限低次负幂项之和。

更精确地：若 `n < N`，则 `Y^n*b` 本身是低次生成元；若 `N ≤ n`，写成
`Y^(n-N)*(Y^N*b)` 后属于 `B∞`。 -/
theorem powXInv_mul_mem_sum_add_span_lowPowers {b : K} {N n : ℕ}
    (hN : functionFieldXInv F K ^ N * b ∈ twoChartBInf F K) :
    functionFieldXInv F K ^ n * b ∈
      twoChartSum F K ⊔ Submodule.span F (twoChartLowPowers F K b N) := by
  by_cases hn : n < N
  · exact Submodule.mem_sup_right (Submodule.subset_span (by
      classical
      exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
  · have hnN : N ≤ n := Nat.le_of_not_gt hn
    have hsplit : n = (n - N) + N := (Nat.sub_add_cancel hnN).symm
    have hmem : functionFieldXInv F K ^ n * b ∈ twoChartBInf F K := by
      rw [hsplit, pow_add, mul_assoc]
      exact (twoChartBInf F K).mul_mem
        (twoChartXInvPow_mem_BInf F K (n - N)) hN
    exact Submodule.mem_sup_left (Submodule.mem_sup_right hmem)

/-- 多项式系数与 `b∈B0` 相乘后，其 `X^n` 分母只产生有限个低次负幂类。 -/
theorem powXInv_mul_polynomial_mul_mem_sum_add_span_lowPowers
    {q : F[X]} {b : K} {N n : ℕ} (hb : b ∈ twoChartB0 F K)
    (hN : functionFieldXInv F K ^ N * b ∈ twoChartBInf F K) :
    functionFieldXInv F K ^ n * (algebraMap F[X] K q * b) ∈
      twoChartSum F K ⊔ Submodule.span F (twoChartLowPowers F K b N) := by
  haveI := twoChart_f_polynomial_k_tower F K
  rw [q.as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ ?_
  intro i hi
  have hmap : algebraMap F[X] K (Polynomial.C (q.coeff i) * Polynomial.X ^ i) =
      algebraMap F K (q.coeff i) * functionFieldX F K ^ i := by
    rw [map_mul, map_pow, twoChart_algebraMap_X]
    congr 1
    exact (IsScalarTower.algebraMap_apply F F[X] K (q.coeff i)).symm
  rw [hmap]
  by_cases hin : i ≤ n
  · have hnsplit : n = (n - i) + i := (Nat.sub_add_cancel hin).symm
    have hterm : functionFieldXInv F K ^ (n - i) * b ∈
        twoChartSum F K ⊔ Submodule.span F (twoChartLowPowers F K b N) :=
      powXInv_mul_mem_sum_add_span_lowPowers F K hN
    have heq : functionFieldXInv F K ^ n *
          (algebraMap F K (q.coeff i) * functionFieldX F K ^ i * b) =
        q.coeff i • (functionFieldXInv F K ^ (n - i) * b) := by
      have hYn : functionFieldXInv F K ^ n =
          functionFieldXInv F K ^ (n - i) * functionFieldXInv F K ^ i := by
        rw [← pow_add]
        exact congrArg _ (Nat.sub_add_cancel hin).symm
      rw [hYn, Algebra.smul_def]
      calc
        functionFieldXInv F K ^ (n - i) * functionFieldXInv F K ^ i *
            (algebraMap F K (q.coeff i) * functionFieldX F K ^ i * b) =
          algebraMap F K (q.coeff i) *
            (functionFieldXInv F K ^ (n - i) * b) *
              (functionFieldXInv F K ^ i * functionFieldX F K ^ i) := by ring
        _ = algebraMap F K (q.coeff i) *
            (functionFieldXInv F K ^ (n - i) * b) := by
          rw [twoChart_functionFieldXInv_pow_mul_X_pow]
          ring
    rw [heq]
    exact Submodule.smul_mem _ _ hterm
  · have hni : n < i := Nat.lt_of_not_ge hin
    have hisplit : i = (i - n) + n := (Nat.sub_add_cancel (Nat.le_of_lt hni)).symm
    have hb0 : functionFieldX F K ^ (i - n) * b ∈ twoChartB0 F K :=
      (twoChartB0 F K).mul_mem
        (functionFieldX_pow_mem_twoChartB0 F K (i - n)) hb
    have hterm : functionFieldX F K ^ (i - n) * b ∈
        twoChartSum F K ⊔ Submodule.span F (twoChartLowPowers F K b N) :=
      Submodule.mem_sup_left (Submodule.mem_sup_left hb0)
    have heq : functionFieldXInv F K ^ n *
          (algebraMap F K (q.coeff i) * functionFieldX F K ^ i * b) =
        q.coeff i • (functionFieldX F K ^ (i - n) * b) := by
      have hXi : functionFieldX F K ^ i =
          functionFieldX F K ^ (i - n) * functionFieldX F K ^ n := by
        rw [← pow_add]
        exact congrArg _ (Nat.sub_add_cancel (Nat.le_of_lt hni)).symm
      rw [hXi, Algebra.smul_def]
      calc
        functionFieldXInv F K ^ n *
            (algebraMap F K (q.coeff i) *
              (functionFieldX F K ^ (i - n) * functionFieldX F K ^ n) * b) =
          algebraMap F K (q.coeff i) * (functionFieldX F K ^ (i - n) * b) *
            (functionFieldX F K ^ n * functionFieldXInv F K ^ n) := by ring
        _ = algebraMap F K (q.coeff i) *
            (functionFieldX F K ^ (i - n) * b) := by
          rw [twoChart_functionFieldX_pow_mul_XInv_pow]
          ring
    rw [heq]
    exact Submodule.smul_mem _ _ hterm

/-- 对每个 `b ∈ B0` 选取一个极点界 `N_b`。 -/
noncomputable def twoChartPoleBound (b : ringOfIntegers F K) : ℕ :=
  Classical.choose (exists_pow_functionFieldXInv_mul_mem_BInf_of_mem_B0 F K b.2)

theorem twoChartPoleBound_spec (b : ringOfIntegers F K) :
    functionFieldXInv F K ^ twoChartPoleBound F K b * (b : K) ∈
      twoChartBInf F K :=
  Classical.choose_spec (exists_pow_functionFieldXInv_mul_mem_BInf_of_mem_B0 F K b.2)

/-- 由有限个整数环生成元的低次负幂组成的有限集。 -/
noncomputable def twoChartH1Generators (s : Finset (ringOfIntegers F K)) : Finset K := by
  classical
  exact s.biUnion fun b => twoChartLowPowers F K (b : K) (twoChartPoleBound F K b)

theorem twoChartLowPowers_subset_B01 (b : ringOfIntegers F K) (N : ℕ) :
    (twoChartLowPowers F K (b : K) N : Set K) ⊆
      (twoChartB01 F K : Set K) := by
  intro x hx
  classical
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨k, ?_⟩
  rw [← mul_assoc, twoChart_functionFieldX_pow_mul_XInv_pow F K k, one_mul]
  exact b.2

theorem twoChartH1Generators_subset_B01 (s : Finset (ringOfIntegers F K)) :
    (twoChartH1Generators F K s : Set K) ⊆ (twoChartB01 F K : Set K) := by
  intro x hx
  classical
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
  exact twoChartLowPowers_subset_B01 F K b _ hxb

/-- `H0 = B0 ∩ B∞`。 -/
noncomputable def twoChartH0 : Submodule F K :=
  (twoChartB0 F K).toSubmodule ⊓ (twoChartBInf F K).toSubmodule

/-- `H1 = B01/(B0+B∞)`，其中分母取其在 `B01` 中的 comap。 -/
noncomputable abbrev twoChartH1 : Type _ :=
  (twoChartB01 F K).toSubmodule ⧸
    ((twoChartSum F K).submoduleOf (twoChartB01 F K).toSubmodule)

section Finite

/-- 整数环在 `F[X]` 上有限，这是一般函数域的标准有限性定理。 -/
theorem twoChart_ringOfIntegers_moduleFinite :
    Module.Finite F[X] (ringOfIntegers F K) :=
  IsIntegralClosure.finite F[X] F⟮X⟯ K (ringOfIntegers F K)

/-- 任意 `z ∈ B01` 都属于 `B0+B∞` 与有限低次项生成的 F-子模之和。 -/
theorem twoChartB01_le_sum_sup_span_generators
    (s : Finset (ringOfIntegers F K))
    (hs : Submodule.span F[X] (s : Set (ringOfIntegers F K)) = ⊤) :
    (twoChartB01 F K).toSubmodule ≤
      twoChartSum F K ⊔ Submodule.span F (twoChartH1Generators F K s : Set K) := by
  classical
  intro z hz
  obtain ⟨n, hn⟩ := (mem_twoChartB01_iff F K).mp hz
  have hn0 : IsIntegral F[X] (functionFieldX F K ^ n * z) :=
    (mem_twoChartB0 F K).mp hn
  let b : ringOfIntegers F K := ⟨functionFieldX F K ^ n * z, hn0⟩
  have hb_span : b ∈ Submodule.span F[X] (s : Set (ringOfIntegers F K)) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c, hcsub, hcsum⟩ := Submodule.mem_span_finset.mp (show
      b ∈ Submodule.span F[X] (↑s : Set (ringOfIntegers F K)) from hb_span)
  have hbK : (b : K) = ∑ x ∈ s, algebraMap F[X] K (c x) * (x : K) := by
    have h := congrArg (algebraMap (ringOfIntegers F K) K) hcsum
    rw [map_sum] at h
    refine h.symm.trans ?_
    apply Finset.sum_congr rfl
    intro x hx
    rw [Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    rfl
  have hbdef : (b : K) = functionFieldX F K ^ n * z := rfl
  have hz_eq : z = functionFieldXInv F K ^ n * (b : K) := by
    have hXn : functionFieldX F K ^ n ≠ 0 :=
      pow_ne_zero n (functionFieldX_ne_zero F K)
    rw [hbdef, twoChart_functionFieldXInv_pow_eq_inv]
    field_simp [hXn]
  rw [hz_eq, hbK, Finset.mul_sum]
  refine Submodule.sum_mem _ ?_
  intro x hx
  have hdecomp := powXInv_mul_polynomial_mul_mem_sum_add_span_lowPowers F K
    x.2 (twoChartPoleBound_spec F K x) (q := c x) (n := n)
  have hmono : Submodule.span F (twoChartLowPowers F K (x : K)
      (twoChartPoleBound F K x) : Set K) ≤
      Submodule.span F (twoChartH1Generators F K s : Set K) := by
    apply Submodule.span_mono
    intro y hy
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_coe.mp hy⟩)
  exact sup_le_sup_left hmono (twoChartSum F K) hdecomp

/-- 有限生成元的商模像张成整个 `H1`。 -/
theorem twoChartH1_span_image_generators
    (s : Finset (ringOfIntegers F K))
    (hs : Submodule.span F[X] (s : Set (ringOfIntegers F K)) = ⊤) :
    ∃ G : Finset (twoChartB01 F K).toSubmodule,
      Submodule.map (twoChartB01 F K).toSubmodule.subtype
          (Submodule.span F (G : Set (twoChartB01 F K))) =
        Submodule.span F (twoChartH1Generators F K s : Set K) ∧
      G.card ≤ (twoChartH1Generators F K s).card ∧
      (⊤ : Submodule F (twoChartH1 F K)) =
        Submodule.span F (((twoChartSum F K).submoduleOf
          (twoChartB01 F K).toSubmodule).mkQ '' (G : Set _)) := by
  classical
  let D : Submodule F (twoChartB01 F K).toSubmodule :=
    (twoChartSum F K).submoduleOf (twoChartB01 F K).toSubmodule
  let G : Finset (twoChartB01 F K).toSubmodule :=
    (twoChartH1Generators F K s).attach.image fun x =>
      ⟨x.1, twoChartH1Generators_subset_B01 F K s x.2⟩
  have hGval : ∀ z : (twoChartB01 F K).toSubmodule, z ∈ G →
      (z : K) ∈ twoChartH1Generators F K s := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact x.2
  have hspanG : Submodule.map (twoChartB01 F K).toSubmodule.subtype
      (Submodule.span F (G : Set (twoChartB01 F K))) =
      Submodule.span F (twoChartH1Generators F K s : Set K) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hGval w hw
    · intro hz
      let z0 : (twoChartB01 F K).toSubmodule :=
        ⟨z, twoChartH1Generators_subset_B01 F K s hz⟩
      have hzG : z0 ∈ G := by
        refine Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, ?_⟩
        rfl
      exact ⟨z0, hzG, rfl⟩
  have hcover : (⊤ : Submodule F (twoChartB01 F K).toSubmodule) ≤
      D ⊔ Submodule.span F (G : Set (twoChartB01 F K)) := by
    intro z _
    have hzK : (z : K) ∈ twoChartSum F K ⊔
        Submodule.span F (twoChartH1Generators F K s : Set K) :=
      twoChartB01_le_sum_sup_span_generators F K s hs z.2
    rw [Submodule.mem_sup] at hzK
    obtain ⟨u, hu, v, hv, huv⟩ := hzK
    have hu01 : u ∈ twoChartB01 F K := twoChartSum_le_B01 F K hu
    have hspanB01 : Submodule.span F (twoChartH1Generators F K s : Set K) ≤
        (twoChartB01 F K).toSubmodule := by
      rw [Submodule.span_le]
      intro w hw
      exact twoChartH1Generators_subset_B01 F K s hw
    have hv01 : v ∈ twoChartB01 F K := hspanB01 hv
    have hz_decomp : z = (⟨u, hu01⟩ + ⟨v, hv01⟩ :
        (twoChartB01 F K).toSubmodule) := by
      apply Subtype.ext
      exact huv.symm
    rw [hz_decomp]
    exact Submodule.add_mem_sup hu (by
      have hv' : (⟨v, hv01⟩ : (twoChartB01 F K).toSubmodule) ∈
          Submodule.span F (G : Set (twoChartB01 F K)) := by
        have hmapv : v ∈ Submodule.map (twoChartB01 F K).toSubmodule.subtype
            (Submodule.span F (G : Set (twoChartB01 F K))) := by
          rw [hspanG]
          exact hv
        obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hmapv
        convert hw using 1
        exact Subtype.ext hwv.symm
      exact hv')
  let π : (twoChartB01 F K).toSubmodule →ₗ[F] twoChartH1 F K := D.mkQ
  have hπsurj : Function.Surjective π := D.mkQ_surjective
  have hmap_span : Submodule.map π (Submodule.span F (G : Set _)) =
      Submodule.span F (π '' (G : Set _)) := Submodule.map_span π _
  have htop : (⊤ : Submodule F (twoChartH1 F K)) =
      Submodule.span F (π '' (G : Set _)) := by
    rw [← LinearMap.range_eq_top.mpr hπsurj, ← Submodule.map_top]
    rw [show (⊤ : Submodule F (twoChartB01 F K).toSubmodule) =
        D ⊔ Submodule.span F (G : Set _) from (top_le_iff.mp hcover).symm]
    rw [Submodule.map_sup, hmap_span]
    have hD : Submodule.map π D = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact Submodule.Quotient.mk_eq_zero D |>.mpr hx
    rw [hD, bot_sup_eq]
  have hGcard : G.card ≤ (twoChartH1Generators F K s).card := by
    dsimp [G]
    exact Finset.card_image_le.trans (by simp)
  exact ⟨G, hspanG, hGcard, htop⟩

/-- 一般函数域上两图 Čech 模型的 `H1` 是有限维 F-向量空间。 -/
theorem twoChartH1_moduleFinite : Module.Finite F (twoChartH1 F K) := by
  classical
  haveI hfin := twoChart_ringOfIntegers_moduleFinite F K
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F[X]) (M := ringOfIntegers F K)
  obtain ⟨G, -, -, htop⟩ := twoChartH1_span_image_generators F K s hs
  have hfg : (⊤ : Submodule F (twoChartH1 F K)).FG := by
    rw [htop]
    exact ⟨G.image (((twoChartSum F K).submoduleOf
      (twoChartB01 F K).toSubmodule).mkQ), by rw [← Finset.coe_image]⟩
  exact Module.Finite.of_fg_top hfg

/-- 一般函数域上 `H¹` 的有限维向量空间实例。 -/
noncomputable instance twoChartH1FiniteDimensional :
    FiniteDimensional F (twoChartH1 F K) :=
  Module.Finite.of_fg_top (twoChartH1_moduleFinite F K).fg_top

end Finite

/-- 两图 Čech 模型的 Euler 特征 `finrank H0 - finrank H1`。 -/
noncomputable def twoChartChi : ℤ :=
  (Module.finrank F (twoChartH0 F K) : ℤ) -
    (Module.finrank F (twoChartH1 F K) : ℤ)

/-- 算术 genus `1 - χ`。不把它等同于 `finrank H1`，除非另证 `H0 = F`。 -/
noncomputable def twoChartArithmeticGenus : ℤ :=
  1 - twoChartChi F K

/-- 若 `H0` 是一维常数空间，则算术 genus 等于 `finrank H1`。 -/
theorem twoChartArithmeticGenus_eq_finrank_H1
    (h0 : Module.finrank F (twoChartH0 F K) = 1) :
    twoChartArithmeticGenus F K = (Module.finrank F (twoChartH1 F K) : ℤ) := by
  unfold twoChartArithmeticGenus twoChartChi
  rw [h0]
  ring

/-! ## 具体模型：`K = RatFunc F` -/

section RatFunc

variable (F : Type*) [Field F]

/-- 在有理函数域中，`B0` 恰为 `F[X]` 的像。 -/
theorem mem_twoChartB0_ratFunc {z : RatFunc F} :
    z ∈ twoChartB0 F (RatFunc F) ↔
      ∃ f : Polynomial F, algebraMap F[X] (RatFunc F) f = z := by
  constructor
  · intro hz
    exact IsIntegralClosure.isIntegral_iff.mp ((mem_twoChartB0 F _).mp hz)
  · rintro ⟨f, rfl⟩
    exact (mem_twoChartB0 F _).mpr (isIntegral_algebraMap (R := F[X]) (A := RatFunc F))

/-- 在有理函数域中，`B∞` 恰为 `F[Y]` 的像。 -/
theorem mem_twoChartBInf_ratFunc {z : RatFunc F} :
    z ∈ twoChartBInf F (RatFunc F) ↔
      ∃ g : ↥(infinityPolynomials F (RatFunc F)),
        algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) g = z := by
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff
      (A := InfinityIntegers F (RatFunc F)) (R := ↥(infinityPolynomials F (RatFunc F)))
      (B := RatFunc F)).mp ((mem_twoChartBInf F _).mp hz)
    obtain ⟨g, hg⟩ := infinityIntegers_algebraMap_surjective F b
    refine ⟨g, ?_⟩
    calc
      algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) g =
          algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F)
            (algebraMap ↥(infinityPolynomials F (RatFunc F))
              (InfinityIntegers F (RatFunc F)) g) :=
        (IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F))
          (InfinityIntegers F (RatFunc F)) (RatFunc F) g).symm
      _ = z := by rw [hg, hb]
  · rintro ⟨g, rfl⟩
    exact (mem_twoChartBInf F _).mpr
      (isIntegral_algebraMap (R := ↥(infinityPolynomials F (RatFunc F))) (A := RatFunc F))

/-- `RatFunc` 的 `H0` 中每个元素都是常数。 -/
theorem eq_algebraMap_F_of_mem_twoChartH0_ratFunc {z : RatFunc F}
    (hz : z ∈ twoChartH0 F (RatFunc F)) :
    ∃ a : F, algebraMap F (RatFunc F) a = z := by
  obtain ⟨hz0, hzInf⟩ := Submodule.mem_inf.mp hz
  obtain ⟨f, hf_eq⟩ := (mem_twoChartB0_ratFunc F).mp hz0
  by_cases hf : f = 0
  · exact ⟨0, by rw [← hf_eq, hf]; simp⟩
  have hfK : algebraMap F[X] (RatFunc F) f ≠ 0 := RatFunc.algebraMap_ne_zero hf
  have hzK : z ≠ 0 := by rw [← hf_eq]; exact hfK
  have hnonneg : (0 : ℤ) ≤ infinityOrder F (RatFunc F) (infinityPlace F) z := by
    obtain ⟨g, hg⟩ := (mem_twoChartBInf_ratFunc F).mp hzInf
    have hg0 : g ≠ 0 := by
      intro h
      apply hzK
      rw [← hg, h, map_zero]
    let b : InfinityIntegers F (RatFunc F) :=
      algebraMap ↥(infinityPolynomials F (RatFunc F))
        (InfinityIntegers F (RatFunc F)) g
    have hb0 : b ≠ 0 := by
      intro h
      apply hg0
      apply infinityIntegers_algebraMap_injective F
      rw [map_zero]
      exact h
    have hbK : algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F) b ≠ 0 :=
      (IsFractionRing.injective (InfinityIntegers F (RatFunc F)) (RatFunc F)).ne hb0
    have hz_eq : z = algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F) b := by
      rw [← hg]
      exact (IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F))
        (InfinityIntegers F (RatFunc F)) (RatFunc F) g).symm
    rw [hz_eq, infinityOrder_algebraMap_eq_multiplicity F (RatFunc F)
      (infinityPlace F) hb0]
    exact Nat.cast_nonneg _
  rw [← hf_eq, infinityOrder_infinityPlace_polynomial F hf] at hnonneg
  have hdeg : f.natDegree = 0 := by omega
  have hfC : ∃ a : F, f = Polynomial.C a := by
    exact ⟨f.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  obtain ⟨a, ha⟩ := hfC
  refine ⟨a, ?_⟩
  calc
    algebraMap F (RatFunc F) a = algebraMap F[X] (RatFunc F) f := by
      rw [ha]
      simp
    _ = z := hf_eq

/-- `H0 = F·1` 作为 `K` 的子模。 -/
theorem twoChartH0_eq_span_one_ratFunc :
    twoChartH0 F (RatFunc F) = Submodule.span F {(1 : RatFunc F)} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, ha⟩ := eq_algebraMap_F_of_mem_twoChartH0_ratFunc F hz
    rw [← ha]
    exact Submodule.mem_span_singleton.mpr ⟨a, by simp [Algebra.smul_def]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_inf.mpr
      ⟨(twoChartB0 F (RatFunc F)).one_mem, (twoChartBInf F (RatFunc F)).one_mem⟩

/-- `K=RatFunc F` 时 `finrank H0=1`。 -/
theorem twoChartH0_ratFunc_finrank :
    Module.finrank F (twoChartH0 F (RatFunc F)) = 1 := by
  rw [twoChartH0_eq_span_one_ratFunc]
  exact finrank_span_singleton (K := F) (V := RatFunc F) one_ne_zero

/-- 真余式 `r` 满足 `r/X^n` 是 `Y` 的多项式（`n>0`）。 -/
theorem div_pow_X_mem_twoChartBInf_ratFunc (f : Polynomial F) {n : ℕ} (hn : 0 < n) :
    (algebraMap F[X] (RatFunc F) (f %ₘ Polynomial.X ^ n)) /
        functionFieldX F (RatFunc F) ^ n ∈
      twoChartBInf F (RatFunc F) := by
  let r : Polynomial F := f %ₘ Polynomial.X ^ n
  have hrdeg : r.natDegree < n := by
    have h := Polynomial.natDegree_modByMonic_lt f (Polynomial.monic_X_pow n)
      (q := Polynomial.X ^ n) (by
        intro hOne
        have hdeg0 : (Polynomial.X ^ n : Polynomial F).natDegree = 0 := by
          rw [hOne]
          simp
        rw [Polynomial.natDegree_X_pow] at hdeg0
        omega)
    rw [Polynomial.natDegree_X_pow] at h
    exact h
  let g : Polynomial F := r.reflect n
  let y : ↥(infinityPolynomials F (RatFunc F)) := infinityPolynomialsAlgEquiv F _ g
  have hinv : (functionFieldX F (RatFunc F))⁻¹ = functionFieldXInv F (RatFunc F) := rfl
  apply (mem_twoChartBInf_ratFunc F).mpr
  refine ⟨y, ?_⟩
  have hXne : functionFieldX F (RatFunc F) ≠ 0 := functionFieldX_ne_zero F _
  have hXpow : functionFieldX F (RatFunc F) ^ n ≠ 0 := pow_ne_zero n hXne
  letI : Invertible (functionFieldX F (RatFunc F)) := invertibleOfNonzero hXne
  have hinvOf : ⅟(functionFieldX F (RatFunc F)) = functionFieldXInv F (RatFunc F) := by
    exact invOf_eq_inv (functionFieldX F (RatFunc F))
  have hrefl := Polynomial.eval₂_reflect_mul_pow (algebraMap F (RatFunc F))
    (functionFieldX F (RatFunc F)) n r (by omega)
  rw [hinvOf, eval₂_functionFieldX F (RatFunc F) r] at hrefl
  rw [eq_div_iff_mul_eq hXpow]
  rw [show y = infinityPolynomialsAlgEquiv F (RatFunc F) (r.reflect n) from rfl]
  change (infinityPolynomials F (RatFunc F)).val
    (infinityPolynomialsAlgEquiv F (RatFunc F) (r.reflect n)) * _ = _
  rw [show r = f %ₘ Polynomial.X ^ n from rfl]
  change ((infinityPolynomialsAlgEquiv F (RatFunc F)
    (reflect n (f %ₘ Polynomial.X ^ n)) : ↥(infinityPolynomials F (RatFunc F))) :
      RatFunc F) * _ = _
  rw [twoChart_infinityPolynomialsAlgEquiv_apply_coe F (RatFunc F)]
  exact hrefl

/-- `RatFunc` 中任意 `f/X^n` 可分成多项式与 `Y`-多项式两部分。 -/
theorem div_pow_X_mem_twoChartSum_ratFunc (f : Polynomial F) (n : ℕ) :
    algebraMap F[X] (RatFunc F) f / functionFieldX F (RatFunc F) ^ n ∈
      twoChartSum F (RatFunc F) := by
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero, div_one]
    exact Submodule.mem_sup_left ((mem_twoChartB0_ratFunc F).mpr ⟨f, rfl⟩)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let q : Polynomial F := f /ₘ Polynomial.X ^ n
  let r : Polynomial F := f %ₘ Polynomial.X ^ n
  have hdiv : r + Polynomial.X ^ n * q = f := Polynomial.modByMonic_add_div f _
  have hXpow : functionFieldX F (RatFunc F) ^ n ≠ 0 :=
    pow_ne_zero n (functionFieldX_ne_zero F _)
  have hmapX : algebraMap F[X] (RatFunc F) (Polynomial.X ^ n) =
      functionFieldX F (RatFunc F) ^ n := by
    rw [map_pow, twoChart_algebraMap_X]
  have hdecomp : algebraMap F[X] (RatFunc F) f / functionFieldX F (RatFunc F) ^ n =
      algebraMap F[X] (RatFunc F) q +
        algebraMap F[X] (RatFunc F) r / functionFieldX F (RatFunc F) ^ n := by
    rw [← hdiv]
    simp only [map_add, map_mul]
    rw [hmapX]
    field_simp [hXpow]
    ring
  rw [hdecomp]
  exact Submodule.add_mem_sup
    ((mem_twoChartB0_ratFunc F).mpr ⟨q, rfl⟩)
    (div_pow_X_mem_twoChartBInf_ratFunc F f hnpos)

/-- `RatFunc` 中公共环恰为分式 `f/X^n` 的集合。 -/
theorem mem_twoChartB01_ratFunc_iff {z : RatFunc F} :
    z ∈ twoChartB01 F (RatFunc F) ↔
      ∃ (f : Polynomial F) (n : ℕ),
        z = algebraMap F[X] (RatFunc F) f / functionFieldX F (RatFunc F) ^ n := by
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := (mem_twoChartB01_iff F (RatFunc F)).mp hz
    obtain ⟨f, hf⟩ := (mem_twoChartB0_ratFunc F).mp hn
    refine ⟨f, n, ?_⟩
    rw [hf]
    field_simp [pow_ne_zero n (functionFieldX_ne_zero F (RatFunc F))]
  · rintro ⟨f, n, rfl⟩
    refine ⟨n, ?_⟩
    have hXpow : functionFieldX F (RatFunc F) ^ n ≠ 0 :=
      pow_ne_zero n (functionFieldX_ne_zero F (RatFunc F))
    rw [mul_div_cancel₀ _ hXpow]
    exact (mem_twoChartB0_ratFunc F).mpr ⟨f, rfl⟩

/-- `B0+B∞` 在 `RatFunc` 的 `B01` 中为整个子模。 -/
theorem twoChartSum_submoduleOf_B01_ratFunc :
    (twoChartSum F (RatFunc F)).submoduleOf (twoChartB01 F (RatFunc F)).toSubmodule = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  apply Submodule.mem_comap.mpr
  obtain ⟨n, hn⟩ := z.2
  obtain ⟨f, hf⟩ := (mem_twoChartB0_ratFunc F).mp hn
  have hz : (z : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / functionFieldX F (RatFunc F) ^ n := by
    rw [hf]
    field_simp [pow_ne_zero n (functionFieldX_ne_zero F (RatFunc F))]
  change (z : RatFunc F) ∈ twoChartSum F (RatFunc F)
  rw [hz]
  exact div_pow_X_mem_twoChartSum_ratFunc F f n

/-- `K=RatFunc F` 时 `H1=0`（subsingleton）。 -/
instance twoChartH1RatFuncSubsingleton : Subsingleton (twoChartH1 F (RatFunc F)) := by
  unfold twoChartH1
  rw [twoChartSum_submoduleOf_B01_ratFunc]
  exact Submodule.Quotient.subsingleton_iff.mpr rfl

/-- `K=RatFunc F` 时 `finrank H1=0`。 -/
theorem twoChartH1_ratFunc_finrank :
    Module.finrank F (twoChartH1 F (RatFunc F)) = 0 :=
  Module.finrank_eq_zero_of_subsingleton (R := F) (M := twoChartH1 F (RatFunc F))

/-- `K=RatFunc F` 时 `χ=1`。 -/
theorem twoChartChi_ratFunc : twoChartChi F (RatFunc F) = 1 := by
  rw [twoChartChi, twoChartH0_ratFunc_finrank, twoChartH1_ratFunc_finrank]
  norm_num

/-- `K=RatFunc F` 时算术 genus 为零。 -/
theorem twoChartArithmeticGenus_ratFunc :
    twoChartArithmeticGenus F (RatFunc F) = 0 := by
  rw [twoChartArithmeticGenus, twoChartChi_ratFunc]
  norm_num

end RatFunc

end

end FormalDerivative
