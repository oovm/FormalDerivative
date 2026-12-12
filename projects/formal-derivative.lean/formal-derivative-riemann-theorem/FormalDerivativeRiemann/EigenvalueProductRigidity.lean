import FormalDerivativeRiemann.PowerSumRootBound
import FormalDerivativeRiemann.EvenCriticalLine
import FormalDerivativeRiemann.FunctionFieldZetaEulerRH

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 由整塔幂和上界与总乘积迫使全部逆根落在临界圆上

`norm_le_sqrt_of_powerSum_bound` 只给出逐个逆根的模长上界。对一条 `2g` 次的
曲线 L 多项式，函数方程（或首项系数的 Gauss 和计算）给出额外的总乘积等式

`‖∏_i α_i‖ = q^g`。

若 `‖α_i‖ ≤ √q` 对全部 `2g` 个逆根成立，则总乘积已经达到上界，不能有任何
一个根严格变小。本文件把这步“乘积刚性”与幂和增长界接成一条可直接用于
一般曲线的几何接口。谱使用 `Multiset ℂ`，因此代数重数完整保留。
-/

namespace FormalDerivativeRiemann

open scoped BigOperators Polynomial RatFunc

/-- 把有限带重数谱按某个列表顺序枚举为 `Fin s.toList.length → ℂ`。 -/
noncomputable def multisetSpectrumFun (s : Multiset ℂ) (i : Fin s.toList.length) : ℂ :=
  s.toList.get i

theorem multisetSpectrumFun_apply_mem (s : Multiset ℂ) (i : Fin s.toList.length) :
    multisetSpectrumFun s i ∈ s := by
  rw [← Multiset.mem_toList]
  exact List.get_mem _ _

theorem sum_pow_multisetSpectrumFun (s : Multiset ℂ) (r : ℕ) :
    ∑ i, multisetSpectrumFun s i ^ r = (s.map fun c => c ^ r).sum := by
  rw [← Multiset.sum_map_toList]
  exact Fin.sum_univ_fun_getElem s.toList (fun c => c ^ r)

theorem prod_multisetSpectrumFun (s : Multiset ℂ) :
    ∏ i, multisetSpectrumFun s i = s.prod := by
  calc
    ∏ i, multisetSpectrumFun s i = (s.toList.map id).prod :=
      Fin.prod_univ_fun_getElem s.toList id
    _ = s.toList.prod := by rw [List.map_id]
    _ = (s.toList : Multiset ℂ).prod := (Multiset.prod_coe _).symm
    _ = s.prod := by rw [Multiset.coe_toList]

/-- **幂和上界与总乘积推出全部逆根模长为 `√q`**。

`s.card = 2g`、`‖s.prod‖ = q^g` 是函数方程/首项系数侧的输入，
`hS` 是几何点数估计经幂和恒等式后的输入。 -/
theorem norm_eq_sqrt_of_powerSum_and_prod {s : Multiset ℂ} {q C : ℝ} {g : ℕ}
    (hq : 0 < q) (hC : 0 ≤ C) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = q ^ g)
    (hS : ∀ r : ℕ, 1 ≤ r →
      ‖(s.map fun c => c ^ r).sum‖ ≤ C * (Real.sqrt q) ^ r) :
    ∀ c ∈ s, ‖c‖ = Real.sqrt q := by
  classical
  by_cases hs : s = 0
  · subst s
    have hg : g = 0 := by simpa using hcard
    subst g
    intro c hc
    simp at hc
  · have hlen : 0 < s.toList.length := by
      rw [Multiset.length_toList]
      exact Multiset.card_pos.mpr hs
    haveI : Nonempty (Fin s.toList.length) := Fin.pos_iff_nonempty.mp hlen
    have hS' : ∀ r : ℕ, 1 ≤ r →
        ‖∑ i, multisetSpectrumFun s i ^ r‖ ≤ C * (Real.sqrt q) ^ r := by
      intro r hr
      rw [sum_pow_multisetSpectrumFun]
      exact hS r hr
    have hb : ∀ i, ‖multisetSpectrumFun s i‖ ≤ Real.sqrt q :=
      norm_le_sqrt_of_powerSum_bound hC hq.le hS'
    have hmem : ∀ c ∈ s, ‖c‖ ≤ Real.sqrt q := by
      intro c hc
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (by
        rwa [Multiset.mem_toList])
      have hcj : c = multisetSpectrumFun s i := by
        exact hi.symm
      rw [hcj]
      exact hb i
    have hsqrtpow : (Real.sqrt q) ^ s.card = q ^ g := by
      rw [hcard, pow_mul, Real.sq_sqrt hq.le]
    have hprod' : ‖s.prod‖ = (Real.sqrt q) ^ s.card := by
      rw [hprod, hsqrtpow]
    exact eq_of_multiset_prod_eq_pow_card (Real.sqrt_pos.mpr hq) hmem hprod'

namespace GeneralFunctionField

/-- 函数方程给出的最高次系数条件可直接替代总乘积条件。 -/
theorem prod_norm_eq_of_leadingCoeff_eulerNumeratorPoly
    {s : Multiset ℂ} {q : ℝ} {g : ℕ}
    (hzero : ∀ c ∈ s, c ≠ 0)
    (hlc : ‖(eulerNumeratorPoly s).leadingCoeff‖ = q ^ g) :
    ‖s.prod‖ = q ^ g := by
  rwa [norm_leadingCoeff_eulerNumeratorPoly s hzero] at hlc

/-- 系数配对只写到中点：后半边由同一等式反读，避免自然数减法截断负指数。 -/
theorem leadingCoeff_eq_pow_of_coeff_symm
    {P : Polynomial ℂ} {q : ℝ} {g : ℕ}
    (hdeg : P.natDegree = 2 * g) (h0 : P.coeff 0 = 1)
    (hsym : ∀ i ≤ g,
      P.coeff (2 * g - i) = (q : ℂ) ^ (g - i) * P.coeff i) :
    P.leadingCoeff = (q : ℂ) ^ g := by
  rw [Polynomial.leadingCoeff, hdeg]
  have h := hsym 0 (Nat.zero_le _)
  simpa [h0] using h

/-- 函数方程的系数对称形式给出总乘积模长 `q^g`。 -/
theorem prod_norm_eq_of_coeff_symm
    {s : Multiset ℂ} {q : ℝ} {g : ℕ} (hq : 0 ≤ q)
    (hzero : ∀ c ∈ s, c ≠ 0)
    (hdeg : (eulerNumeratorPoly s).natDegree = 2 * g)
    (h0 : (eulerNumeratorPoly s).coeff 0 = 1)
    (hsym : ∀ i ≤ g,
      (eulerNumeratorPoly s).coeff (2 * g - i) =
        (q : ℂ) ^ (g - i) * (eulerNumeratorPoly s).coeff i) :
    ‖s.prod‖ = q ^ g := by
  have hlc : (eulerNumeratorPoly s).leadingCoeff = (q : ℂ) ^ g :=
    leadingCoeff_eq_pow_of_coeff_symm hdeg h0 hsym
  have hnorm : ‖(eulerNumeratorPoly s).leadingCoeff‖ = q ^ g := by
    rw [hlc, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  exact prod_norm_eq_of_leadingCoeff_eulerNumeratorPoly hzero hnorm

/-- 正亏格回归：F₉ 上重复的逆根 −3，两个因子均参与对称式和总乘积。 -/
theorem double_neg_three_functionalEquation :
    let s := (-3 : ℂ) ::ₘ {-3}
    let P := eulerNumeratorPoly s
    (∀ i : ℕ, i ≤ 1 → P.coeff (2 * 1 - i) = (9 : ℂ) ^ (1 - i) * P.coeff i) ∧
      ‖s.prod‖ = (9 : ℝ) ^ 1 := by
  intro s P
  have hn : ∀ c ∈ s, c ≠ 0 := by
    intro c hc
    have : c = -3 := by simpa [s] using hc
    rw [this]
    norm_num
  have hd : P.natDegree = 2 * 1 := by
    rw [show P = eulerNumeratorPoly s from rfl, natDegree_eulerNumeratorPoly s hn]
    simp [s]
  have hs : ∀ i : ℕ, i ≤ 1 →
      P.coeff (2 * 1 - i) = ((9 : ℝ) : ℂ) ^ (1 - i) * P.coeff i := by
    intro i hi
    interval_cases i
    · have h0 : P.coeff 0 = 1 := coeff_zero_eulerNumeratorPoly s
      have hl : P.leadingCoeff = 9 := by
        rw [show P = eulerNumeratorPoly s from rfl, leadingCoeff_eulerNumeratorPoly s hn]
        norm_num [s]
      rw [Polynomial.leadingCoeff, hd] at hl
      simpa [h0] using hl
    · norm_num
  exact ⟨by simpa using hs, prod_norm_eq_of_coeff_symm (by norm_num : (0 : ℝ) ≤ 9) hn hd
    (coeff_zero_eulerNumeratorPoly s) hs⟩

/-- 逐层点数误差直接给出 Frobenius 幂和的复范数界。
`htrace` 中的负号来自 `N_r=q^r+1−Σα^r`。 -/
theorem norm_powerSum_le_of_pointCount_bound
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {A : ℝ}
    (htrace : ∀ r : ℕ, 1 ≤ r →
      eulerB F K r = (Fintype.card F : ℂ) ^ r + 1 - (s.map fun c => c ^ r).sum)
    (hbound : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r) :
    ∀ r : ℕ, 1 ≤ r →
      ‖(s.map fun c => c ^ r).sum‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r := by
  intro r hr
  have heq : (s.map fun c => c ^ r).sum =
      -(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1)) := by
    rw [htrace r hr]
    ring
  rw [heq, norm_neg]
  exact hbound r hr

/-- **从幂和与总乘积到 ζ 零点临界线**：非极点零点满足 `‖u‖²=q⁻¹`。 -/
theorem placeZetaFun_zero_normSq_of_powerSum_and_prod
    {s : Multiset ℂ} {q : ℝ} {C : ℝ} {g : ℕ} {u : ℂ}
    (hq : 0 < q) (hC : 0 ≤ C) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = q ^ g)
    (hS : ∀ r : ℕ, 1 ≤ r →
      ‖(s.map fun c => c ^ r).sum‖ ≤ C * (Real.sqrt q) ^ r)
    (hu : u ≠ 1) (huq : (q : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (q : ℂ) u = 0) :
    ‖u‖ ^ 2 = q⁻¹ :=
  placeZetaFun_zero_normSq hq
    (norm_eq_sqrt_of_powerSum_and_prod hq hC hcard hprod hS) hu huq hZ

/-- 临界线的复参数形式：`u=q^{-t}` 的非极点零点满足 `Re t=1/2`。 -/
theorem placeZetaFun_critical_line_of_powerSum_and_prod
    {s : Multiset ℂ} {q : ℝ} {C : ℝ} {g : ℕ} {u t : ℂ}
    (hq : 1 < q) (hC : 0 ≤ C) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = q ^ g)
    (hS : ∀ r : ℕ, 1 ≤ r →
      ‖(s.map fun c => c ^ r).sum‖ ≤ C * (Real.sqrt q) ^ r)
    (hu : u ≠ 1) (huq : (q : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (q : ℂ) u = 0) (hs : u = (q : ℂ) ^ (-t)) :
    t.re = 1 / 2 :=
  critical_line_of_root_normSq hq
    (placeZetaFun_zero_normSq_of_powerSum_and_prod (by linarith)
      hC hcard hprod hS hu huq hZ) hs

/-- **一般函数域 RH 的单点归约**。

几何侧只需提供：
1. `eulerB r=q^r+1−Σα^r` 的带重数 Frobenius 迹恒等式；
2. 对整座扩域塔一致的平方根点数误差；
3. 谱基数 `2g`；
4. 函数方程/首项系数给出的总乘积 `‖∏α‖=q^g`。

本定理不再直接假设任何 `‖α‖=√q`。它给出非极点零点的模长结论。 -/
theorem eulerZeta_zero_normSq_of_geometry
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {g : ℕ} {A : ℝ} {u : ℂ}
    (hA : 0 ≤ A) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g)
    (htrace : ∀ r : ℕ, 1 ≤ r →
      eulerB F K r = (Fintype.card F : ℂ) ^ r + 1 - (s.map fun c => c ^ r).sum)
    (hpoint : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r)
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hq : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  exact placeZetaFun_zero_normSq_of_powerSum_and_prod hq hA hcard hprod
    (norm_powerSum_le_of_pointCount_bound htrace hpoint) hu huq hZ

/-- 从 ζ 有理分子而非显式迹恒等式出发的零点模长归约。 -/
theorem eulerZeta_zero_normSq_of_zeta_closedForm
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {g : ℕ} {A : ℝ} {u : ℂ}
    (hA : 0 ≤ A) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ))
    (hpoint : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r)
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  exact eulerZeta_zero_normSq_of_geometry hA hcard hprod
    (eulerB_eq_eigen_of_placeZetaSer_eq_closedForm F K hZeta) hpoint hu huq hZ

/-- **由标准函数方程与整塔点数界直接得到零点模长**。

`hdeg` 和 `hsym` 是实际曲线 ζ 分子的次数与函数方程，`hZeta` 把 Euler ζ 与该分子
连接，`hpoint` 是几何点数估计。下文由此计算谱基数、迹和总乘积。 -/
theorem eulerZeta_zero_normSq_of_functionalEquation
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {g : ℕ} {A : ℝ} {u : ℂ}
    (hA : 0 ≤ A) (hzero : ∀ c ∈ s, c ≠ 0)
    (hdeg : (eulerNumeratorPoly s).natDegree = 2 * g)
    (hsym : ∀ i ≤ g,
      (eulerNumeratorPoly s).coeff (2 * g - i) =
        ((Fintype.card F : ℝ) : ℂ) ^ (g - i) *
          (eulerNumeratorPoly s).coeff i)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ))
    (hpoint : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r)
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hcard : s.card = 2 * g := by
    rw [← natDegree_eulerNumeratorPoly s hzero]
    exact hdeg
  have h0 : (eulerNumeratorPoly s).coeff 0 = 1 :=
    coeff_zero_eulerNumeratorPoly s
  have hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g :=
    prod_norm_eq_of_coeff_symm (by positivity) hzero hdeg h0 hsym
  exact eulerZeta_zero_normSq_of_zeta_closedForm hA hcard hprod hZeta hpoint hu huq hZ

/-- 上述定理的临界线参数形式。 -/
theorem eulerZeta_critical_line_of_functionalEquation
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {g : ℕ} {A : ℝ} {u t : ℂ}
    (hq : 1 < (Fintype.card F : ℝ))
    (hA : 0 ≤ A) (hzero : ∀ c ∈ s, c ≠ 0)
    (hdeg : (eulerNumeratorPoly s).natDegree = 2 * g)
    (hsym : ∀ i ≤ g,
      (eulerNumeratorPoly s).coeff (2 * g - i) =
        ((Fintype.card F : ℝ) : ℂ) ^ (g - i) *
          (eulerNumeratorPoly s).coeff i)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ))
    (hpoint : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r)
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-t)) :
    t.re = 1 / 2 := by
  have hcard : s.card = 2 * g := by
    rw [← natDegree_eulerNumeratorPoly s hzero]
    exact hdeg
  have h0 : (eulerNumeratorPoly s).coeff 0 = 1 :=
    coeff_zero_eulerNumeratorPoly s
  have hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g :=
    prod_norm_eq_of_coeff_symm (by positivity) hzero hdeg h0 hsym
  exact placeZetaFun_critical_line_of_powerSum_and_prod hq hA hcard hprod
    (norm_powerSum_le_of_pointCount_bound
      (eulerB_eq_eigen_of_placeZetaSer_eq_closedForm F K hZeta) hpoint) hu huq hZ hs

/-- 上述归约的临界线参数形式。 -/
theorem eulerZeta_critical_line_of_geometry
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {g : ℕ} {A : ℝ} {u t : ℂ}
    (hq : 1 < (Fintype.card F : ℝ))
    (hA : 0 ≤ A) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g)
    (htrace : ∀ r : ℕ, 1 ≤ r →
      eulerB F K r = (Fintype.card F : ℂ) ^ r + 1 - (s.map fun c => c ^ r).sum)
    (hpoint : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r)
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-t)) :
    t.re = 1 / 2 := by
  exact placeZetaFun_critical_line_of_powerSum_and_prod hq hA hcard hprod
    (norm_powerSum_le_of_pointCount_bound htrace hpoint) hu huq hZ hs

/-- 从 ζ 有理分子出发的临界线参数归约。 -/
theorem eulerZeta_critical_line_of_zeta_closedForm
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]
    {s : Multiset ℂ} {g : ℕ} {A : ℝ} {u t : ℂ}
    (hq : 1 < (Fintype.card F : ℝ))
    (hA : 0 ≤ A) (hcard : s.card = 2 * g)
    (hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ))
    (hpoint : ∀ r : ℕ, 1 ≤ r →
      ‖(eulerB F K r - ((Fintype.card F : ℂ) ^ r + 1))‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ r)
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-t)) :
    t.re = 1 / 2 := by
  exact eulerZeta_critical_line_of_geometry hq hA hcard hprod
    (eulerB_eq_eigen_of_placeZetaSer_eq_closedForm F K hZeta) hpoint hu huq hZ hs

end GeneralFunctionField

end FormalDerivativeRiemann
