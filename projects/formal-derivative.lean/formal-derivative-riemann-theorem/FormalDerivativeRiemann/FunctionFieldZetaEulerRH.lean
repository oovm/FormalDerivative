import FormalDerivativeRiemann.FunctionFieldZetaEulerClosedForm
import FormalDerivativeRiemann.BombieriTower

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般函数域 Euler ζ 的零点与临界线

本文件把 `placeZetaSer` 的闭式写成普通复函数

`Z(u) = ∏_{α ∈ s} (1 − α u) / ((1 − u)(1 − q u))`，

并证明：

* `Z(u) = 0`（`u` 非极点）当且仅当存在 `α ∈ s` 使 `α u = 1`；
* 若所有 `‖α‖ = √q`，则这类零点满足 `‖u‖² = q⁻¹`；
* 若再写 `u = q^{-t}`，则 `Re t = 1/2`。

这是把几何侧“Frobenius 特征值模长 `√q`”翻译成 Riemann 假设陈述的接口。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial PowerSeries Finset
open scoped BigOperators Polynomial

/-! ## Euler 分子的多项式形式 -/

/-- Euler 分子作为多项式：`L(X) = ∏_{α ∈ s} (1 − α X)`，保留谱的代数重数。 -/
noncomputable def eulerNumeratorPoly (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun c => 1 - Polynomial.C c * Polynomial.X).prod

/-- 多项式形式的系数提升即幂级数形式的 Euler 分子。 -/
theorem coe_eulerNumeratorPoly (s : Multiset ℂ) :
    ((eulerNumeratorPoly s : ℂ[X]) : ℂ⟦X⟧) = eulerNumerator s := by
  rw [eulerNumeratorPoly, eulerNumerator, ← Polynomial.coeToPowerSeries.ringHom_apply,
    map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro c _
  change ((1 - Polynomial.C c * Polynomial.X : ℂ[X]) : ℂ⟦X⟧) =
    1 - PowerSeries.C c * PowerSeries.X
  simp

/-- Euler 分子在 `u` 处的取值是各局部因子之积。 -/
theorem eval_eulerNumeratorPoly (s : Multiset ℂ) (u : ℂ) :
    (eulerNumeratorPoly s).eval u = (s.map fun c => 1 - c * u).prod := by
  simp [eulerNumeratorPoly, Polynomial.eval_multiset_prod, Multiset.map_map]

/-- 分子最高次项的系数等于 `∏(-α)`，保留所有重数。 -/
theorem leadingCoeff_eulerNumeratorPoly (s : Multiset ℂ)
    (hzero : ∀ c ∈ s, c ≠ 0) :
    (eulerNumeratorPoly s).leadingCoeff = (s.map (-·)).prod := by
  rw [eulerNumeratorPoly, Polynomial.leadingCoeff_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro c hc
  have hc0 := hzero c hc
  change (1 - Polynomial.C c * Polynomial.X : ℂ[X]).leadingCoeff = -c
  rw [show (1 - Polynomial.C c * Polynomial.X : ℂ[X]) =
      -(Polynomial.C c * Polynomial.X) + 1 by ring]
  rw [Polynomial.leadingCoeff_add_of_degree_lt']
  · rw [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_C_mul_X]
  · compute_degree!
    rw [Polynomial.degree_C hc0]
    exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 0)

/-- Euler 分子的常数项恒为 `1`。 -/
@[simp]
theorem coeff_zero_eulerNumeratorPoly (s : Multiset ℂ) :
    (eulerNumeratorPoly s).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_eulerNumeratorPoly]
  simp

/-- 分子次数等于带重数谱的基数（所有逆根非零）。 -/
theorem natDegree_eulerNumeratorPoly (s : Multiset ℂ)
    (hzero : ∀ c ∈ s, c ≠ 0) :
    (eulerNumeratorPoly s).natDegree = s.card := by
  rw [eulerNumeratorPoly, Polynomial.natDegree_multiset_prod]
  · rw [Multiset.map_map]
    have hdeg : ∀ c ∈ s, (1 - Polynomial.C c * Polynomial.X).natDegree = 1 := by
      intro c hc
      have hc0 := hzero c hc
      compute_degree!
    have hmap : Multiset.map (fun c => (1 - Polynomial.C c * Polynomial.X).natDegree) s =
        Multiset.map (fun _ => 1) s := Multiset.map_congr rfl hdeg
    change (Multiset.map (fun c => (1 - Polynomial.C c * Polynomial.X).natDegree) s).sum =
      s.card
    rw [hmap]
    simp
  · intro hzeroPoly
    rw [Multiset.mem_map] at hzeroPoly
    obtain ⟨c, hc, hc0⟩ := hzeroPoly
    have hcne := hzero c hc
    apply hcne
    have := congrArg (fun p : ℂ[X] => p.eval 0) hc0
    simpa using this

/-- 最高次系数的模长就是全部逆根乘积的模长。 -/
theorem norm_leadingCoeff_eulerNumeratorPoly (s : Multiset ℂ)
    (hzero : ∀ c ∈ s, c ≠ 0) :
    ‖(eulerNumeratorPoly s).leadingCoeff‖ = ‖s.prod‖ := by
  rw [leadingCoeff_eulerNumeratorPoly s hzero]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : a ≠ 0 := hzero a (Multiset.mem_cons_self a s)
      have hzero' : ∀ c ∈ s, c ≠ 0 := fun c hc =>
        hzero c (Multiset.mem_cons_of_mem hc)
      simp [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih hzero']

/-- 重复特征值不被合并：两个 `-3` 给出平方因子 `(1 + 3X)²`。
椭圆曲线 `y² = x³ − x` 在 `F₉` 上的 ζ 分子就是这种情形。 -/
theorem eulerNumeratorPoly_double_neg_three :
    eulerNumeratorPoly ((-3 : ℂ) ::ₘ {-3}) = (1 + 3 * Polynomial.X) ^ 2 := by
  rw [eulerNumeratorPoly]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  rw [pow_two]
  norm_num
  rw [← map_ofNat Polynomial.C 3]

/-! ## 有理形式的 ζ 函数与零点 -/

/-- 由带重数特征谱给出的 ζ 函数值：`L(u)/((1−u)(1−qu))`。 -/
noncomputable def placeZetaFun (s : Multiset ℂ) (q u : ℂ) : ℂ :=
  (s.map fun c => 1 - c * u).prod / ((1 - u) * (1 - q * u))

/-- `Z(u) = 0`（非极点）当且仅当某个局部因子为零。 -/
theorem placeZetaFun_eq_zero_iff {s : Multiset ℂ} {q u : ℂ}
    (hu : u ≠ 1) (huq : q * u ≠ 1) :
    placeZetaFun s q u = 0 ↔ ∃ c ∈ s, c * u = 1 := by
  unfold placeZetaFun
  have hden : ((1 - u) * (1 - q * u) : ℂ) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr (Ne.symm huq))
  rw [div_eq_zero_iff, or_iff_left hden, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨c, hc, h0⟩
    exact ⟨c, hc, (sub_eq_zero.mp h0).symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, sub_eq_zero.mpr h.symm⟩

/-- **零点模长**：特征值模长全为 `√q` 时，非极点零点满足 `‖u‖² = q⁻¹`。 -/
theorem placeZetaFun_zero_normSq {s : Multiset ℂ} {q : ℝ} {u : ℂ}
    (hq : 0 < q) (heig : ∀ c ∈ s, ‖c‖ = Real.sqrt q)
    (hu : u ≠ 1) (huq : (q : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (q : ℂ) u = 0) :
    ‖u‖ ^ 2 = (q : ℝ)⁻¹ := by
  obtain ⟨c, hc, hcu⟩ := (placeZetaFun_eq_zero_iff hu huq).mp hZ
  have hnorm : ‖c‖ * ‖u‖ = 1 := by
    rw [← norm_mul, hcu, norm_one]
  have hcpos : 0 < ‖c‖ := by
    rw [heig c hc]
    exact Real.sqrt_pos.mpr hq
  have hu_eq : ‖u‖ = (‖c‖)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm, hnorm])
  rw [hu_eq, heig c hc, inv_pow, Real.sq_sqrt hq.le]

/-- **临界线**：若 `u = q^{-t}` 是非极点零点，则 `Re t = 1/2`。 -/
theorem placeZetaFun_critical_line {s : Multiset ℂ} {q : ℝ} {u t : ℂ}
    (hq : 1 < q) (heig : ∀ c ∈ s, ‖c‖ = Real.sqrt q)
    (hu : u ≠ 1) (huq : (q : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (q : ℂ) u = 0) (hs : u = (q : ℂ) ^ (-t)) :
    t.re = 1 / 2 :=
  critical_line_of_root_normSq hq
    (placeZetaFun_zero_normSq (by linarith) heig hu huq hZ) hs

end GeneralFunctionField
end FormalDerivativeRiemann
