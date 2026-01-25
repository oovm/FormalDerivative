import FormalDerivativeRiemann.KummerQuarticHyperplane
import FormalDerivativeRiemann.KummerCubicSplitVandermonde
import FormalDerivativeRiemann.LInverseRoots
import FormalDerivativeRiemann.SplitLead
import FormalDerivativeRiemann.CubicLFactorRH

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂四次模的 `A_3` 与 `‖A_3‖ = q^{3/2}`（逻辑块 S6c-2）

把 S6c-1（`KummerQuarticHyperplane`）的超平面求值接到真实的 Euler 系数：

* `AQ_split_eq_cubic`：`D = ∏_{i∈Fin 4}(X − a_i)` 时
  `A_3 = Σ_{Σ lagWeight_i·y_i = 1} ∏_i χ(y_i)`（`χ = kummerChar φ`）；
* `norm_AQ_three_split_quartic`：**`‖A_3‖ = (√q)³`**。

证明链：`resultant_split_prod` → `monicEquivHyperplane`（Lagrange 双射）
→ `sum_hyperplane_prod_mulChar` → `sum_psi_gauss_prod_quartic`
→ `norm_gaussSum`（两个非平凡乘性特征）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **分裂四次模的 `A_3` = 超平面特征和**。 -/
theorem AQ_split_eq_cubic {φ : MulChar kˣ ℂ}
    {a : Fin 4 → k} (ha : Function.Injective a) :
    AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 3
      = ∑ y : Fin 4 → k, if ∑ i, lagWeight a i * y i = 1 then
          ∏ i, kummerChar φ (y i) else 0 := by
  classical
  have hd1 : 1 ≤ 4 := by norm_num
  rw [AQ, sum_monicFinsetQ]
  have hterm : ∀ f : {f : k[X] // f.Monic ∧ f.natDegree = 3},
      kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i))) f.1
        = ∏ i, kummerChar φ (f.1.eval (a i)) := by
    intro f
    unfold kummerRes
    rw [resultant_split_prod (d := 4) hd1 (a := a) (f := f.1) (by
      rw [show (4 : ℕ) - 1 = 3 from rfl]; exact f.2.2)]
    exact mulChar_prod (kummerChar φ) Finset.univ (fun i => f.1.eval (a i))
  rw [Finset.sum_congr rfl (fun f _ => hterm f)]
  rw [Fintype.sum_equiv (monicEquivHyperplane (d := 4) hd1 ha)
    (fun f : {f : k[X] // f.Monic ∧ f.natDegree = 3} =>
      ∏ i, kummerChar φ (f.1.eval (a i)))
    (fun y : {y : Fin 4 → k // ∑ i, lagWeight a i * y i = 1} =>
      ∏ i, kummerChar φ (y.1 i))
    (fun f => rfl)]
  rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin 4 → k)))
    (p := fun y => ∑ i, lagWeight a i * y i = 1)
    (f := fun y => ∏ i, kummerChar φ (y i))]
  exact (Finset.sum_subtype
    (s := (Finset.univ : Finset (Fin 4 → k)).filter
      (fun y => ∑ i, lagWeight a i * y i = 1))
    (p := fun y => ∑ i, lagWeight a i * y i = 1)
    (f := fun y => ∏ i, kummerChar φ (y i))
    (fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])).symm

/-- **分裂四次模的首项系数模长**：`‖A_3‖ = (√q)³ = q^{3/2}`。 -/
theorem norm_AQ_three_split_quartic {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1)
    (hφ3 : φ ^ 3 = 1) {a : Fin 4 → k} (ha : Function.Injective a) :
    ‖AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 3‖
      = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  set χ : MulChar k ℂ := kummerChar φ with hχ
  have hχ1 : χ ≠ 1 := kummerChar_ne_one hφ1
  have hχ3 : χ ^ 3 = 1 := kummerChar_pow_three hφ3
  have hχ4 : ∀ x : k, χ x ^ 4 = χ x := by
    intro x
    have h4 : χ ^ 4 = 1 * χ := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hχ3]
    rw [one_mul] at h4
    have h5 := DFunLike.congr_fun h4 x
    rwa [MulChar.pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0) x] at h5
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    apply hχ1
    have h2 : (χ⁻¹)⁻¹ = (1 : MulChar k ℂ) := by
      rw [h, inv_one]
    rw [← h2]
    apply MulChar.ext'
    intro x
    by_cases hx : x = 0
    · rw [hx]
      simp
    · rw [MulChar.inv_apply', MulChar.inv_apply', inv_inv]
  have hc : ∀ i : Fin 4, lagWeight a i ≠ 0 := by
    intro i
    rw [lagWeight]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero_of_ne fun h' => hji (ha h').symm
  have hcprod : (∏ i : Fin 4, lagWeight a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  obtain ⟨ψ, hψ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  rw [AQ_split_eq_cubic (φ := φ) ha,
    sum_hyperplane_prod_mulChar χ ψ hψ (fun i => lagWeight a i),
    sum_psi_gauss_prod_quartic χ hχ1 hχ4 hc]
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hA : ‖χ⁻¹ (∏ i, lagWeight a i)‖ = 1 :=
    PowerFiber.norm_apply_eq_one hcprod
  have hB : ‖χ⁻¹ (-1 : k)‖ = 1 :=
    PowerFiber.norm_apply_eq_one (by norm_num : (-1 : k) ≠ 0)
  have hG : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ hχ1 ψ hψ
  have hG' : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ⁻¹ hχinv1 ψ hψ
  have hq : ‖(1 / (Fintype.card k : ℂ))‖ = (Fintype.card k : ℝ)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_natCast, one_div]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hq, hA, hB, hG, hG']
  simp only [one_mul, mul_one]
  have hsq : (Real.sqrt (Fintype.card k)) ^ 2 = (Fintype.card k : ℝ) :=
    Real.sq_sqrt hqpos.le
  have hqne : ((Fintype.card k : ℝ)) ≠ 0 := ne_of_gt hqpos
  field_simp
  exact hsq

/-- **分裂四次的临界线（条件形式）**：若三次 L 因子的逆根 `α_i` 满足上界
`‖α_i‖ ≤ √q`（Bombieri/Stepanov 型输入），则每个零点 `u` 有 `‖u‖² = q⁻¹`。
首项系数输入由 `norm_AQ_three_split_quartic` 无条件提供。 -/
theorem cubicLp_root_normSq_split_quartic {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1)
    (hφ3 : φ ^ 3 = 1) {a : Fin 4 → k} (ha : Function.Injective a)
    (α : Fin 3 → ℂ)
    (hfac : cubicLp (AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 1)
        (AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 2)
        (AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 3)
      = ∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X))
    (hle : ∀ i, ‖α i‖ ≤ Real.sqrt (Fintype.card k))
    {u : ℂ}
    (hu : (cubicLp (AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 1)
        (AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 2)
        (AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) 3)).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  refine cubicLp_root_normSq_of_leading hqpos α hfac hle ?_ hu
  exact norm_AQ_three_split_quartic hφ1 hφ3 ha

end Kummer
end FormalDerivativeRiemann
