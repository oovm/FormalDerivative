import FormalDerivativeRiemann.LagrangeLead
import FormalDerivativeRiemann.SplitHyperplane
import FormalDerivativeRiemann.LInverseRoots

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 分裂情形的首项系数：`|A_{2g}| = q^g`

设 `D = ∏_{i}(X − a_i)`（`a : Fin d → F` 互异，`d = 2g+1`）。本文件把
`A_{d−1} = AQ (chiResC D) (d−1)` 重排成超平面特征和，并用
`SplitHyperplane.sum_hyperplane_value` 求值：

`A_{2g} = η(∏_i c_i)·η(−1)^g·q^g`（`c_i = lagWeight a i`），

故 **`|A_{2g}| = q^g`**（`|η| = 1`），这正是块 B 在分裂情形所需的全部
（无需计算 Vandermonde 的符号）。

* `monicEquivHyperplane`：首一 `d−1` 次多项式 ↔ 超平面取值元组；
* `AQ_split_eq`：`A_{d−1} = Σ_{y : Σc_iy_i=1} ∏η(y_i)`；
* `AQ_split_abs`：`‖A_{2g}‖ = q^g`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 首一多项式 ↔ 超平面 -/

/-- **首一 `d−1` 次多项式 ↔ 超平面取值元组**。 -/
noncomputable def monicEquivHyperplane {d : ℕ} (hd1 : 1 ≤ d) {a : Fin d → F}
    (ha : Function.Injective a) :
    {f : F[X] // f.Monic ∧ f.natDegree = d - 1} ≃
      {y : Fin d → F // ∑ i, lagWeight a i * y i = 1} where
  toFun f := by
    classical
    refine ⟨fun i => f.1.eval (a i), ?_⟩
    have hdeg : f.1.degree < (d : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree f.2.1.ne_zero, f.2.2]
      have hlt : d - 1 < d := by omega
      exact_mod_cast hlt
    have hcoeff : f.1.coeff (d - 1) = 1 := by
      have h := f.2.1.coeff_natDegree
      rwa [f.2.2] at h
    have hflip : (∑ i, lagWeight a i * f.1.eval (a i)) = ∑ i, f.1.eval (a i) * lagWeight a i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hflip, ← coeff_top_eq_sum_lagWeight ha hdeg]
    exact hcoeff
  invFun y := by
    classical
    have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ z _ h => ha h
    have hcoeff : (Lagrange.interpolate (Finset.univ : Finset (Fin d)) a y.1).coeff (d - 1)
        = 1 := by
      rw [coeff_interpolate_top,
        Finset.sum_congr rfl (fun i _ => mul_comm (y.1 i) (lagWeight a i))]
      exact y.2
    have hne : (Lagrange.interpolate (Finset.univ : Finset (Fin d)) a y.1) ≠ 0 := by
      intro h
      rw [h, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff.symm
    have hdeg : (Lagrange.interpolate (Finset.univ : Finset (Fin d)) a y.1).natDegree
        = d - 1 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num))
      have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin d)))
        (v := a) (r := y.1) hvs
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      have h2 := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt
      omega
    exact ⟨Lagrange.interpolate (Finset.univ : Finset (Fin d)) a y.1,
      by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff], hdeg⟩
  left_inv f := by
    classical
    have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ z _ h => ha h
    have hdeg : f.1.degree < (((Finset.univ : Finset (Fin d)).card : ℕ) : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      rw [Polynomial.degree_eq_natDegree f.2.1.ne_zero, f.2.2]
      have hlt : d - 1 < d := by omega
      exact_mod_cast hlt
    refine Subtype.ext ?_
    exact (Lagrange.eq_interpolate hvs hdeg).symm
  right_inv y := by
    classical
    have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ z _ h => ha h
    refine Subtype.ext ?_
    funext i
    exact Lagrange.eval_interpolate_at_node (s := (Finset.univ : Finset (Fin d))) (v := a)
      (r := y.1) hvs (Finset.mem_univ i)

/-! ## 首项系数 = 超平面特征和 -/

/-- **分裂情形：`A_{d−1}` 等于超平面特征和**。 -/
theorem AQ_split_eq {d g : ℕ} (hdg : d = 2 * g + 1) {a : Fin d → F}
    (ha : Function.Injective a) :
    AQ (chiResC (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)
      = ∑ y : Fin d → F, if ∑ i, lagWeight a i * y i = 1 then ∏ i, etaQ (y i) else 0 := by
  classical
  have hd1 : 1 ≤ d := by omega
  rw [AQ_chiResC_eq]
  have hterm : ∀ f : {f : F[X] // f.Monic ∧ f.natDegree = d - 1},
      (quadraticChar F (Polynomial.resultant f.1 (∏ i, (Polynomial.X - Polynomial.C (a i)))) : ℂ)
        = ∏ i, etaQ (f.1.eval (a i)) := by
    intro f
    rw [resultant_split_prod hd1 f.2.2]
    exact etaQ_prod Finset.univ (fun i => f.1.eval (a i))
  rw [Finset.sum_congr rfl (fun f _ => hterm f)]
  rw [Fintype.sum_equiv (monicEquivHyperplane hd1 ha)
    (fun f : {f : F[X] // f.Monic ∧ f.natDegree = d - 1} => ∏ i, etaQ (f.1.eval (a i)))
    (fun y : {y : Fin d → F // ∑ i, lagWeight a i * y i = 1} => ∏ i, etaQ (y.1 i))
    (fun f => rfl)]
  rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin d → F)))
    (p := fun y => ∑ i, lagWeight a i * y i = 1) (f := fun y => ∏ i, etaQ (y i))]
  exact (Finset.sum_subtype
    (s := (Finset.univ : Finset (Fin d → F)).filter (fun y => ∑ i, lagWeight a i * y i = 1))
    (p := fun y => ∑ i, lagWeight a i * y i = 1)
    (f := fun y => ∏ i, etaQ (y i))
    (fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])).symm

/-- `η(x)` 的模长为 `1`（`x ≠ 0`）。 -/
theorem norm_etaQ_of_ne_zero {x : F} (hx : x ≠ 0) : ‖etaQ (F := F) x‖ = 1 := by
  have h2 : etaQ x * etaQ x = 1 := etaQ_sq hx
  have hcases : etaQ x = 1 ∨ etaQ x = -1 := by
    have hzero : (etaQ x - 1) * (etaQ x + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp hzero with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hcases with h | h <;> rw [h] <;> norm_num

/-- **分裂情形的首项系数**：`|A_{2g}| = q^g`。 -/
theorem AQ_split_abs {d g : ℕ} (hdg : d = 2 * g + 1) {a : Fin d → F}
    (ha : Function.Injective a) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hk : ringChar F ≠ 2) :
    ‖AQ (chiResC (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Fintype.card F : ℝ) ^ g := by
  classical
  have hc : ∀ i, lagWeight a i ≠ 0 := by
    intro i
    rw [lagWeight]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero_of_ne fun h => hji (ha h).symm
  have hc' : (∏ i, lagWeight a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [AQ_split_eq hdg ha, sum_hyperplane_value hψ hk hdg hc, norm_mul, norm_mul, norm_pow,
    norm_etaQ_of_ne_zero hc', norm_etaQ_of_ne_zero hneg, norm_pow, Complex.norm_natCast]
  simp

end FormalDerivativeRiemann
