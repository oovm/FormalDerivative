import FormalDerivativeRiemann.SplitLead
import FormalDerivativeRiemann.SplitHyperplaneEven

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 偶数次分裂模的首项系数：`|A_{2g+1}| = q^g`

`SplitLead.AQ_split_abs` 只覆盖 `d = 2g+1`。本文件给出偶数次 `d = 2g+2`
的对应结论（偶数次超椭圆模型 `y² = D`）：

* `AQ_split_eq_gen`：分裂模的首项系数 = 超平面特征和（去掉 `d = 2g+1` 的包装，
  只要求 `1 ≤ d`）；
* `AQ_split_abs_even`：`‖AQ (chiResC D) (d−1)‖ = q^g`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- **分裂情形：`A_{d−1}` 等于超平面特征和**（任意 `1 ≤ d`）。 -/
theorem AQ_split_eq_gen {d : ℕ} (hd1 : 1 ≤ d) {a : Fin d → F}
    (ha : Function.Injective a) :
    AQ (chiResC (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)
      = ∑ y : Fin d → F, if ∑ i, lagWeight a i * y i = 1 then ∏ i, etaQ (y i) else 0 := by
  classical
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

/-- **偶数次分裂模的首项系数**：`d = 2g+2` 时 `|A_{2g+1}| = q^g`。 -/
theorem AQ_split_abs_even {d g : ℕ} (hdg : d = 2 * g + 2) {a : Fin d → F}
    (ha : Function.Injective a) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hk : ringChar F ≠ 2) :
    ‖AQ (chiResC (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Fintype.card F : ℝ) ^ g := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hc : ∀ i, lagWeight a i ≠ 0 := by
    intro i
    rw [lagWeight]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero_of_ne fun h => hji (ha h).symm
  have hc' : (∏ i, lagWeight a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [AQ_split_eq_gen hd1 ha, sum_hyperplane_value_even hψ hk hdg hc, norm_mul, norm_mul,
    norm_neg, norm_pow, norm_etaQ_of_ne_zero hc', norm_etaQ_of_ne_zero hneg, norm_pow,
    Complex.norm_natCast]
  simp

end FormalDerivativeRiemann
