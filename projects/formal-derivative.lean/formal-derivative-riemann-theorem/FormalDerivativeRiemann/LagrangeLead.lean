import FormalDerivativeRiemann.GeneralCubicChar
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 分裂模的首项系数：Lagrange 插值形式

设 `a : Fin d → F` 互异，`D = ∏_i (X − a_i)`（首一 `d` 次）。对任意
`deg f ≤ d−1` 的多项式，

`f.coeff (d−1) = Σ_i f(a_i)·c_i`，`c_i = (∏_{j≠i}(a_i − a_j))⁻¹ = 1/D′(a_i)`。

即首项系数是取值 `(f(a_i))` 的线性泛函，系数为 Lagrange 权。由此：

* `evalEquiv`：`{deg < d}` 与 `(Fin d → F)`（取值）线性同构；
* `monic_iff_lagWeight_sum`：“`f` 首一 `d−1` 次” ⟺ 超平面方程 `Σ_i c_i f(a_i) = 1`。

这是块 B（`A_{2g} = q^g`）中把特征和化成超平面和的入口，配合
`QuadraticGaussSum.qGauss_sq` 即可算值。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Lagrange 权：`c_i = (∏_{j≠i}(a_i − a_j))⁻¹`。 -/
noncomputable def lagWeight {d : ℕ} (a : Fin d → F) (i : Fin d) : F :=
  (∏ j ∈ Finset.univ.erase i, (a i - a j))⁻¹

/-- 有限和的系数逐项展开。 -/
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- 插值多项式的首项系数：`Σ_i r_i·c_i`。 -/
theorem coeff_interpolate_top {d : ℕ} {a : Fin d → F} (r : Fin d → F) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin d)) a r).coeff (d - 1)
      = ∑ i : Fin d, r i * lagWeight a i := by
  classical
  rw [Lagrange.interpolate_eq_sum]
  have hdist : ∀ (s : Finset (Fin d)),
      (∑ i ∈ s, Polynomial.C (r i / ∏ j ∈ Finset.univ.erase i, (a i - a j)) *
        (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)))).coeff (d - 1)
      = ∑ i ∈ s, (Polynomial.C (r i / ∏ j ∈ Finset.univ.erase i, (a i - a j)) *
        (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)))).coeff (d - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Polynomial.coeff_add, ih]
  rw [hdist]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin d)).erase i,
      (Polynomial.X - Polynomial.C (a j)) ≠ 0 := fun j _ => Polynomial.X_sub_C_ne_zero (a j)
  have hdeg : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
      (Polynomial.X - Polynomial.C (a j))).natDegree = d - 1 := by
    rw [Polynomial.natDegree_prod _ _ hne]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hmon : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
      (Polynomial.X - Polynomial.C (a j))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (a j)
  rw [Polynomial.coeff_C_mul, ← hdeg, hmon.coeff_natDegree, mul_one, lagWeight,
    div_eq_mul_inv]

/-- **首项系数 = 取值的 Lagrange 线性泛函**（`deg f < d`）。 -/
theorem coeff_top_eq_sum_lagWeight {d : ℕ} {a : Fin d → F} (ha : Function.Injective a)
    {f : F[X]} (hf : f.degree < d) :
    f.coeff (d - 1) = ∑ i : Fin d, f.eval (a i) * lagWeight a i := by
  classical
  have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ y _ h => ha h
  have hfi : f = Lagrange.interpolate (Finset.univ : Finset (Fin d)) a
      (fun i => f.eval (a i)) := by
    refine Lagrange.eq_interpolate hvs ?_
    have hcard : (((Finset.univ : Finset (Fin d)).card : ℕ) : WithBot ℕ) = (d : WithBot ℕ) := by
      simp
    rw [hcard]
    exact hf
  nth_rewrite 1 [hfi]
  exact coeff_interpolate_top (a := a) (r := fun i => f.eval (a i))

/-- **首一 `d−1` 次 ⟺ 超平面方程**（`deg f < d`）。 -/
theorem coeff_top_eq_one_iff {d : ℕ} {a : Fin d → F} (ha : Function.Injective a)
    {f : F[X]} (hf : f.degree < d) :
    f.coeff (d - 1) = 1 ↔ ∑ i : Fin d, f.eval (a i) * lagWeight a i = 1 := by
  rw [coeff_top_eq_sum_lagWeight ha hf]

/-- 取值映射：`{deg < d}` 与 `(Fin d → F)` 之间的线性同构。 -/
noncomputable def evalEquiv {d : ℕ} (a : Fin d → F) (ha : Function.Injective a) :
    Polynomial.degreeLT F d ≃ (Fin d → F) where
  toFun f i := f.1.eval (a i)
  invFun y :=
    ⟨Lagrange.interpolate (Finset.univ : Finset (Fin d)) a y,
      Polynomial.mem_degreeLT.mpr (by
        have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ y _ h => ha h
        have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin d)))
          (v := a) (r := y) hvs
        simpa [Finset.card_univ, Fintype.card_fin] using h)⟩
  left_inv f := by
    classical
    have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ y _ h => ha h
    have hdeg : f.1.degree < ((Finset.univ : Finset (Fin d)).card : WithBot ℕ) := by
      have h := Polynomial.mem_degreeLT.mp f.2
      simpa [Finset.card_univ, Fintype.card_fin] using h
    refine Subtype.ext ?_
    exact (Lagrange.eq_interpolate hvs hdeg).symm
  right_inv y := by
    classical
    have hvs : Set.InjOn a (Finset.univ : Finset (Fin d)) := fun x _ y _ h => ha h
    funext i
    exact Lagrange.eval_interpolate_at_node (s := (Finset.univ : Finset (Fin d))) (v := a)
      (r := y) hvs (Finset.mem_univ i)

/-! ## 分裂模的结式 -/

/-- **分裂模的结式**：`res(f, ∏_i (X − a_i)) = ∏_i f(a_i)`（`deg f = d−1`，`d ≥ 1`）。 -/
theorem resultant_split_prod {d : ℕ} (hd1 : 1 ≤ d) {a : Fin d → F} {f : F[X]}
    (hf : f.natDegree = d - 1) :
    Polynomial.resultant f (∏ i, (Polynomial.X - Polynomial.C (a i)))
      = ∏ i, f.eval (a i) := by
  classical
  have hne : ∀ i, (Polynomial.X - Polynomial.C (a i)) ≠ 0 := fun i =>
    Polynomial.X_sub_C_ne_zero (a i)
  have hDdeg : (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => hne i)]
    rw [Finset.sum_congr rfl (fun i _ => Polynomial.natDegree_X_sub_C (a i)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hcomm : Polynomial.resultant f (∏ i, (Polynomial.X - Polynomial.C (a i)))
      = (-1 : F) ^ (f.natDegree * (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree) *
        (∏ i, (Polynomial.X - Polynomial.C (a i))).resultant f
          (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree f.natDegree :=
    Polynomial.resultant_comm f (∏ i, (Polynomial.X - Polynomial.C (a i))) f.natDegree
      (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree
  have hsign : ((-1 : F) ^ (f.natDegree * (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree))
      = 1 := by
    rw [hDdeg, hf, show (d - 1) * d = (d - 1) * ((d - 1) + 1) from by rw [Nat.sub_add_cancel hd1]]
    exact Even.neg_one_pow (Nat.even_mul_succ_self (d - 1))
  have hprod := Polynomial.resultant_prod_left (R := F) Finset.univ
    (fun i => Polynomial.X - Polynomial.C (a i)) f f.natDegree
    (by
      rw [Finset.prod_congr rfl (fun i _ => (Polynomial.monic_X_sub_C (a i)).leadingCoeff)]
      simp)
    (le_refl f.natDegree)
  rw [hcomm, hsign, one_mul, hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.natDegree_X_sub_C]
  exact Polynomial.resultant_X_sub_C_left (g := f) (n := f.natDegree) (a i) le_rfl

end FormalDerivativeRiemann
