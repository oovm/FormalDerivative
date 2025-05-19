import FormalDerivativeRiemann.OddCharNormReading
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 范数—结式恒等式：`N_{k(x)/k}(f(x)) = Res(minpoly x, f)`

设 `k` 是完备域（有限域自动满足），`K/k` 是域扩张，`x ∈ K` 代数，
`P = minpoly k x`。本文件证明

`N_{k⟮x⟯/k}(f(x)) = Res(P, f)`

（`P` 首一）。证明路线：

* `Algebra.norm_eq_prod_embeddings` 把范数写成所有 `k`-嵌入
  `k⟮x⟯ → 代数闭包 E` 上的乘积；
* `algHomAdjoinIntegralEquiv` / `PowerBasis.liftEquiv'` 给出嵌入与 `P` 在
  `E` 中根的双射，`σ ↦ σ(生成元)`；于是乘积化为 `∏_{P(α)=0} f(α)`；
* `resultant_eq_prod_eval` 把结式识别为同一乘积。

该恒等式是 `η_K(f(x)) = χ_f(minpoly x)^{n/d}` 的最后一块拼图。
-/

namespace FormalDerivativeRiemann

open Polynomial IntermediateField
open scoped BigOperators

variable {k : Type*} [Field k] [PerfectField k]

section Main

variable {K E : Type*} [Field K] [Algebra k K] [Field E] [Algebra k E] [IsAlgClosed E]
variable (x : K) [FiniteDimensional k ↥k⟮x⟯] [DecidableEq E]

omit [FiniteDimensional k ↥k⟮x⟯] in
/-- 结式（经 `algebraMap k E`）等于极小多项式根集合上的乘积。 -/
theorem algebraMap_resultant_eq_prod_aroots (hx : IsIntegral k x) (f : k[X]) :
    algebraMap k E ((minpoly k x).resultant f)
      = ∏ α ∈ ((minpoly k x).aroots E).toFinset, (f.map (algebraMap k E)).eval α := by
  classical
  have hP : (minpoly k x).Monic := minpoly.monic hx
  have hsep : (minpoly k x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hx)
  have hsplit : ((minpoly k x).map (algebraMap k E)).Splits := IsAlgClosed.splits _
  have hmap : algebraMap k E ((minpoly k x).resultant f)
      = ((minpoly k x).map (algebraMap k E)).resultant (f.map (algebraMap k E)) := by
    have hdf : (f.map (algebraMap k E)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap k E).injective f
    have hdP : ((minpoly k x).map (algebraMap k E)).natDegree = (minpoly k x).natDegree :=
      natDegree_map_eq_of_injective (algebraMap k E).injective _
    calc algebraMap k E ((minpoly k x).resultant f)
        = algebraMap k E (resultant (minpoly k x) f (minpoly k x).natDegree f.natDegree) := rfl
      _ = resultant ((minpoly k x).map (algebraMap k E)) (f.map (algebraMap k E))
            (minpoly k x).natDegree f.natDegree :=
          (Polynomial.resultant_map_map (φ := algebraMap k E) (f := minpoly k x) (g := f)
            (m := (minpoly k x).natDegree) (n := f.natDegree)).symm
      _ = resultant ((minpoly k x).map (algebraMap k E)) (f.map (algebraMap k E))
            ((minpoly k x).map (algebraMap k E)).natDegree
            (f.map (algebraMap k E)).natDegree := by
          rw [hdP, hdf]
      _ = ((minpoly k x).map (algebraMap k E)).resultant (f.map (algebraMap k E)) := rfl
  rw [hmap]
  have hkey := resultant_eq_prod_eval
    (f := (minpoly k x).map (algebraMap k E))
    (g := f.map (algebraMap k E)) (n := (f.map (algebraMap k E)).natDegree) le_rfl hsplit
  rw [hkey]
  have hlc : ((minpoly k x).map (algebraMap k E)).leadingCoeff = 1 := by
    rw [leadingCoeff_map_of_injective (algebraMap k E).injective, hP.leadingCoeff, map_one]
  rw [hlc, one_pow, one_mul, aroots_def]
  have hnodup : (((minpoly k x).map (algebraMap k E)).roots).Nodup :=
    nodup_roots (Polynomial.Separable.map (f := algebraMap k E) hsep)
  exact (show (∏ α ∈ (((minpoly k x).map (algebraMap k E)).roots).toFinset,
      (f.map (algebraMap k E)).eval α)
      = ((((minpoly k x).map (algebraMap k E)).roots).map
          (fun α => (f.map (algebraMap k E)).eval α)).prod from by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup]).symm

omit [PerfectField k] [IsAlgClosed E] [FiniteDimensional k ↥k⟮x⟯] [DecidableEq E] in
/-- 嵌入在生成元上的取值，等于 `algHomAdjoinIntegralEquiv` 给的极小多项式根。 -/
theorem algHom_gen_eq_aroot (hx : IsIntegral k x) (σ : k⟮x⟯ →ₐ[k] E) :
    σ (IntermediateField.AdjoinSimple.gen k x)
      = (algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx σ).val := by
  classical
  calc σ (IntermediateField.AdjoinSimple.gen k x)
      = ((algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx).symm
          ((algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx) σ))
          (IntermediateField.AdjoinSimple.gen k x) := by
        rw [Equiv.symm_apply_apply]
    _ = (algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx σ).val :=
        algHomAdjoinIntegralEquiv_symm_apply_gen (F := k) (K := E) (α := x) hx
          ((algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx) σ)

/-- 嵌入乘积化为极小多项式根集合上的乘积。 -/
theorem prod_embeddings_eq_prod_aroots (hx : IsIntegral k x) (f : k[X]) :
    (∏ σ : k⟮x⟯ →ₐ[k] E, (f.map (algebraMap k E)).eval
        (σ (IntermediateField.AdjoinSimple.gen k x)))
      = ∏ α ∈ ((minpoly k x).aroots E).toFinset, (f.map (algebraMap k E)).eval α := by
  classical
  refine Finset.prod_bij (fun σ (_ : σ ∈ Finset.univ) =>
      σ (IntermediateField.AdjoinSimple.gen k x)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Multiset.mem_toFinset, algHom_gen_eq_aroot x hx σ]
    exact (algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx σ).2
  · intro σ _ τ _ h
    apply (algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx).injective
    apply Subtype.ext
    rw [← algHom_gen_eq_aroot x hx σ, ← algHom_gen_eq_aroot x hx τ]
    exact h
  · intro α hα
    have hα' : α ∈ (minpoly k x).aroots E := by rwa [Multiset.mem_toFinset] at hα
    refine ⟨(algHomAdjoinIntegralEquiv (F := k) (K := E) (α := x) hx).symm
      ⟨α, hα'⟩, Finset.mem_univ _, ?_⟩
    exact algHomAdjoinIntegralEquiv_symm_apply_gen (F := k) (K := E) (α := x) hx ⟨α, hα'⟩
  · intro σ _
    rfl

/-- **范数—结式恒等式**：`N_{k⟮x⟯/k}(f(x)) = Res(P, f)`。 -/
theorem norm_aeval_gen_eq_resultant (hx : IsIntegral k x) (f : k[X]) :
    algebraMap k E (Algebra.norm k (aeval (IntermediateField.AdjoinSimple.gen k x) f))
      = algebraMap k E ((minpoly k x).resultant f) := by
  classical
  rw [algebraMap_resultant_eq_prod_aroots x hx f]
  rw [Algebra.norm_eq_prod_embeddings k E (aeval (IntermediateField.AdjoinSimple.gen k x) f)]
  rw [show (∏ σ : k⟮x⟯ →ₐ[k] E,
        σ (aeval (IntermediateField.AdjoinSimple.gen k x) f))
      = ∏ σ : k⟮x⟯ →ₐ[k] E,
        (f.map (algebraMap k E)).eval
          (σ (IntermediateField.AdjoinSimple.gen k x)) from
    Finset.prod_congr rfl (fun σ _ => by
      rw [← aeval_algHom_apply σ (IntermediateField.AdjoinSimple.gen k x) f,
        ← eval_map_algebraMap])]
  exact prod_embeddings_eq_prod_aroots x hx f

end Main

end FormalDerivativeRiemann
