import FormalDerivativeRiemann.EvenWitness
import Mathlib.FieldTheory.SplittingField.Construction

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次见证元（一）：首一不可约因子

`T = 0` 的最终缺口是见证元 `u`（与 `D` 互素、`η(res(u, D)) = −1`）的存在性。
构造从 `D` 的一个**首一不可约因子** `P` 出发：取分裂域 `K = SplittingField D`
中的根 `a`，则 `P := minpoly F a` 自动首一、不可约，且 `P ∣ D`。

* `exists_monic_irreducible_dvd`：首一非常数 `D` 有首一不可约因子。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **首一不可约因子**：首一、次数正的 `D` 有首一不可约因子 `P ∣ D`。

取分裂域中的根 `a`，`P = minpoly F a`。 -/
theorem exists_monic_irreducible_dvd {D : F[X]} (hD : D.Monic) (hd0 : 0 < D.natDegree) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P ∣ D := by
  classical
  haveI : Fintype (Polynomial.SplittingField D) := Fintype.ofFinite _
  haveI : DecidableEq (Polynomial.SplittingField D) := Classical.decEq _
  set K := Polynomial.SplittingField D with hK
  -- `D` 在 `K` 上分裂
  have hsplits : (D.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits D
  have hdeg : (D.map (algebraMap F K)).natDegree = D.natDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
      rw [Polynomial.Monic.leadingCoeff hD]; simp)]
  have hne : D.map (algebraMap F K) ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hdegne : (D.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hne, hdeg]
    exact_mod_cast hd0.ne'
  obtain ⟨a, ha⟩ := hsplits.exists_eval_eq_zero hdegne
  have haint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  refine ⟨minpoly F a, minpoly.monic haint, minpoly.irreducible haint, ?_⟩
  refine minpoly.dvd F a ?_
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact ha

end FormalDerivativeRiemann
