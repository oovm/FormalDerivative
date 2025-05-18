import FormalDerivativeSchanuel.AxStatements
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# 二元目标：`uv = c` 与代数独立

本文件把二元 Schanuel 目标的第一族非齐次关系形式化：

* 若 `c` 在 `ℚ` 上代数，则由 `c` 的极小多项式构造二元关系
  `P(X₀ * X₁) = 0`；
* 因此 `u * v = c` 推出 `![u, v]` 在 `ℚ` 上代数相关；
* 反之，若 `![u, v]` 代数独立，则 `u * v` 超越。

这不证明 `u * v` 超越，也不证明 `![u, v]` 代数独立；它把“排除第一族
`XY - c`”与代数独立目标精确接上。对 `u = log 2`、`v = log φ`，剩余任务仍是
证明 `![u, v]` 代数独立（即二元 Schanuel 的该特例）。
-/

namespace FormalDerivativeSchanuel

open Polynomial

/-- 由 `c` 的极小多项式构造的二元关系 `P(X₀ * X₁)`。 -/
noncomputable def mulRelationPoly (c : ℂ) : MvPolynomial (Fin 2) ℚ :=
  (minpoly ℚ c).eval₂ MvPolynomial.C
    (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- 该二元关系在 `(u, v)` 处的值就是 `minpoly ℚ c` 在 `u * v` 处的值。 -/
theorem aeval_mulRelationPoly (u v c : ℂ) (h : u * v = c) :
    MvPolynomial.aeval ![u, v] (mulRelationPoly c) = 0 := by
  unfold mulRelationPoly
  change ((MvPolynomial.aeval ![u, v] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ).toRingHom)
    (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X 0 * MvPolynomial.X 1) (minpoly ℚ c)) = 0
  rw [Polynomial.hom_eval₂]
  have hcomp : ((MvPolynomial.aeval ![u, v] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ).toRingHom).comp MvPolynomial.C =
      algebraMap ℚ ℂ := by
    ext a
    simp
  rw [hcomp]
  have hxv : ((MvPolynomial.aeval ![u, v] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ).toRingHom)
      (MvPolynomial.X 0 * MvPolynomial.X 1) = u * v := by
    simp
  rw [hxv, h]
  simpa [Polynomial.aeval_def] using minpoly.aeval ℚ c

/-- `mulRelationPoly c` 非零：用 `X₀ ↦ X`、`X₁ ↦ 1` 的代数同态把它送回
`minpoly ℚ c`。 -/
theorem mulRelationPoly_ne_zero (c : ℂ) (hc : IsAlgebraic ℚ c) :
    mulRelationPoly c ≠ 0 := by
  intro hzero
  let φ : Fin 2 → ℚ[X] := ![X, 1]
  have h := congrArg (fun p : MvPolynomial (Fin 2) ℚ => MvPolynomial.aeval φ p) hzero
  have hφ : MvPolynomial.aeval φ (mulRelationPoly c) = minpoly ℚ c := by
    unfold mulRelationPoly
    change ((MvPolynomial.aeval φ :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X]).toRingHom)
      (Polynomial.eval₂ MvPolynomial.C
        (MvPolynomial.X 0 * MvPolynomial.X 1) (minpoly ℚ c)) = minpoly ℚ c
    rw [Polynomial.hom_eval₂]
    have hcompφ : ((MvPolynomial.aeval φ :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X]).toRingHom).comp MvPolynomial.C =
        algebraMap ℚ ℚ[X] := by
      ext a
      simp [φ]
    rw [hcompφ]
    have hφX : ((MvPolynomial.aeval φ :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X]).toRingHom)
        (MvPolynomial.X 0 * MvPolynomial.X 1) = (X : ℚ[X]) := by
      simp [φ]
    rw [hφX]
    exact Polynomial.eval₂_algebraMap_X (minpoly ℚ c) (AlgHom.id ℚ ℚ[X])
  rw [hφ] at h
  exact minpoly.ne_zero hc.isIntegral h

/-- 若 `u * v = c` 且 `c` 在 `ℚ` 上代数，则 `![u, v]` 代数相关。 -/
theorem not_algebraicIndependent_of_mul_eq_algebraic
    {u v c : ℂ} (hc : IsAlgebraic ℚ c) (h : u * v = c) :
    ¬ AlgebraicIndependent ℚ ![u, v] := by
  intro hind
  exact (mulRelationPoly_ne_zero c hc)
    (hind.eq_zero_of_aeval_eq_zero (mulRelationPoly c)
      (aeval_mulRelationPoly u v c h))

/-- 二元 Schanuel 结论的代数形式：若 `![u, v]` 代数独立，则 `u * v` 超越。 -/
theorem transcendental_mul_of_algebraicIndependent {u v : ℂ}
    (h : AlgebraicIndependent ℚ ![u, v]) : Transcendental ℚ (u * v) := by
  intro hc
  exact not_algebraicIndependent_of_mul_eq_algebraic hc rfl h

/-- 二元代数独立直接给出该特例的超越次数下界：
`2 ≤ trdeg_ℚ ℚ(u,v)`。这把 `SchanuelConjecture` 的 `n = 2` 结论与代数独立目标接上。 -/
theorem trdeg_pair_ge_two_of_algebraicIndependent {u v : ℂ}
    (h : AlgebraicIndependent ℚ ![u, v]) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ ({u, v} : Set ℂ)) := by
  classical
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({u, v} : Set ℂ)
  have hmem : ∀ i : Fin 2, ![u, v] i ∈ E := by
    intro i
    change ![u, v] i ∈ IntermediateField.adjoin ℚ ({u, v} : Set ℂ)
    fin_cases i <;> exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let z : Fin 2 → E := fun i => ⟨![u, v] i, hmem i⟩
  have hz : AlgebraicIndependent ℚ z := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq
      (x := z) (f := RingHom.id ℚ) (g := algebraMap E ℂ) ?_ (fun _ _ h => h) ?_
    · simpa [z, Function.comp_def] using h
    · ext a
      simp
  let zU : ULift.{0} (Fin 2) → E := fun i => z i.down
  have hzU : AlgebraicIndependent ℚ zU :=
    hz.comp ULift.down ULift.down_injective
  have hle := hzU.cardinalMk_le_trdeg
  simpa [zU, z, E, Fintype.card_fin] using hle

end FormalDerivativeSchanuel
