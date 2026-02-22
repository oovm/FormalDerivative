import FormalDerivativeRiemann.TowerGen
import FormalDerivativeRiemann.KummerCubicIrreducibleNorm
import FormalDerivativeRiemann.KummerEuler

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 扭特征的 Euler 系数塔对齐（逻辑块 S7c-1）

把 `TowerGen.BQ_tower_eq_gen`（二次特征）推广到 Kummer 扭特征：

`BQ_K^{(φ∘N_{K/k})}(r) = BQ_k^{(φ)}(N·r)`。

证明：两次 `sum_kummerChar_norm_eq_BQ`（分别在 `K` 与 `k` 上，扩张
`L = Extension K p r`），中间用范数传递性
`N_{K/k}(N_{L/K} y) = N_{L/k} y`（`Algebra.norm_norm`）与
`aeval_map_algebraMap`。

这是把分裂域上的首项系数（S6c）搬回一般基域（不可约四次 `A_3`）的关键塔桥。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Kummer 扭特征的 Euler 系数塔对齐**：`BQ_K(r) = BQ_k(N·r)`。 -/
theorem BQ_tower_eq_gen_kummer (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    (φ : MulChar kˣ ℂ) (r : ℕ) [NeZero r] {D : k[X]} :
    BQ (kummerRes (kummerNormCharUnit (k := k) (K := K) φ)
        (D.map (algebraMap k K))) r
      = BQ (kummerRes φ D) (N * r) := by
  classical
  -- 复合 `k`-代数结构
  letI : Algebra k (FiniteField.Extension K p r) :=
    ((algebraMap K (FiniteField.Extension K p r)).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K (FiniteField.Extension K p r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- 基数关系
  have hcardL : Fintype.card (FiniteField.Extension K p r) = Fintype.card K ^ r := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := K) (p := p) (n := r),
      ← Nat.card_eq_fintype_card]
  have hcardLk : Fintype.card (FiniteField.Extension K p r) = Fintype.card k ^ (N * r) := by
    rw [hcardL, hcardK, ← Nat.pow_mul]
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hNr : 1 ≤ N * r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N * r))
  -- 两层读数
  have hK := sum_kummerChar_norm_eq_BQ (k := K) (K := FiniteField.Extension K p r)
    (φ := kummerNormCharUnit (k := k) (K := K) φ) (D := D.map (algebraMap k K)) r hr hcardL
  have hk := sum_kummerChar_norm_eq_BQ (k := k) (K := FiniteField.Extension K p r)
    (φ := φ) (D := D) (N * r) hNr hcardLk
  rw [← hK, ← hk]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  -- 逐点：`χ_{φ∘N}(N_{L/K} y) = χ_φ(N_{L/k} y)`
  rw [kummerChar_kummerNormCharUnit, kummerNormChar_apply]
  have hnorm : Algebra.norm k (Algebra.norm K (aeval x (D.map (algebraMap k K))))
      = Algebra.norm k (aeval x D) := by
    rw [Algebra.norm_norm, aeval_map_algebraMap]
  rw [hnorm]

end Kummer
end FormalDerivativeRiemann
