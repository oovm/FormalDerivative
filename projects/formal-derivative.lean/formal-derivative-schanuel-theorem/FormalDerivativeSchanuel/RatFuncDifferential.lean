import FormalDerivativeSchanuel.RatFuncDerivation
import Mathlib.FieldTheory.Differential.Basic

/-!
# `RatFunc` 上系数导子的延拓

给定域 `M` 上的导子 `δ`，把“只作用在系数上、杀死 `X`”的导数延拓到有理函数域
`RatFunc M = M(X)`。这是导子沿域扩张延拓的**超越单步**：若 `α` 在 `M` 上超越，
则 `M⟮α⟯ ≃ RatFunc M`，于是 `δ` 可延拓到 `M⟮α⟯` 且 `δ(α) = 0`。

结构：

* `polyDeriv δ`：`∑ aₙ Xⁿ ↦ ∑ (δ aₙ) Xⁿ`；
* `ratFuncNq δ p q = polyDeriv δ p * q - p * polyDeriv δ q`：商法则分子；
* `ratFuncDerivFun δ`：用 `RatFunc.liftOn'` 定义，良定义性来自
  `ratFuncNq δ (a p) (a q) = a² · ratFuncNq δ p q`；
* `ratFuncDerivation δ : Derivation ℤ (RatFunc M) (RatFunc M)`，附
  `algebraMap`、`X` 上的取值。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace RatFuncDiff

open Polynomial
open RatFuncDeriv

variable {M : Type*} [Field M]

/-! ## 多项式上的系数导数 -/

/-- 系数方向的导数：`∑ aₙ Xⁿ ↦ ∑ (δ aₙ) Xⁿ`。 -/
noncomputable def polyDeriv (δ : Derivation ℤ M M) (p : M[X]) : M[X] :=
  p.sum fun n a => Polynomial.monomial n (δ a)

theorem polyDeriv_coeff (δ : Derivation ℤ M M) (p : M[X]) (n : ℕ) :
    (polyDeriv δ p).coeff n = δ (p.coeff n) := by
  rw [polyDeriv, Polynomial.coeff_sum, Polynomial.sum_def]
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.coeff_monomial_same]
  · intro b _ hbn
    exact Polynomial.coeff_monomial_of_ne _ hbn.symm
  · intro hn
    have h0 : p.coeff n = 0 := by
      by_contra hc
      exact hn (Polynomial.mem_support_iff.mpr hc)
    rw [h0, Polynomial.coeff_monomial_same]
    exact map_zero δ

theorem polyDeriv_zero (δ : Derivation ℤ M M) : polyDeriv δ (0 : M[X]) = 0 := by
  ext n
  simp only [polyDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_zero]
  exact map_zero δ

theorem polyDeriv_add (δ : Derivation ℤ M M) (p q : M[X]) :
    polyDeriv δ (p + q) = polyDeriv δ p + polyDeriv δ q := by
  ext n
  simp only [polyDeriv_coeff, Polynomial.coeff_add, map_add]

theorem polyDeriv_C (δ : Derivation ℤ M M) (a : M) :
    polyDeriv δ (Polynomial.C a) = Polynomial.C (δ a) := by
  ext n
  rw [polyDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem polyDeriv_one (δ : Derivation ℤ M M) : polyDeriv δ (1 : M[X]) = 0 := by
  rw [← Polynomial.C_1, polyDeriv_C, Derivation.map_one_eq_zero, Polynomial.C_0]

theorem polyDeriv_X (δ : Derivation ℤ M M) : polyDeriv δ (Polynomial.X : M[X]) = 0 := by
  ext n
  rw [polyDeriv_coeff, Polynomial.coeff_zero]
  have h : (Polynomial.X : M[X]).coeff n = if n = 1 then 1 else 0 := by
    rw [Polynomial.X, Polynomial.coeff_monomial_apply]
    by_cases hn : n = 1
    · rw [if_pos hn.symm, if_pos hn]
    · rw [if_neg (fun h => hn h.symm), if_neg hn]
  rw [h]
  by_cases hn : n = 1
  · simp [hn, Derivation.map_one_eq_zero]
  · simp [hn]

theorem polyDeriv_mul (δ : Derivation ℤ M M) (p q : M[X]) :
    polyDeriv δ (p * q) = polyDeriv δ p * q + p * polyDeriv δ q := by
  ext n
  calc (polyDeriv δ (p * q)).coeff n
      = δ ((p * q).coeff n) := polyDeriv_coeff δ (p * q) n
    _ = δ (∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2) := by
        rw [Polynomial.coeff_mul]
    _ = ∑ x ∈ Finset.antidiagonal n, δ (p.coeff x.1 * q.coeff x.2) := map_sum δ _ _
    _ = ∑ x ∈ Finset.antidiagonal n,
          (δ (p.coeff x.1) * q.coeff x.2 + p.coeff x.1 * δ (q.coeff x.2)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
    _ = (∑ x ∈ Finset.antidiagonal n, δ (p.coeff x.1) * q.coeff x.2) +
          ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * δ (q.coeff x.2) :=
        Finset.sum_add_distrib
    _ = (polyDeriv δ p * q + p * polyDeriv δ q).coeff n := by
        rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
        congr 1
        · exact Finset.sum_congr rfl fun x _ => by rw [polyDeriv_coeff]
        · exact Finset.sum_congr rfl fun x _ => by rw [polyDeriv_coeff]

/-! ## 有理函数域上的延拓 -/

/-- 商法则的分子：`(polyDeriv p) q - p (polyDeriv q)`。 -/
noncomputable def ratFuncNq (δ : Derivation ℤ M M) (p q : M[X]) : M[X] :=
  polyDeriv δ p * q - p * polyDeriv δ q

theorem ratFuncNq_mul (δ : Derivation ℤ M M) (p q a : M[X]) (hq : q ≠ 0) (ha : a ≠ 0) :
    ratFuncNq δ (a * p) (a * q) = a ^ 2 * ratFuncNq δ p q := by
  unfold ratFuncNq
  rw [polyDeriv_mul, polyDeriv_mul]
  ring

/-- 有理函数上的候选导数：`p/q ↦ ((polyDeriv p) q - p (polyDeriv q)) / q²`。 -/
noncomputable def ratFuncDerivFun (δ : Derivation ℤ M M) (x : RatFunc M) : RatFunc M :=
  x.liftOn' (fun p q => RatFunc.mk (ratFuncNq δ p q) (q ^ 2))
    (by
      intro p q a hq ha
      rw [ratFuncNq_mul δ p q a hq ha]
      rw [RatFunc.mk_eq_mk]
      · ring
      · exact pow_ne_zero 2 (mul_ne_zero ha hq)
      · exact pow_ne_zero 2 hq)

theorem ratFuncDerivFun_mk (δ : Derivation ℤ M M) (p q : M[X]) (_hq : q ≠ 0) :
    ratFuncDerivFun δ (RatFunc.mk p q) = RatFunc.mk (ratFuncNq δ p q) (q ^ 2) := by
  unfold ratFuncDerivFun
  rw [RatFunc.liftOn'_mk (f := fun p q => RatFunc.mk (ratFuncNq δ p q) (q ^ 2))]
  intro p
  unfold ratFuncNq
  simp [polyDeriv_zero]

theorem ratFuncDerivFun_zero (δ : Derivation ℤ M M) : ratFuncDerivFun δ 0 = 0 := by
  have h : (0 : RatFunc M) = RatFunc.mk 0 1 := by
    rw [RatFunc.mk_one, map_zero]
  rw [h, ratFuncDerivFun_mk δ 0 1 one_ne_zero]
  unfold ratFuncNq
  simp [polyDeriv_zero]

theorem ratFuncDerivFun_add (δ : Derivation ℤ M M) (x y : RatFunc M) :
    ratFuncDerivFun δ (x + y) = ratFuncDerivFun δ x + ratFuncDerivFun δ y := by
  induction x using RatFunc.induction_on' with
  | _pq p q hq =>
    induction y using RatFunc.induction_on' with
    | _pq p' q' hq' =>
      have hqq' : q * q' ≠ 0 := mul_ne_zero hq hq'
      have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
      have hq'2 : q' ^ 2 ≠ 0 := pow_ne_zero 2 hq'
      have key : RatFunc.mk p q + RatFunc.mk p' q' =
          RatFunc.mk (p * q' + p' * q) (q * q') := ratFuncMk_add p q p' q' hq hq'
      have key2 : RatFunc.mk (ratFuncNq δ p q) (q ^ 2) +
            RatFunc.mk (ratFuncNq δ p' q') (q' ^ 2) =
          RatFunc.mk (ratFuncNq δ p q * q' ^ 2 + ratFuncNq δ p' q' * q ^ 2) (q ^ 2 * q' ^ 2) :=
        ratFuncMk_add (ratFuncNq δ p q) (q ^ 2) (ratFuncNq δ p' q') (q' ^ 2) hq2 hq'2
      rw [key, ratFuncDerivFun_mk δ _ _ hqq', ratFuncDerivFun_mk δ _ _ hq,
        ratFuncDerivFun_mk δ _ _ hq', key2]
      unfold ratFuncNq
      rw [RatFunc.mk_eq_mk]
      · simp only [polyDeriv_mul, polyDeriv_add]
        ring
      · exact pow_ne_zero 2 hqq'
      · exact mul_ne_zero hq2 hq'2

theorem ratFuncDerivFun_mul (δ : Derivation ℤ M M) (x y : RatFunc M) :
    ratFuncDerivFun δ (x * y) =
      x * ratFuncDerivFun δ y + y * ratFuncDerivFun δ x := by
  induction x using RatFunc.induction_on' with
  | _pq p q hq =>
    induction y using RatFunc.induction_on' with
    | _pq p' q' hq' =>
      have hqq' : q * q' ≠ 0 := mul_ne_zero hq hq'
      have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
      have hq'2 : q' ^ 2 ≠ 0 := pow_ne_zero 2 hq'
      have key : RatFunc.mk p q * RatFunc.mk p' q' =
          RatFunc.mk (p * p') (q * q') := ratFuncMk_mul p q p' q' hq hq'
      have hy : RatFunc.mk p q * RatFunc.mk (ratFuncNq δ p' q') (q' ^ 2) =
          RatFunc.mk (p * ratFuncNq δ p' q') (q * q' ^ 2) := ratFuncMk_mul p q _ _ hq hq'2
      have hx : RatFunc.mk p' q' * RatFunc.mk (ratFuncNq δ p q) (q ^ 2) =
          RatFunc.mk (p' * ratFuncNq δ p q) (q' * q ^ 2) := ratFuncMk_mul p' q' _ _ hq' hq2
      have hsum : RatFunc.mk (p * ratFuncNq δ p' q') (q * q' ^ 2) +
            RatFunc.mk (p' * ratFuncNq δ p q) (q' * q ^ 2) =
          RatFunc.mk
            (p * ratFuncNq δ p' q' * (q' * q ^ 2) + p' * ratFuncNq δ p q * (q * q' ^ 2))
            ((q * q' ^ 2) * (q' * q ^ 2)) :=
        ratFuncMk_add _ _ _ _ (mul_ne_zero hq hq'2) (mul_ne_zero hq' hq2)
      rw [key, ratFuncDerivFun_mk δ _ _ hqq', ratFuncDerivFun_mk δ _ _ hq,
        ratFuncDerivFun_mk δ _ _ hq', hy, hx, hsum]
      unfold ratFuncNq
      rw [RatFunc.mk_eq_mk]
      · simp only [polyDeriv_mul]
        ring
      · exact pow_ne_zero 2 hqq'
      · exact mul_ne_zero (mul_ne_zero hq hq'2) (mul_ne_zero hq' hq2)

/-- `RatFunc M` 上延拓 `δ` 并杀死 `X` 的导子。 -/
noncomputable def ratFuncDerivation (δ : Derivation ℤ M M) :
    Derivation ℤ (RatFunc M) (RatFunc M) where
  toFun := ratFuncDerivFun δ
  map_add' := ratFuncDerivFun_add δ
  map_smul' := fun n x => by
    let F : RatFunc M →+ RatFunc M :=
      { toFun := ratFuncDerivFun δ
        map_zero' := ratFuncDerivFun_zero δ
        map_add' := ratFuncDerivFun_add δ }
    have h : F (n • x) = n • F x := AddMonoidHom.map_zsmul F n x
    have h2 : F (↑n * x) = ↑n * F x := by
      simpa only [zsmul_eq_mul] using h
    have hz : (algebraMap ℤ (RatFunc M)) n = (n : RatFunc M) := map_intCast _ n
    simp only [Algebra.smul_def, hz, RingHom.id_apply, zsmul_eq_mul]
    exact h2
  map_one_eq_zero' := by
    have h1 : (1 : RatFunc M) = RatFunc.mk 1 1 := by rw [RatFunc.mk_one, map_one]
    change ratFuncDerivFun δ (1 : RatFunc M) = 0
    rw [h1, ratFuncDerivFun_mk δ 1 1 one_ne_zero]
    unfold ratFuncNq
    have h : polyDeriv δ (1 : M[X]) * 1 - (1 : M[X]) * polyDeriv δ (1 : M[X]) = 0 := by
      rw [polyDeriv_one]
      ring
    rw [h]
    simp
  leibniz' := fun a b => by
    change ratFuncDerivFun δ (a * b) = a • ratFuncDerivFun δ b + b • ratFuncDerivFun δ a
    rw [ratFuncDerivFun_mul δ a b]
    simp only [smul_eq_mul]

theorem ratFuncDerivation_X (δ : Derivation ℤ M M) :
    ratFuncDerivation δ (RatFunc.X (K := M)) = 0 := by
  change ratFuncDerivFun δ (RatFunc.X (K := M)) = 0
  have hX : RatFunc.X (K := M) = RatFunc.mk (Polynomial.X : M[X]) (1 : M[X]) :=
    (RatFunc.mk_one (Polynomial.X)).symm
  rw [hX, ratFuncDerivFun_mk δ (Polynomial.X) 1 one_ne_zero]
  unfold ratFuncNq
  have h : polyDeriv δ (Polynomial.X : M[X]) * 1 -
      (Polynomial.X : M[X]) * polyDeriv δ (1 : M[X]) = 0 := by
    rw [polyDeriv_X, polyDeriv_one]
    ring
  rw [h]
  simp

theorem ratFuncDerivation_algebraMap (δ : Derivation ℤ M M) (a : M) :
    ratFuncDerivation δ (algebraMap M (RatFunc M) a) = algebraMap M (RatFunc M) (δ a) := by
  have hC : algebraMap M (RatFunc M) a =
      RatFunc.mk (Polynomial.C a) (1 : M[X]) := by
    rw [RatFunc.mk_one]
    exact (RingHom.congr_fun RatFunc.algebraMap_comp_C a).symm
  change ratFuncDerivFun δ (algebraMap M (RatFunc M) a) = algebraMap M (RatFunc M) (δ a)
  rw [hC, ratFuncDerivFun_mk δ (Polynomial.C a) 1 one_ne_zero]
  unfold ratFuncNq
  have h1 : polyDeriv δ (Polynomial.C a) * 1 -
      Polynomial.C a * polyDeriv δ (1 : M[X]) = Polynomial.C (δ a) := by
    rw [polyDeriv_C, polyDeriv_one]
    ring
  rw [h1]
  rw [show (1 : M[X]) ^ 2 = 1 from by ring, RatFunc.mk_one]
  exact RingHom.congr_fun RatFunc.algebraMap_comp_C (δ a)

end RatFuncDiff

end FormalDerivativeSchanuel
