import FormalDerivative.Relations.QuotientDerivation
import FormalDerivative.Relations.StableIdeal
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# 费马曲线的坐标环与切向导子

本文件先完成 F4 的多项式/坐标环部分。费马曲线

`C_n : u^n + v^n = 1`

的坐标环取 `K[u,v] / (u^n + v^n - 1)`。在多项式环上取清除分母后的切向导子

`D(u) = v^(n-1)`，`D(v) = -u^(n-1)`。

于是 `D(u^n + v^n - 1) = 0`，关系理想稳定，导子可下降到商环。
Wronskian 满足

`W = u D(v) - v D(u) = -(u^n + v^n) = -1 - (u^n + v^n - 1)`，

即在商环中 `W = -1`。

本文件尚未证明坐标环是整域、`u,v` 非常数，也未取分式域；这些是 F4 的下一步。
-/

namespace FormalDerivative

open MvPolynomial

variable (K : Type*) [Field K]

/-- 费马曲线 `u^n + v^n = 1` 的关系多项式。 -/
noncomputable def curveRelation (n : ℕ) : MvPolynomial (Fin 2) K :=
  X 0 ^ n + X 1 ^ n - 1

/-- 清除分母后的切向导子：`D(u) = v^(n-1)`，`D(v) = -u^(n-1)`。 -/
noncomputable def curveDerivation (n : ℕ) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  MvPolynomial.mkDerivation (R := K) (σ := Fin 2) (A := MvPolynomial (Fin 2) K) fun i =>
    if i = 0 then X 1 ^ (n - 1) else -(X 0 ^ (n - 1))

/-- 切向导子在 `u` 上的取值。 -/
@[simp]
theorem curveDerivation_X0 (n : ℕ) :
    curveDerivation K n (X 0) = X 1 ^ (n - 1) := by
  simp [curveDerivation]

/-- 切向导子在 `v` 上的取值。 -/
@[simp]
theorem curveDerivation_X1 (n : ℕ) :
    curveDerivation K n (X 1) = -(X 0 ^ (n - 1)) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [curveDerivation, h]

/-- 切向导子杀死费马关系。 -/
theorem curveDerivation_relation (n : ℕ) :
    curveDerivation K n (curveRelation K n) = 0 := by
  unfold curveRelation
  rw [map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
    curveDerivation_X0, curveDerivation_X1, (curveDerivation K n).map_one_eq_zero]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-- Wronskian `u D(v) - v D(u)`。 -/
noncomputable def curveWronskian (n : ℕ) : MvPolynomial (Fin 2) K :=
  X 0 * curveDerivation K n (X 1) - X 1 * curveDerivation K n (X 0)

/-- 在曲线上，Wronskian 等于 `-(u^n + v^n)`。 -/
theorem curveWronskian_eq (n : ℕ) (hn : 1 ≤ n) :
    curveWronskian K n = -(X 0 ^ n + X 1 ^ n) := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have h1 : X 0 * curveDerivation K n (X 1) = -(X 0 ^ n) := by
    rw [curveDerivation_X1, mul_neg, ← pow_succ', hn']
  have h2 : X 1 * curveDerivation K n (X 0) = X 1 ^ n := by
    rw [curveDerivation_X0, ← pow_succ', hn']
  unfold curveWronskian
  rw [h1, h2]
  ring

/-- Wronskian 与关系多项式的关系：`W + 1 = -(u^n + v^n - 1)`。 -/
theorem curveWronskian_add_one (n : ℕ) (hn : 1 ≤ n) :
    curveWronskian K n + 1 = -curveRelation K n := by
  rw [curveWronskian_eq K n hn, curveRelation]
  ring

/-- `curveDerivation` 接入项目统一的 `IsDerivation` 接口。 -/
theorem curveDerivation_isDerivation (n : ℕ) :
    IsDerivation (fun f => curveDerivation K n f) where
  map_add f g := (curveDerivation K n).map_add f g
  map_mul f g := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring_nf

/-- 费马关系理想在切向导子下稳定。 -/
theorem curveRelation_stable (n : ℕ) :
    IdealStable (fun f => curveDerivation K n f)
      (Ideal.span {curveRelation K n}) := by
  rw [idealStable_span_singleton_iff (D := fun f => curveDerivation K n f)
    (curveDerivation_isDerivation K n)]
  rw [curveDerivation_relation K n]
  exact Ideal.zero_mem _

/-- 费马曲线坐标环上的切向导子。 -/
noncomputable def curveQuotientDerivation (n : ℕ) :
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K n}) →
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K n}) :=
  quotientDerivation _ _ (curveDerivation_isDerivation K n)
    (curveRelation_stable K n)

/-- 商环上的切向导子仍是导子。 -/
theorem curveQuotientDerivation_isDerivation (n : ℕ) :
    IsDerivation (curveQuotientDerivation K n) :=
  quotientDerivation_isDerivation _ _ _ _

/-- 在 `(u,v) = (1,0)` 处的求值同态；该点在费马曲线上。 -/
noncomputable def curveEval : MvPolynomial (Fin 2) K →+* K :=
  MvPolynomial.eval fun i => if i = 0 then 1 else 0

/-- 求值在 `u` 上为 `1`。 -/
@[simp]
theorem curveEval_X0 : curveEval K (X 0) = 1 := by
  simp [curveEval]

/-- 求值在 `v` 上为 `0`。 -/
@[simp]
theorem curveEval_X1 : curveEval K (X 1) = 0 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [curveEval, h]

/-- 关系多项式在 `(1,0)` 处取值为零。 -/
theorem curveEval_relation (n : ℕ) (hn : 1 ≤ n) :
    curveEval K (curveRelation K n) = 0 := by
  unfold curveRelation
  rw [map_sub, map_add, map_pow, map_pow, curveEval_X0, curveEval_X1, map_one]
  rw [one_pow, zero_pow (by omega)]
  norm_num

/-- 费马关系真理想不是全集：坐标环商非平凡。 -/
theorem curveRelation_span_ne_top (n : ℕ) (hn : 1 ≤ n) :
    Ideal.span {curveRelation K n} ≠ ⊤ := by
  intro htop
  let kerEval : Ideal (MvPolynomial (Fin 2) K) := Ideal.comap (curveEval K) ⊥
  have hR : curveRelation K n ∈ kerEval := by
    dsimp [kerEval]
    change curveEval K (curveRelation K n) ∈ (⊥ : Ideal K)
    rw [curveEval_relation K n hn]
    exact Ideal.zero_mem _
  have hle : Ideal.span {curveRelation K n} ≤ kerEval := by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hR
  have h1span : (1 : MvPolynomial (Fin 2) K) ∈ Ideal.span {curveRelation K n} := by
    rw [htop]
    exact Submodule.mem_top
  have h1ker : (1 : MvPolynomial (Fin 2) K) ∈ kerEval := hle h1span
  have hv : curveEval K (1 : MvPolynomial (Fin 2) K) = 0 := by
    have hmem : curveEval K (1 : MvPolynomial (Fin 2) K) ∈ (⊥ : Ideal K) := by
      simpa [kerEval] using h1ker
    simpa using hmem
  rw [map_one] at hv
  exact one_ne_zero hv

/-- 费马曲线坐标环商非平凡。 -/
theorem curveQuotient_nontrivial (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K n}) :=
  Ideal.Quotient.nontrivial_iff.mpr (curveRelation_span_ne_top K n hn)

/-- `W` 在坐标环商中的像为 `-1`。 -/
theorem curveWronskian_quotient_eq_neg_one (n : ℕ) (hn : 1 ≤ n) :
    Ideal.Quotient.mk (Ideal.span {curveRelation K n}) (curveWronskian K n) = -1 := by
  have h : curveWronskian K n = -1 + (-curveRelation K n) := by
    rw [← curveWronskian_add_one K n hn]
    ring
  rw [h, map_add, map_neg, map_neg, map_one]
  have hzero : Ideal.Quotient.mk (Ideal.span {curveRelation K n}) (curveRelation K n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp [hzero]

/-- `W` 在坐标环商中非零。 -/
theorem curveWronskian_quotient_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    Ideal.Quotient.mk (Ideal.span {curveRelation K n}) (curveWronskian K n) ≠ 0 := by
  haveI := curveQuotient_nontrivial K n hn
  rw [curveWronskian_quotient_eq_neg_one K n hn]
  exact neg_ne_zero.mpr one_ne_zero

/-- `W` 在坐标环商中可逆。 -/
theorem curveWronskian_quotient_isUnit (n : ℕ) (hn : 1 ≤ n) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {curveRelation K n}) (curveWronskian K n)) := by
  rw [curveWronskian_quotient_eq_neg_one K n hn]
  rw [isUnit_iff_exists_inv]
  exact ⟨-1, by ring⟩

end FormalDerivative
