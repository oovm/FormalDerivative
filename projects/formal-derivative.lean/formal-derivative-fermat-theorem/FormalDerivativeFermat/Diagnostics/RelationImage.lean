import FormalDerivativeFermat.Foundations.StabilityCharacterization
import FormalDerivativeFermat.Problem.Statements

/-!
# 关系像诊断：稳定、逃逸与点值检测

本文件把三种不同的“关系像”命题分开：

* 等权 Euler 导子满足 `δ(R) = nλ • R`，关系理想稳定，导子可下降到商；
* 非等权导子可能使 `δ(R) ∉ (R)`，此时它不能直接下降，但这不推出无解；
* 在某个点赋值 `φ` 下，`φ(R) = 0` 而 `φ(δR) ≠ 0`，说明该环境导子与
  这个解点不相容，但这同样不推出解不存在。

具体见证取 `δ(X) = X`、`δ(Y) = δ(Z) = 0`，在 `r^n = 2` 的域中代入
`(1, 1, r)`：`R = 0` 而 `δR = n ≠ 0`，同时 `(1, 1, r)` 是真正的非零解。
因此逃逸是分支证书，不是排除解的必要条件。
-/

namespace FormalDerivative

namespace FermatF1

open MonoidAlgebra

variable {R : Type*} [CommRing R]

/-- 只对 `x` 求导的线性权重 `(1, 0, 0)`。 -/
def unitX : Fin 3 → R := fun i => if i = 0 then 1 else 0

/-- `unitX` 在 `0` 处取值 `1`。 -/
@[simp]
theorem unitX_zero : unitX (R := R) 0 = 1 := by
  simp [unitX]

/-- `unitX` 在 `1` 处取值 `0`。 -/
@[simp]
theorem unitX_one : unitX (R := R) 1 = 0 := by
  have h : (1 : Fin 3) ≠ 0 := by decide
  simp [unitX, h]

/-- `unitX` 在 `2` 处取值 `0`。 -/
@[simp]
theorem unitX_two : unitX (R := R) 2 = 0 := by
  have h : (2 : Fin 3) ≠ 0 := by decide
  simp [unitX, h]

/-- 只对 `x` 求导时，费马关系的像为 `n • x^n`。 -/
theorem deltaX_fermatRelation (n : ℕ) :
    delta (unitX (R := R)) (fermatRelation (R := R) n) =
      (n : R) • var (R := R) 0 ^ n := by
  unfold fermatRelation
  rw [map_sub, map_add, delta_pow_eq, delta_pow_eq, delta_pow_eq]
  rw [unitX_zero, unitX_one, unitX_two]
  simp

/-- 只对 `x` 求导时，`δ(R)` 不在关系理想内（`(n : R) ≠ 0`）。 -/
theorem deltaX_fermatRelation_not_mem {n : ℕ} (hn : n ≠ 0) (hnR : (n : R) ≠ 0) :
    delta (unitX (R := R)) (fermatRelation (R := R) n) ∉
      Ideal.span {fermatRelation (R := R) n} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨h, hh⟩ := hmem
  rw [mul_comm] at hh
  have h1 : (0 : R) = h.coeff 1 := by
    have := congrArg (fun f => f.coeff (monomial 1 n)) hh
    rw [coeff_mul_fermatRelation h hn 1,
      coeff_delta_fermatRelation (unitX (R := R)) hn 1] at this
    simpa using this
  have h0 : (n : R) = h.coeff 1 := by
    have := congrArg (fun f => f.coeff (monomial 0 n)) hh
    rw [coeff_mul_fermatRelation h hn 0,
      coeff_delta_fermatRelation (unitX (R := R)) hn 0] at this
    simpa using this
  exact hnR (h0.trans h1.symm)

namespace PointEval

/-- 把 `x, y, z` 代入三个变量的单项式幺半群同态。 -/
noncomputable def pointMonoidHom {K : Type*} [Field K] (x : Fin 3 → K) : Exp →* K where
  toFun e := ∏ i : Fin 3, x i ^ (e.toAdd i)
  map_one' := by
    simp
  map_mul' e₁ e₂ := by
    simp [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

/-- 三变量点赋值 `x ↦ x 0`、`y ↦ x 1`、`z ↦ x 2`。 -/
noncomputable def pointEval {K : Type*} [Field K] (x : Fin 3 → K) :
    MonoidAlgebra K Exp →ₐ[K] K :=
  MonoidAlgebra.lift K K Exp (pointMonoidHom x)

/-- 点赋值在变量上的取值。 -/
@[simp]
theorem pointEval_var {K : Type*} [Field K] (x : Fin 3 → K) (i : Fin 3) :
    pointEval x (var (R := K) i) = x i := by
  unfold pointEval var
  rw [MonoidAlgebra.lift_single]
  simp only [one_smul]
  change (∏ j : Fin 3, x j ^ (Finsupp.single i 1) j) = x i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- 点赋值把费马关系送到坐标表达式。 -/
theorem pointEval_fermatRelation {K : Type*} [Field K] (x : Fin 3 → K) (n : ℕ) :
    pointEval x (fermatRelation (R := K) n) =
      x 0 ^ n + x 1 ^ n - x 2 ^ n := by
  unfold fermatRelation
  rw [map_sub, map_add]
  simp [pointEval_var]

/-- 点赋值把 `δ(R)` 送到 `n · x^n`。 -/
theorem pointEval_deltaX {K : Type*} [Field K] (x : Fin 3 → K) {n : ℕ} :
    pointEval x (delta (unitX (R := K)) (fermatRelation (R := K) n)) =
      (n : K) * x 0 ^ n := by
  rw [deltaX_fermatRelation, map_smul, map_pow, pointEval_var]
  simp

end PointEval

open PointEval

/-- 逃逸但有解：`δ(R) ∉ (R)`，且在 `(1,1,r)` 处 `R = 0`、`δR = n ≠ 0`。 -/
theorem escape_point_witness {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0)
    (hnK : (n : K) ≠ 0) {r : K} (hr0 : r ≠ 0) (hr : r ^ n = 2) :
    delta (unitX (R := K)) (fermatRelation (R := K) n) ∉
        Ideal.span {fermatRelation (R := K) n} ∧
      pointEval ![1, 1, r] (fermatRelation (R := K) n) = 0 ∧
      pointEval ![1, 1, r]
        (delta (unitX (R := K)) (fermatRelation (R := K) n)) = (n : K) ∧
      FermatTriple n (1 : K) 1 r := by
  refine ⟨deltaX_fermatRelation_not_mem hn hnK, ?_, ?_, ?_⟩
  · rw [pointEval_fermatRelation]
    simp [hr]
    norm_num
  · rw [pointEval_deltaX _]
    simp
  · exact ⟨one_ne_zero, one_ne_zero, hr0, by
      simpa [one_add_one_eq_two] using hr.symm⟩

end FermatF1

end FormalDerivative
