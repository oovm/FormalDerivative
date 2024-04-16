import FormalDerivative.Algebra.MonoidAlgebra
import FormalDerivative.Algebra.Differentiation
import FormalDerivative.Relations.StableIdeal
import FormalDerivative.Relations.QuotientDerivation

/-!
# F₁ 基座上的费马关系与加权 Euler 形式导数

本文件不使用 mathlib 的 Mason–Stothers，而是在 F₁ 基座（自由交换幺半群的代数）上
直接检验形式导数路线：

* 载体是 `MonoidAlgebra R (Multiplicative (Fin 3 →₀ ℕ))`，即三变量自由交换乘法对象；
* 形式导数取项目自己的 `weightedDerivation`，权重为线性权重 `w(e) = Σ e_i α_i`；
* 费马关系 `R = x^n + y^n - z^n`。

当三个权重都等于 `λ` 时，`δ(R) = n λ • R`：
关系理想确实稳定，导子可以下降到商，但对任意 `λ` 都成立。
也就是说，“找到相容导子”这一步没有排除任何解，导后关系只是原关系的倍数。
这正是先把形式导数放在 F₁ 基座上会得到的结果，也是下一步必须引入
非退化信息或高阶结构的理由。
-/

namespace FormalDerivative

namespace FermatF1

open MonoidAlgebra

variable {R : Type*} [CommRing R]

/-- 三变量自由交换幺半群：指数向量 `Fin 3 →₀ ℕ`。 -/
abbrev Exp : Type := Multiplicative (Fin 3 →₀ ℕ)

/-- 单变量基向量。 -/
noncomputable def var (i : Fin 3) : MonoidAlgebra R Exp :=
  MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1

/-- 线性权重 `w(e) = Σ_i e_i * α_i`。 -/
def linearWeight (α : Fin 3 → R) (e : Exp) : R :=
  ∑ i : Fin 3, (e.toAdd i : R) * α i

/-- 线性权重在乘法上是加性的，因此对应一个形式导数。 -/
theorem linearWeight_mul (α : Fin 3 → R) (e₁ e₂ : Exp) :
    linearWeight α (e₁ * e₂) = linearWeight α e₁ + linearWeight α e₂ := by
  simp [linearWeight, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

/-- F₁ 基座上的加权 Euler 形式导数。 -/
noncomputable def delta (α : Fin 3 → R) : WeightedEnd R Exp :=
  weightedDerivation (linearWeight α)

/-- 加权 Euler 形式导数是导子。 -/
theorem delta_isDerivation (α : Fin 3 → R) :
    IsDerivation (fun f => delta α f) :=
  { map_add := fun f g => map_add _ f g
    map_mul := weightedDerivation_leibniz _ (linearWeight_mul α) }

/-- 变量上的取值：`δ(x_i) = α_i · x_i`。 -/
theorem delta_var (α : Fin 3 → R) (i : Fin 3) :
    delta α (var (R := R) i) = α i • var (R := R) i := by
  simp only [delta, var, weightedDerivation_single, one_mul]
  rw [MonoidAlgebra.smul_single]
  congr 1
  rw [linearWeight, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- 幂法则：`δ(x_i ^ (n+1)) = ((n+1) α_i) • x_i ^ (n+1)`。 -/
theorem delta_var_pow_succ (α : Fin 3 → R) (i : Fin 3) (n : ℕ) :
    delta α (var (R := R) i ^ (n + 1)) =
      (((n + 1 : ℕ) : R) * α i) • var (R := R) i ^ (n + 1) := by
  rw [(delta_isDerivation α).map_pow_succ (var (R := R) i) n, delta_var]
  rw [pow_succ]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rw [show (((n + 1 : ℕ) : MonoidAlgebra R Exp)) =
      algebraMap R (MonoidAlgebra R Exp) ((n + 1 : ℕ) : R) from (map_natCast _ _).symm]
  ring

/-- 费马关系 `x^n + y^n - z^n`。 -/
noncomputable def fermatRelation (n : ℕ) : MonoidAlgebra R Exp :=
  var (R := R) 0 ^ n + var (R := R) 1 ^ n - var (R := R) 2 ^ n

/-- 幂在形式导数下的取值。 -/
theorem delta_pow_eq (α : Fin 3 → R) (i : Fin 3) :
    ∀ n : ℕ, delta α (var (R := R) i ^ n) =
      ((n : R) * α i) • var (R := R) i ^ n
  | 0 => by
      rw [pow_zero, (delta_isDerivation α).map_one]
      simp
  | n + 1 => delta_var_pow_succ α i n

/-- 等权重时，形式导数把费马关系送到自身的倍数。 -/
theorem delta_fermat (n : ℕ) (lam : R) :
    delta (fun _ : Fin 3 => lam) (fermatRelation (R := R) n) =
      ((n : R) * lam) • fermatRelation (R := R) n := by
  unfold fermatRelation
  rw [map_sub, map_add, delta_pow_eq, delta_pow_eq, delta_pow_eq]
  rw [smul_sub, smul_add]

/-- 费马关系理想在等权重 Euler 导子下稳定，对任意 `lam` 都成立。 -/
theorem fermatRelation_stable (n : ℕ) (lam : R) :
    IdealStable (fun f => delta (fun _ : Fin 3 => lam) f)
      (Ideal.span {fermatRelation (R := R) n}) := by
  rw [idealStable_span_singleton_iff (D := fun f => delta (fun _ : Fin 3 => lam) f)
    (delta_isDerivation _) (fermatRelation (R := R) n)]
  rw [delta_fermat]
  rw [Ideal.mem_span_singleton]
  exact ⟨algebraMap R (MonoidAlgebra R Exp) ((n : R) * lam), by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]⟩

/-- 稳定关系上的商导子：形式导数下降到费马关系商。 -/
noncomputable def fermatQuotientDerivation (n : ℕ) (lam : R) :
    (MonoidAlgebra R Exp) ⧸ Ideal.span {fermatRelation (R := R) n} →
      (MonoidAlgebra R Exp) ⧸ Ideal.span {fermatRelation (R := R) n} :=
  quotientDerivation _ _ (delta_isDerivation _) (fermatRelation_stable n lam)

/-- 商导子仍是导子。 -/
theorem fermatQuotientDerivation_isDerivation (n : ℕ) (lam : R) :
    IsDerivation (fermatQuotientDerivation (R := R) n lam) :=
  quotientDerivation_isDerivation _ _ _ _

end FermatF1

end FormalDerivative
