import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic

/-!
# 扩域与范数：两条相反方向的读数比较

对 Dedekind 整环扩张 `S/R`，本模块形式化向上延拓的读数比较：

    v_w(x · 𝓞_S) = e(w/v) · v_v(x)        （x ∈ R，w 是 v 上的素理想）

`ramification_mul_emultiplicity_span` 证明：主理想的延拓中，`w` 的重数等于
`v` 的重数乘以分歧指数。这正是 `v_P(x) = e(P/p) v_p(x)` 的理想层核心。

向下取范数的一侧，Mathlib 提供

    relNorm R P = p ^ f(P/p)        （P/p 可分，P、p 极大）

`inertiaDeg_eq_emultiplicity_relNorm` 的完整形式需要扩域的分式域之间的
`Algebra` 结构与可分实例；本包当前快照的类型类实例路径与它不一致，
故此处只把它保留为精确接口（见模块末的说明），不写半吊子证明。

## `ℚ(i)/ℚ` 对照

- `2 = (-i) · (1+i)^2`：分歧，`e = 2`；
- `5 = (2+i)(2-i)`：分裂，两个素理想各范数 `5`；
- `3` 在 `ℤ[i]` 中仍是素元：惰性，剩余次数为 `2`。

`(2+i)` 与 `(2-i)` 是不同素理想但元素范数相同，这为 ζ 模块的
“保留理想符号 vs 只保留整数范数”提供了具体碰撞。
-/

namespace FormalDerivativeParity

open Ideal Zsqrtd

section Ramification

variable {R S : Type*}
variable [CommRing R] [IsDedekindDomain R]
variable [CommRing S] [IsDedekindDomain S] [Algebra R S] [FaithfulSMul R S]

/-- 向上延拓：主理想的延拓中，`w` 的重数是 `v` 的重数乘以分歧指数。 -/
theorem ramification_mul_emultiplicity_span {x : R} (hx : x ≠ 0)
    {v : Ideal R} {w : Ideal S} (hv : Irreducible v) (hw : Irreducible w) (hw_bot : w ≠ ⊥)
    [w.LiesOver v] :
    emultiplicity w (Ideal.span {(algebraMap R S) x}) =
      v.ramificationIdx' w * emultiplicity v (Ideal.span {x}) := by
  have hx' : Ideal.span {x} ≠ ⊥ := by
    intro h
    exact hx ((Ideal.span_singleton_eq_bot).mp h)
  have hmap : Ideal.map (algebraMap R S) (Ideal.span {x})
      = Ideal.span {(algebraMap R S) x} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h := IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (I := Ideal.span {x}) (v := v) (w := w) hx' hv hw hw_bot
  rwa [hmap] at h

end Ramification

section GaussianExample

/-- `2 = (-i) · (1+i)^2`。 -/
theorem gaussian_two_eq :
    (2 : GaussianInt) = (-(Zsqrtd.sqrtd)) * (1 + Zsqrtd.sqrtd) ^ 2 := by
  ext <;> simp [pow_two]

/-- `5 = (2+i)(2-i)`。 -/
theorem gaussian_five_eq :
    (5 : GaussianInt) = (2 + Zsqrtd.sqrtd) * (2 - Zsqrtd.sqrtd) := by
  ext <;> simp

/-- `(2+i)` 的范数为 `5`。 -/
theorem gaussian_norm_two_add_i : (2 + Zsqrtd.sqrtd : GaussianInt).norm = 5 := by
  simp [Zsqrtd.norm]

/-- `(2-i)` 的范数为 `5`。 -/
theorem gaussian_norm_two_sub_i : (2 - Zsqrtd.sqrtd : GaussianInt).norm = 5 := by
  simp [Zsqrtd.norm]

/-- `3` 在 `ℤ[i]` 中仍是素元（惰性）。 -/
theorem gaussian_three_prime : Prime (3 : GaussianInt) := by
  haveI : Fact (3 : ℕ).Prime := ⟨by norm_num⟩
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

/-- `3` 的元素范数为 `9 = 3^2`，对应剩余次数 `2`。 -/
theorem gaussian_norm_three : (3 : GaussianInt).norm = 9 := by
  simp [Zsqrtd.norm]

end GaussianExample

/-!
## 未形式化的范数侧接口

对有限可分扩张 `L/K`、`y ∈ L^×`，向下的精确公式是

    v_p(N_{L/K} y) = Σ_{P ∣ p} f(P/p) · v_P(y).

Mathlib 已有单素理想版本 `Ideal.relNorm_eq_pow_of_isMaximal`：
`relNorm R P = p ^ P.inertiaDeg R`。把它对 `(y)` 的素理想分解求和即可得到上式。
本包当前快照中 `FractionRing` 之间的 `Algebra` 实例与
`relNorm_eq_pow_of_isMaximal` 所需的实例路径不一致，直接调用需要额外的
类型类桥接；因此本模块只形式化向上延拓侧与 `ℚ(i)` 的具体算术，
范数侧的求和版本明确留作未证接口。
-/

end FormalDerivativeParity
