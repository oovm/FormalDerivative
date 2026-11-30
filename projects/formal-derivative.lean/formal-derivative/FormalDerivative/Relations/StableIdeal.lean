import Mathlib.RingTheory.Ideal.Basic

import FormalDerivative.Relations.AdditiveDefect

/-!
# 稳定理想

理想 `J` 在导子 `D` 下稳定指 `D '' J ⊆ J`，即 `∀ x ∈ J, D x ∈ J`。

注意 `D J ⊆ J` 与「`D` 在 `J` 的某个生成元上代入某个数值得到 `0`」不同：
后者是数值配平，不蕴含包含关系。理想稳定是导子下降到商环的充分必要条件。
-/

namespace FormalDerivative

/-- 理想 `J` 在 `D` 下稳定：`∀ x ∈ J, D x ∈ J`。 -/
def IdealStable {A : Type*} [Ring A] (D : A → A) (J : Ideal A) : Prop :=
  ∀ x ∈ J, D x ∈ J

/-- 稳定性的展开形式。 -/
theorem idealStable_iff {A : Type*} [Ring A] (D : A → A) (J : Ideal A) :
    IdealStable D J ↔ ∀ x ∈ J, D x ∈ J :=
  Iff.rfl

/-- 稳定理想对导子的任意迭代仍然稳定。 -/
theorem IdealStable.iterate {A : Type*} [Ring A] {D : A → A} {J : Ideal A}
    (hJ : IdealStable D J) (k : ℕ) : IdealStable (Nat.iterate D k) J := by
  intro x hx
  induction k with
  | zero => exact hx
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hJ _ ih

/-- 主理想的稳定性等价于生成元的导数落在理想内。 -/
theorem idealStable_span_singleton_iff {A : Type*} [CommRing A] {D : A → A}
    (hD : IsDerivation D) (r : A) :
    IdealStable D (Ideal.span {r}) ↔ D r ∈ Ideal.span {r} := by
  constructor
  · intro hJ
    exact hJ r (Ideal.subset_span (Set.mem_singleton r))
  · intro hDr x hx
    rw [Ideal.mem_span_singleton] at hx hDr ⊢
    obtain ⟨a, rfl⟩ := hx
    rw [hD.map_mul]
    exact dvd_add (dvd_mul_of_dvd_left hDr a) (dvd_mul_right r (D a))

end FormalDerivative
