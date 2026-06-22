import FormalDerivativeSchanuel.Positive.CarlitzCoeffTwist
import Mathlib.RingTheory.LaurentSeries

/-!
# 固定形式变量 `t` 的 Laurent 系数扭转

对系数域 `U`，以 `LaurentSeries U` 表示 `U((t))`，其中 `t = single 1 1`。
系数自同构 `σ : U ≃+* U` 逐项作用于系数，保持 `t` 不变。

这里不假设 `σ` 是整个 `U((t))` 上的 q 次根映射；它只扭转系数，
因此与“固定独立变量 `t`”的 Pellarin–Kubota 方程完全一致。
-/

namespace FormalDerivativeSchanuel
namespace Positive
namespace FormalLaurent

open scoped LaurentSeries

variable {U : Type*} [Field U]

/-- 形式变量 `t`，取次数 `1` 的单项式。 -/
noncomputable def t (U : Type*) [Field U] : LaurentSeries U :=
  HahnSeries.single 1 1

/-- 常数系数嵌入。 -/
noncomputable def coeff (u : U) : LaurentSeries U :=
  HahnSeries.C u

@[simp]
theorem coeff_apply (u : U) (n : ℤ) :
    (coeff u).coeff n = if n = 0 then u else 0 := by
  classical
  simp only [coeff, HahnSeries.C_apply, HahnSeries.single]
  split_ifs with h <;> simp [h]

@[simp]
theorem coeff_zero : coeff (0 : U) = 0 := by
  exact HahnSeries.C_zero

@[simp]
theorem coeff_one : coeff (1 : U) = 1 := by
  exact HahnSeries.C_one

@[simp]
theorem coeff_add (u v : U) : coeff (u + v) = coeff u + coeff v := by
  exact map_add HahnSeries.C u v

@[simp]
theorem coeff_mul (u v : U) : coeff (u * v) = coeff u * coeff v := by
  exact map_mul HahnSeries.C u v

@[simp]
theorem coeff_pow (u : U) (n : ℕ) : coeff (u ^ n) = coeff u ^ n := by
  exact map_pow HahnSeries.C u n

/-- 系数自同构逐项作用于 Laurent 级数。 -/
noncomputable def twistMap (σ : U ≃+* U) : LaurentSeries U →+* LaurentSeries U where
  toFun x := x.map σ.toRingHom
  map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
  map_mul' x y := by
    change (x * y).map σ.toRingHom = x.map σ.toRingHom * y.map σ.toRingHom
    exact HahnSeries.map_mul (Γ := ℤ) σ.toNonUnitalRingHom (x := x) (y := y)
  map_zero' := by ext n; simp
  map_add' x y := HahnSeries.map_add σ.toAddMonoidHom

@[simp]
theorem twistMap_apply (σ : U ≃+* U) (x : LaurentSeries U) (n : ℤ) :
    (twistMap σ x).coeff n = σ (x.coeff n) := by
  simp [twistMap]

@[simp]
theorem twistMap_coeff (σ : U ≃+* U) (u : U) :
    twistMap σ (coeff u) = coeff (σ u) := by
  change (HahnSeries.C u).map σ.toRingHom = HahnSeries.C (σ u)
  exact HahnSeries.map_C (Γ := ℤ) u σ.toRingHom

@[simp]
theorem twistMap_t (σ : U ≃+* U) : twistMap σ (t U) = t U := by
  ext n
  by_cases hn : n = 1
  · subst n
    simp [t, HahnSeries.coeff_single_same]
  · simp [t, HahnSeries.coeff_single_of_ne hn, hn]

/-- 系数自同构在 `U((t))` 上的环等价。 -/
noncomputable def twistEquiv (σ : U ≃+* U) : LaurentSeries U ≃+* LaurentSeries U :=
  RingEquiv.ofBijective (twistMap σ) ⟨by
    intro x y hxy
    ext n
    exact σ.injective (by simpa using congrArg (fun z : LaurentSeries U => z.coeff n) hxy), by
    intro y
    refine ⟨y.map σ.symm.toRingHom, ?_⟩
    ext n
    simp⟩

@[simp]
theorem twistEquiv_apply (σ : U ≃+* U) (x : LaurentSeries U) :
    twistEquiv σ x = twistMap σ x := rfl

/-- `t-c` 的常数项为 `-c`，故当 `c≠0` 时是可逆元。 -/
theorem t_sub_coeff_isUnit {c : U} (hc : c ≠ 0) : IsUnit (t U - coeff c) := by
  rw [HahnSeries.isUnit_iff, HahnSeries.leadingCoeff_eq]
  have hconst : (t U - coeff c).coeff 0 = -c := by
    simp [t, coeff_apply]
  have hne : t U - coeff c ≠ 0 := by
    intro h
    rw [h] at hconst
    simpa using hc (by simpa using hconst)
  have horder : (t U - coeff c).order = 0 := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (g := 0)
        (hconst ▸ neg_ne_zero.mpr hc)
    · by_contra hneg
      have hlt : (t U - coeff c).order < 0 := lt_of_not_ge hneg
      have h0 : (t U - coeff c).order ≠ 0 := by omega
      have hcoeff : (t U - coeff c).coeff ((t U - coeff c).order) = 0 := by
        change (t U).coeff _ - (coeff c).coeff _ = 0
        have h1 : (t U - coeff c).order ≠ 1 := by omega
        rw [show (coeff c).coeff ((t U - coeff c).order) = 0 by
          rw [coeff_apply, if_neg h0]]
        rw [show (t U).coeff ((t U - coeff c).order) = 0 by
          exact HahnSeries.coeff_single_of_ne h1]
        exact sub_zero 0
      exact hne ((HahnSeries.coeff_order_eq_zero (x := t U - coeff c)).mp hcoeff)
  rw [horder, hconst]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hc)

theorem t_sub_coeff_ne_zero {c : U} (hc : c ≠ 0) : t U - coeff c ≠ 0 := by
  intro h
  have hu := t_sub_coeff_isUnit hc
  rw [h] at hu
  exact not_isUnit_zero hu

end FormalLaurent
end Positive
end FormalDerivativeSchanuel
