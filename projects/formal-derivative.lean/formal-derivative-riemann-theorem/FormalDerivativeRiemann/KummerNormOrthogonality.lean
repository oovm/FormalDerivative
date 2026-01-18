import FormalDerivativeRiemann.KummerQuadraticZeta
import Mathlib.FieldTheory.Finite.GaloisField

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 范数特征的正交性（逻辑块 S5d-0）

设 `k` 是有限域，`K/k` 是有限扩张。对非平凡乘法特征 `φ : MulChar kˣ ℂ`，
复合 `χ = φ ∘ N_{K/k}` 是 `K` 上的乘法特征。由于有限域的范数映射在单位群上
满射（`FiniteField.unitsMap_norm_surjective`），`χ` 仍然非平凡，于是

`Σ_{x∈K} φ(N_{K/k}(x)) = 0`。

这是 S5d 的关键工具：不可约三次 `D` 的 `A_n` 消失将通过
`degreeLT k 3 ≅ K`（`r ↦ r(α)`）与 `N(r(α)) = Res(D, r)` 归约到本恒等式，
不需要把 `D` 基变换到分裂域。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- `φ ∘ N_{K/k}` 的乘法特征（零延拓到 `K`）。 -/
noncomputable def kummerNormChar (φ : MulChar kˣ ℂ) : MulChar K ℂ :=
  MulChar.ofUnitHom (MonoidHom.comp φ.toMonoidHom.toHomUnits
    ((Units.map (Algebra.norm k : K →* k) : Kˣ →* kˣ)))

/-- 在单位上的取值：`χ(u) = φ(N u)`。 -/
theorem kummerNormChar_apply_unit (φ : MulChar kˣ ℂ) (u : Kˣ) :
    kummerNormChar (k := k) φ ((u : K)) = φ (Units.map (Algebra.norm k) u) := by
  rw [kummerNormChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MonoidHom.coe_toHomUnits]
  rfl

/-- 范数满射保证 `φ ∘ N` 非平凡。 -/
theorem kummerNormChar_ne_one (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) :
    kummerNormChar (k := k) (K := K) φ ≠ 1 := by
  intro h
  apply hφ1
  ext v
  obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective k K v
  have h1 : kummerNormChar (k := k) (K := K) φ ((u : K)) = 1 := by
    have h2 := DFunLike.congr_fun h (u : K)
    have hone : (1 : MulChar K ℂ) (u : K) = 1 := MulChar.one_apply (Units.isUnit u)
    rw [hone] at h2
    exact h2
  rw [kummerNormChar_apply_unit] at h1
  rw [← hu, h1, MulChar.one_apply (R := kˣ) (R' := ℂ)
    (x := (Units.map (Algebra.norm k) u))
    (isUnit_iff_exists_inv.mpr ⟨(Units.map (Algebra.norm k) u)⁻¹, mul_inv_cancel _⟩)]

/-- **范数特征正交性**：`Σ_{x∈K} φ(N_{K/k} x) = 0`（`φ` 非平凡）。 -/
theorem sum_kummerNormChar_eq_zero (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) :
    (∑ x : K, kummerNormChar (k := k) (K := K) φ x) = 0 :=
  MulChar.sum_eq_zero_of_ne_one (kummerNormChar_ne_one φ hφ1)

end Kummer
end FormalDerivativeRiemann
