import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import FormalDerivativeSchanuel.ConstantField
import FormalDerivativeSchanuel.Pairing

/-!
# 配对微分形式与 Ax 归约

在特征零域 `K` 上取常数域 `C = ker D`，构造 Kähler 微分模 `Ω[K⁄C]` 与配对形式

```
ωᵢ = dlog yᵢ - dxᵢ.
```

本文件完成：

* `evalForm`：由导子 `D` 诱导的 `K`-线性求值 `Ω[K⁄C] → K`；
* `pairingForm_mem_ker`：配对条件 `D xᵢ = D yᵢ / yᵢ` 恰说明 `ωᵢ` 落在求值核中；
* `finrank_kaehler_ge_card_add_one_of_independent`：若这些形式线性独立，
  则 `dim Ω[K⁄C] ≥ 配对数 + 1`。

**未完成**的是无条件的线性独立性：它需要函数域上的留数/除子矩阵列满秩，
当前 mathlib 没有相应理论。本文件把该缺口隔离成显式假设 `LogFormsIndependent`，
不把它伪装成已证定理。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative

variable {K : Type*} [Field K] [CharZero K]

/-- Kähler 微分模 `Ω[K⁄C]`，其中 `C = ker D`。 -/
abbrev Kaehler (D : K → K) (hD : IsDerivation D) : Type _ :=
  KaehlerDifferential (constantSubfield D hD) K

/-- 由导子 `D` 诱导的 Kähler 微分求值 `Ω[K⁄C] → K`。 -/
noncomputable def evalForm (D : K → K) (hD : IsDerivation D) :
    Kaehler D hD →ₗ[K] K :=
  Derivation.liftKaehlerDifferential (derivationOf D hD)

/-- 求值在 `d x` 上的取值就是 `D x`。 -/
theorem evalForm_D (D : K → K) (hD : IsDerivation D) (x : K) :
    evalForm D hD (KaehlerDifferential.D (constantSubfield D hD) K x) = D x :=
  Derivation.liftKaehlerDifferential_comp_D (derivationOf D hD) x

/-- 单位 `u` 的对数微分形式 `dlog u = du / u`。 -/
noncomputable def logForm (D : K → K) (hD : IsDerivation D) (u : Kˣ) : Kaehler D hD :=
  (u : K)⁻¹ • KaehlerDifferential.D (constantSubfield D hD) K (u : K)

/-- 配对形式 `ω = dlog y - dx`。 -/
noncomputable def pairingForm (D : K → K) (hD : IsDerivation D) (x : K) (u : Kˣ) :
    Kaehler D hD :=
  logForm D hD u - KaehlerDifferential.D (constantSubfield D hD) K x

/-- 求值把 `dlog u` 送到 `D u / u`。 -/
theorem evalForm_logForm (D : K → K) (hD : IsDerivation D) (u : Kˣ) :
    evalForm D hD (logForm D hD u) = D (u : K) / (u : K) := by
  unfold logForm
  rw [map_smul, evalForm_D, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- 配对条件使 `ω = dlog y - dx` 落在求值核中。 -/
theorem evalForm_pairingForm (D : K → K) (hD : IsDerivation D) {x : K} {u : Kˣ}
    (hpair : D x = D (u : K) / (u : K)) :
    evalForm D hD (pairingForm D hD x u) = 0 := by
  rw [pairingForm, map_sub, evalForm_logForm, evalForm_D, hpair, sub_self]

/-- 配对形式属于求值核。 -/
theorem pairingForm_mem_ker (D : K → K) (hD : IsDerivation D) {x : K} {u : Kˣ}
    (hpair : D x = D (u : K) / (u : K)) :
    pairingForm D hD x u ∈ LinearMap.ker (evalForm D hD) := by
  rw [LinearMap.mem_ker]
  exact evalForm_pairingForm D hD hpair

/-- 对数形式族的线性独立性，作为后续留数引理的目标陈述。 -/
def LogFormsIndependent {ι : Type*} (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (Y : ι → realizableUnits D hD) : Prop :=
  LinearIndependent K (fun i => pairingForm D hD (x i) (Y i : Kˣ))

/-- 条件性 Ax 维数下界：若配对形式线性独立，则 `dim Ω[K⁄C] ≥ 配对数 + 1`。 -/
theorem finrank_kaehler_ge_card_add_one_of_independent {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (Y : ι → realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ))
    (hIndep : LogFormsIndependent D hD x Y)
    (hDx : ∃ i, D (x i) ≠ 0)
    [Module.Finite K (Kaehler D hD)] :
    Fintype.card ι + 1 ≤ Module.finrank K (Kaehler D hD) := by
  let F : ι → Kaehler D hD := fun i => pairingForm D hD (x i) (Y i : Kˣ)
  have hmem : ∀ i, F i ∈ LinearMap.ker (evalForm D hD) := by
    intro i
    exact pairingForm_mem_ker D hD (by
      simpa [unitLogDeriv, derivationLog, div_eq_mul_inv] using hpair i)
  have hspan_le : Submodule.span K (Set.range F) ≤ LinearMap.ker (evalForm D hD) := by
    rw [Submodule.span_le]
    rintro f ⟨i, rfl⟩
    exact hmem i
  have hcard_ker : Fintype.card ι ≤
      Module.finrank K (LinearMap.ker (evalForm D hD)) := by
    rw [← finrank_span_eq_card hIndep]
    exact Submodule.finrank_mono hspan_le
  have hrange_ne : LinearMap.range (evalForm D hD) ≠ ⊥ := by
    intro hbot
    have hzero : evalForm D hD = 0 := (LinearMap.range_eq_bot).mp hbot
    obtain ⟨i, hi⟩ := hDx
    have hx0 : evalForm D hD (KaehlerDifferential.D (constantSubfield D hD) K (x i)) = 0 := by
      rw [hzero]
      rfl
    rw [evalForm_D] at hx0
    exact hi hx0
  have hrange_top : LinearMap.range (evalForm D hD) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    by_cases hy : y = 0
    · rw [hy]
      exact Submodule.zero_mem _
    · obtain ⟨i, hi⟩ := hDx
      have hz : D (x i) ∈ LinearMap.range (evalForm D hD) :=
        ⟨KaehlerDifferential.D (constantSubfield D hD) K (x i), evalForm_D D hD (x i)⟩
      have hyz : y = (y / D (x i)) • D (x i) := by
        rw [smul_eq_mul, div_mul_cancel₀ _ hi]
      rw [hyz]
      exact Submodule.smul_mem _ _ hz
  have hrange_finrank : Module.finrank K (LinearMap.range (evalForm D hD)) = 1 := by
    rw [hrange_top, finrank_top]
    exact CommSemiring.finrank_self K
  have hrank := LinearMap.finrank_range_add_finrank_ker (evalForm D hD)
  omega

end FormalDerivativeSchanuel
