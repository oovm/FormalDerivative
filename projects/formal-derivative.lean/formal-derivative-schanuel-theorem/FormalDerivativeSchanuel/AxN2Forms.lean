import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.Dual.Lemmas

import FormalDerivativeSchanuel.DifferentialForms

/-!
# `n = 2` 第一块：Cartan 公式与常系数下降（B3-1）

两对配对的联合证明不再能只靠单变量的极小多项式计数。新增的导子推理是：
配对形式

```
ωᵢ = dlog yᵢ − dxᵢ
```

都是闭形式，且沿 `D` 求值为零。于是沿 `D` 的李导数（Cartan 公式）
`L_D = d ∘ ι_D + ι_D ∘ d` 杀死每个 `ωᵢ`。若两条形式之间存在任意系数关系

```
ω₂ = h • ω₁,     ω₁ ≠ 0,
```

对关系取 `L_D` 就得到 `(D h) • ω₁ = 0`；因为 `Ω[K⁄C]` 是域 `K` 上的向量空间，
非零向量不可被非零标量零化，所以 `D h = 0`，即 `h ∈ C = ker D`。
这正是把任意系数关系降为常系数关系的那一步。

本文件不显式打包李导数为 `Ω → Ω` 的映射，而是用 Cartan 公式的配对形式

```
D ⟨δ, ω⟩ = ⟨⁅D, δ⁆, ω⟩,     δ ∈ Der_C(K, K),
```

其中 `⟨δ, −⟩` 是由 `δ` 诱导的求值 `Ω[K⁄C] → K`（Kähler 微分的泛性质），
`⁅D, δ⁆` 是两个导子的交换子。对配对形式直接计算即可验证该恒等式；
再用“求值配对非退化”把形式层面的关系化归为对所有导子的标量等式。
-/

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxN2Forms

open FormalDerivative
open scoped TensorProduct

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

/-! ## 求值与 Cartan 公式 -/

/-- 由导子 `δ` 诱导的 Kähler 微分求值 `Ω[K⁄C] → K`。 -/
noncomputable def evalAt (δ : Derivation Ck K K) :
    KaehlerDifferential Ck K →ₗ[K] K :=
  Derivation.liftKaehlerDifferential δ

/-- 求值在 `dx` 上就是 `δ x`。 -/
theorem evalAt_D (δ : Derivation Ck K K) (x : K) :
    evalAt D hD δ (KaehlerDifferential.D Ck K x) = δ x :=
  Derivation.liftKaehlerDifferential_comp_D δ x

/-- 求值在 `dlog u` 上就是 `δu / u`。 -/
theorem evalAt_logForm (δ : Derivation Ck K K) (u : Kˣ) :
    evalAt D hD δ (logForm D hD u) = δ (u : K) / (u : K) := by
  unfold logForm
  rw [map_smul, evalAt_D, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- 求值在配对形式上就是 `δu/u − δx`。 -/
theorem evalAt_pairingForm (δ : Derivation Ck K K) (x : K) (u : Kˣ) :
    evalAt D hD δ (pairingForm D hD x u) = δ (u : K) / (u : K) - δ x := by
  unfold pairingForm
  rw [map_sub, evalAt_logForm, evalAt_D]

/-- **Cartan 公式（配对形式）**：沿 `D` 求值等于用交换子 `⁅D, δ⁆` 求值。 -/
theorem deriv_evalAt_pairingForm {x : K} {u : Kˣ}
    (hpair : D x = D (u : K) / (u : K)) (δ : Derivation Ck K K) :
    D (evalAt D hD δ (pairingForm D hD x u)) =
      evalAt D hD ⁅derivationOf D hD, δ⁆ (pairingForm D hD x u) := by
  rw [evalAt_pairingForm, evalAt_pairingForm, Derivation.commutator_apply,
    Derivation.commutator_apply, hD.map_sub]
  change (derivationOf D hD) (δ (u : K) / (u : K)) -
      (derivationOf D hD) (δ x) = _
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  change (u : K)⁻¹ ^ 2 * ((u : K) * D (δ (u : K)) - δ (u : K) * D (u : K)) -
      D (δ x) = (D (δ (u : K)) - δ (D (u : K))) / (u : K) -
        (D (δ x) - δ (D x))
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hDu : D (u : K) = (u : K) * D x := by
    rw [hpair]
    field_simp
  have hδDu : δ (D (u : K)) = (u : K) * δ (D x) + D x * δ (u : K) := by
    rw [show D (u : K) = (u : K) * D x from hDu, Derivation.leibniz δ]
    simp only [smul_eq_mul]
  rw [hδDu, hDu]
  field_simp
  ring

/-- 求值配对非退化：若一个形式对所有导子求值为零，则它为零。 -/
theorem kaehler_eq_zero_of_eval_eq_zero {θ : KaehlerDifferential Ck K}
    (h : ∀ δ : Derivation Ck K K, evalAt D hD δ θ = 0) : θ = 0 := by
  by_contra hθ
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hθ
  let e := KaehlerDifferential.linearMapEquivDerivation (R := Ck) (S := K) (M := K)
  let δ : Derivation Ck K K := e φ
  have hφ' : evalAt D hD δ θ = φ θ := by
    change e.symm δ θ = φ θ
    rw [LinearEquiv.symm_apply_apply]
  exact hφ (by rw [← hφ']; exact h δ)

/-! ## 常系数下降 -/

/-- **常系数下降（B3-1）**：若 `ω₂ = h • ω₁` 且 `ω₁ ≠ 0`，则 `D h = 0`，
即 `h` 是常数。两条形式都是配对形式。 -/
theorem deriv_eq_zero_of_smul_eq {x y : K} {u v : Kˣ} {h : K}
    (hpair₁ : D x = D (u : K) / (u : K))
    (hpair₂ : D y = D (v : K) / (v : K))
    (hrel : pairingForm D hD y v = h • pairingForm D hD x u)
    (hne : pairingForm D hD x u ≠ 0) : D h = 0 := by
  by_contra hDh
  have hzero : ∀ δ : Derivation Ck K K,
      evalAt D hD δ (pairingForm D hD x u) = 0 := by
    intro δ
    have heval : evalAt D hD δ (pairingForm D hD y v) =
        h * evalAt D hD δ (pairingForm D hD x u) := by
      rw [hrel, map_smul, smul_eq_mul]
    have hderiv : D (evalAt D hD δ (pairingForm D hD y v)) =
        D h * evalAt D hD δ (pairingForm D hD x u) +
          h * D (evalAt D hD δ (pairingForm D hD x u)) := by
      rw [heval, hD.map_mul]
    rw [deriv_evalAt_pairingForm D hD hpair₂,
      deriv_evalAt_pairingForm D hD hpair₁] at hderiv
    have heval' : evalAt D hD ⁅derivationOf D hD, δ⁆ (pairingForm D hD y v) =
        h * evalAt D hD ⁅derivationOf D hD, δ⁆ (pairingForm D hD x u) := by
      rw [hrel, map_smul, smul_eq_mul]
    rw [heval'] at hderiv
    have hmul : D h * evalAt D hD δ (pairingForm D hD x u) = 0 := by
      have h' : D h * evalAt D hD δ (pairingForm D hD x u) +
          h * evalAt D hD ⁅derivationOf D hD, δ⁆ (pairingForm D hD x u) =
          0 + h * evalAt D hD ⁅derivationOf D hD, δ⁆ (pairingForm D hD x u) := by
        simpa using hderiv.symm
      exact add_right_cancel h'
    exact (mul_eq_zero.mp hmul).resolve_left hDh
  exact hne (kaehler_eq_zero_of_eval_eq_zero D hD hzero)

/-- 常系数下降的常数域陈述：`h ∈ C = ker D`。 -/
theorem mem_constantSubfield_of_smul_eq {x y : K} {u v : Kˣ} {h : K}
    (hpair₁ : D x = D (u : K) / (u : K))
    (hpair₂ : D y = D (v : K) / (v : K))
    (hrel : pairingForm D hD y v = h • pairingForm D hD x u)
    (hne : pairingForm D hD x u ≠ 0) : h ∈ Ck :=
  mem_constantSubfield.mpr (deriv_eq_zero_of_smul_eq D hD hpair₁ hpair₂ hrel hne)

end AxN2Forms

end FormalDerivativeSchanuel
