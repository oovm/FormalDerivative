import FormalDerivative.Algebra.FunctionFieldDifferentTrace
import FormalDerivative.Algebra.FunctionFieldMasonClassical
import Mathlib.RingTheory.Kaehler.Basic

/-!
# 迹积分性化归为 Kähler 微分零化（不含导子）

本文件把「迹积分性」

`∀ z b ∈ O_K, Tr_{K/F(X)}(D z · b) ∈ F[X]`

化归为一条**不含导子**的 Kähler 微分陈述：不同理想 `𝔇 = differentIdeal F[X] O_K`
零化 `Ω[O_K⁄F]` 模去 `O_K · dX`。

## 证明路线

1. 由 `D` 与 `hDmap` 构造 Mathlib 的 `Derivation F O_K K`（记为 `d`），
   `d b = D b`；其 `F`-线性由 `D` 在常数多项式上为零得到。
2. 用 Kähler 泛性质 `Derivation.liftKaehlerDifferential d : Ω[O_K⁄F] →ₗ[O_K] K`；
   `liftKaehlerDifferential_comp_D` 给出 `lift d (db) = D b`。
3. 对 `δ ∈ 𝔇`、`z ∈ O_K`，假设给出 `δ • dz ∈ O_K · dX`；作用 `lift d` 后得
   `δ * D z ∈ O_K · {1}`，即 `δ * D z` 是整元素。
4. 于是 `D z ∈ (𝔇)⁻¹ = dual 1`（`FractionalIdeal.mem_inv_iff` 与
   `dual_one_eq_differentIdeal_inv`），再经 `coeToSubmodule_dual_one` 得
   `D z ∈ traceDual F[X] F⟮X⟯ 1`，最后用 `Submodule.mem_traceDual` 读出迹的积分性。

本文件只做上述化归，不证明 `hann`；不同理想零化 Kähler 微分是经典的
Noether 不同定理结论形式。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **迹积分性由 Kähler 微分零化推出**。

若不同理想 `𝔇` 零化 `Ω[O_K⁄F]` 模去 `O_K · dX`，则对一切 `z b ∈ O_K`，
迹 `Tr_{K/F(X)}(D z · b)` 属于 `F[X]`（视为 `F⟮X⟯` 的子环）。 -/
theorem trace_integral_of_kaehler_annihilates
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hann : ∀ (δ : ringOfIntegers F K), δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      ∀ b : ringOfIntegers F K,
        δ • KaehlerDifferential.D F (ringOfIntegers F K) b ∈
          Submodule.span (ringOfIntegers F K)
            { KaehlerDifferential.D F (ringOfIntegers F K)
                (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) }) :
    ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range := by
  -- `F → F[X] → K` 的标量塔（Mathlib 未注册为全局实例）
  haveI hFFXK : IsScalarTower F F[X] K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K c,
        IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K (algebraMap F F[X] c),
        IsScalarTower.algebraMap_apply F F[X] F⟮X⟯ c]
  -- `F → O_K → K` 的标量塔（由 `Algebra F O_K` 的复合定义）
  haveI hFBK : IsScalarTower F (ringOfIntegers F K) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [show algebraMap F (ringOfIntegers F K) c =
        algebraMap F[X] (ringOfIntegers F K) (algebraMap F F[X] c) from rfl,
      ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K (algebraMap F F[X] c),
      ← IsScalarTower.algebraMap_apply F F[X] K c]
  -- `D` 在常数（`F`）上为零
  have hF : ∀ c : F, D (algebraMap F K c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply F F[X] K c, Polynomial.algebraMap_eq]
    have h := hDmap (Polynomial.C c)
    rwa [Polynomial.derivative_C, map_zero] at h
  -- `D` 的 `F`-线性
  have hD_smul : ∀ (c : F) (x : K), D (c • x) = c • D x := by
    intro c x
    rw [Algebra.smul_def, hD.map_mul, hF c, zero_mul, zero_add, Algebra.smul_def]
  -- 由 `D` 构造 `Derivation F O_K K`，`d b = D b`
  let d : Derivation F (ringOfIntegers F K) K :=
    Derivation.mk'
      { toFun := fun b => D (b : K)
        map_add' := fun a b => by
          change D (algebraMap (ringOfIntegers F K) K (a + b)) =
            D (algebraMap (ringOfIntegers F K) K a) +
              D (algebraMap (ringOfIntegers F K) K b)
          rw [map_add, hD.map_add]
        map_smul' := fun c b => by
          change D (algebraMap (ringOfIntegers F K) K (c • b)) =
            c • D (algebraMap (ringOfIntegers F K) K b)
          have h := hD_smul c (algebraMap (ringOfIntegers F K) K b)
          simpa only [Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply F (ringOfIntegers F K) K c] using h }
      (fun a b => by
        change D (algebraMap (ringOfIntegers F K) K (a * b)) =
          algebraMap (ringOfIntegers F K) K a * D (algebraMap (ringOfIntegers F K) K b) +
            algebraMap (ringOfIntegers F K) K b * D (algebraMap (ringOfIntegers F K) K a)
        rw [map_mul, hD.map_mul]
        ring)
  intro z b
  -- 对 `δ ∈ 𝔇`，`δ · D z` 是整元素
  have hgen : ∀ δ : ringOfIntegers F K, δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      (algebraMap (ringOfIntegers F K) K δ) * D (z : K) ∈
        (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) := by
    intro δ hδ
    -- `δ • dz ∈ O_K · dX`，作用 `lift d` 后
    have hmemspan : d.liftKaehlerDifferential
          (δ • KaehlerDifferential.D F (ringOfIntegers F K) z) ∈
        Submodule.span (ringOfIntegers F K)
          {d.liftKaehlerDifferential
            (KaehlerDifferential.D F (ringOfIntegers F K)
              (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))} := by
      have h := Submodule.mem_map_of_mem (f := d.liftKaehlerDifferential) (hann δ hδ z)
      rwa [Submodule.map_span, Set.image_singleton] at h
    have hleft : d.liftKaehlerDifferential
          (δ • KaehlerDifferential.D F (ringOfIntegers F K) z) =
        (algebraMap (ringOfIntegers F K) K δ) * D (z : K) := by
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D d z, Algebra.smul_def]
      rfl
    have hright : d.liftKaehlerDifferential
          (KaehlerDifferential.D F (ringOfIntegers F K)
            (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)) = 1 := by
      rw [Derivation.liftKaehlerDifferential_comp_D d
        (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)]
      change D (algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)) = 1
      rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K Polynomial.X,
        hDmap Polynomial.X, Polynomial.derivative_X, map_one]
    have hmem1 : (algebraMap (ringOfIntegers F K) K δ) * D (z : K) ∈
        Submodule.span (ringOfIntegers F K) {(1 : K)} := by
      simpa only [hleft, hright] using hmemspan
    rw [FractionalIdeal.mem_one_iff (nonZeroDivisors (ringOfIntegers F K))]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem1
    exact ⟨a, by rwa [Algebra.smul_def, mul_one] at ha⟩
  -- `D z ∈ (𝔇)⁻¹`
  have hinv : D (z : K) ∈ (differentIdeal F[X] (ringOfIntegers F K) :
      FractionalIdeal (ringOfIntegers F K)⁰ K)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff (differentIdeal_coe_ne_zero F K)]
    intro y hy
    rw [FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨δ, hδ, rfl⟩ := hy
    rw [mul_comm]
    exact hgen δ hδ
  -- 逆不同理想即迹对偶 `dual 1`
  have hdual : D (z : K) ∈ FractionalIdeal.dual F[X] F⟮X⟯
      (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) := by
    rw [dual_one_eq_differentIdeal_inv F K]
    exact hinv
  -- `dual 1` 的底层子模正是 `traceDual 1`
  have htrace : D (z : K) ∈ Submodule.traceDual F[X] F⟮X⟯
      (1 : Submodule (ringOfIntegers F K) K) := by
    rw [← FractionalIdeal.coeToSubmodule_dual_one F[X] F⟮X⟯ K (ringOfIntegers F K)]
    exact FractionalIdeal.mem_coeToSubmodule.mpr hdual
  -- 用 `traceDual` 的刻画读出结论
  have hb1 : (b : K) ∈ (1 : Submodule (ringOfIntegers F K) K) :=
    Submodule.mem_one.mpr ⟨b, rfl⟩
  have h := (Submodule.mem_traceDual.mp htrace) (b : K) hb1
  rwa [Algebra.traceForm_apply] at h

/-- **经典形式（Kähler 零化版本）**：不同理想零化 `Ω[O_K⁄F]` 模去 `O_K·dX`，
结合倒数图迹积分性与典范次数 `deg(𝔇+E∞)=2g−2`，得到
`2 − 2g ≤ minDeg(a,b,c) + #S`。 -/
theorem mason_classical_of_kaehler_annihilates
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hann : ∀ (δ : ringOfIntegers F K), δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      ∀ b : ringOfIntegers F K,
        δ • KaehlerDifferential.D F (ringOfIntegers F K) b ∈
          Submodule.span (ringOfIntegers F K)
            { KaehlerDifferential.D F (ringOfIntegers F K)
                (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) })
    (htr_inf : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (g : ℤ)
    (hdeg : fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_classical_of_trace_integral_both F K D hD hDmap
    (trace_integral_of_kaehler_annihilates F K D hD hDmap hann)
    htr_inf ha hb hc hab hW hW0 g hdeg

end

end FormalDerivative
