import FormalDerivative.Algebra.FunctionFieldKaehlerTrace
import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldInfinityNorm
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Polynomial.Tower

/-!
# 倒数图的迹积分性化归为 Kähler 微分零化

`FunctionFieldKaehlerTrace.lean` 在有限图 `F[X]` 上把「迹积分性」
`∀ z b ∈ O_K, Tr(D z · b) ∈ F[X]` 化归为不同理想零化 `Ω[O_K⁄F]` 模去 `O_K·dX`。
本文件在倒数图 `F[Y]`（`Y = X⁻¹`）上镜像这一化归，目标是把

`∀ z b ∈ O_{K,∞}, Tr(Δ z · b) ∈ F[Y]`，其中 `Δ = −X²·D = d/dY`，

（即 `mason_classical_of_kaehler_annihilates` 的 `htr_inf` 假设）化归为一条
不含导子的 Kähler 陈述，并给出单原素情形的具体零化证明。

## 证明路线（与有限图平行）

1. `dual 1 = (𝔇_∞)⁻¹`（由 Mathlib 的 `coeIdeal_differentIdeal` 取逆）；
2. 由 `Δ` 构造 `Derivation F O_{K,∞} K`，用 `Derivation.liftKaehlerDifferential` 作用；
3. 对 `δ ∈ 𝔇_∞`、`z`，`δ • Δ z = φ(δ • dz) ∈ φ(O_{K,∞}·dY) = O_{K,∞}·φ(dY) = O_{K,∞}`，
   因为 `φ(dY) = Δ(Y) = 1`；
4. `Δ z ∈ (𝔇_∞)⁻¹ = dual 1`，再经 `coeToSubmodule_dual_one` 与
   `Submodule.traceDual` 读出迹的积分性。

由于导入 `FunctionFieldInfinityNorm.lean` 后，无穷远隐性代数实例与
`infinityChart_tower` 用的实例不再完全一致，`FractionalIdeal.dual` 的实例参数
合成会失败；因此桥接部分写成实例参数显式的一般交换环版本
（`TraceDual.trace_form_integral_of_mem_inv`），特化时按
`FunctionFieldInfinityMonogenicLocal.lean` 的显式钉法传入 `infinityChart_tower`。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-! ## 一般交换环版本：`dual 1 = (𝔇)⁻¹` 与迹对偶桥

这一段的实例参数全部显式，避免无穷远图实例不一致的影响。 -/

namespace TraceDual

/-- **一般交换环版本：`dual 1` 是 `𝔇_{B/A}` 的逆**（`coeIdeal_differentIdeal` 取逆）。 -/
theorem dual_one_eq_differentIdeal_inv
    {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    (towerAK : IsScalarTower A K L) (towerAB : IsScalarTower A B L)
    [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsIntegrallyClosed A]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsFractionRing B L] :
    FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) =
      (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ := by
  haveI := towerAK
  haveI := towerAB
  calc FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)
      = ((FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L))⁻¹)⁻¹ := (inv_inv _).symm
    _ = (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ := by
        rw [← coeIdeal_differentIdeal A K L B]

/-- **迹对偶桥（一般交换环版本）**：若 `x` 与 `𝔇_{B/A}` 的乘积全整
（`x·𝔇 ⊆ 1`），则 `x` 与 `B` 的迹积全在 `A` 中（即 `x ∈ 1ᵛ`）。 -/
theorem trace_form_integral_of_mem_inv
    {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    (towerAK : IsScalarTower A K L) (towerAB : IsScalarTower A B L)
    [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsIntegrallyClosed A]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsFractionRing B L]
    (hD0 : (differentIdeal A B : FractionalIdeal B⁰ L) ≠ 0)
    {x : L}
    (hx : ∀ δ ∈ differentIdeal A B,
      x * algebraMap B L δ ∈ (1 : FractionalIdeal B⁰ L)) :
    ∀ a ∈ (1 : Submodule B L), Algebra.traceForm K L x a ∈ (algebraMap A K).range := by
  haveI := towerAK
  haveI := towerAB
  -- `x ∈ dual 1 = (𝔇)⁻¹`
  have hxdual : x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
    rw [dual_one_eq_differentIdeal_inv towerAK towerAB]
    rw [FractionalIdeal.mem_inv_iff hD0]
    intro y hy
    rw [FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨δ, hδ, rfl⟩ := hy
    exact hx δ hδ
  -- `dual 1` 的底层子模正是 `traceDual 1`
  have hxsub : x ∈ (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :
      Submodule B L) := FractionalIdeal.mem_coeToSubmodule.mpr hxdual
  rw [FractionalIdeal.coeToSubmodule_dual_one] at hxsub
  exact Submodule.mem_traceDual.mp hxsub

end TraceDual

/-! ## 倒数图特化 -/

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **倒数图：`dual 1` 是 `𝔇_∞` 的逆**。

实例参数显式钉住（`infinityChart_tower` 与其余 `inferInstance`），
因为导入后隐性代数实例与 `infinityChart_tower` 不再统一。 -/
theorem infinity_dual_one_eq_differentIdeal_inv :
    @FractionalIdeal.dual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (1 : FractionalIdeal (InfinityIntegers F K)⁰ K) =
      (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
        FractionalIdeal (InfinityIntegers F K)⁰ K)⁻¹ :=
  TraceDual.dual_one_eq_differentIdeal_inv
    (infinityChart_tower F K)
    (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)

/-- 倒数图不同理想作为分式理想非零。 -/
theorem infinity_differentIdeal_coe_ne_zero :
    (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
      FractionalIdeal (InfinityIntegers F K)⁰ K) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.mpr
    (differentIdeal_ne_bot (A := ↥(infinityPolynomials F K)) (B := InfinityIntegers F K))

/-- **倒数图迹积分性由 Kähler 微分零化推出**。

若无穷远不同理想 `𝔇_∞` 零化 `Ω[O_{K,∞}⁄F]` 模去 `O_{K,∞}·dY`，则对一切
`z b ∈ O_{K,∞}`，迹 `Tr_{K/F(Y)}(Δ z · b)` 属于 `F[Y]`（视为 `F(Y)` 的子环）。 -/
theorem infinity_trace_integral_of_kaehler_annihilates
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hann : ∀ (δ : InfinityIntegers F K),
      δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) →
      ∀ b : InfinityIntegers F K,
        δ • KaehlerDifferential.D F (InfinityIntegers F K) b ∈
          Submodule.span (InfinityIntegers F K)
            { KaehlerDifferential.D F (InfinityIntegers F K)
                (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
                  (infinityChartX F K)) }) :
    ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range := by
  -- `F → F[Y] → K` 的标量塔
  haveI hFAK : IsScalarTower F ↥(infinityPolynomials F K) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- `F → O_{K,∞} → K` 的标量塔（由 `Algebra F O_{K,∞}` 的复合定义）
  haveI hFBK : IsScalarTower F (InfinityIntegers F K) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [show algebraMap F (InfinityIntegers F K) c =
        algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (algebraMap F ↥(infinityPolynomials F K) c) from rfl,
      ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K
        (algebraMap F ↥(infinityPolynomials F K) c),
      ← IsScalarTower.algebraMap_apply F ↥(infinityPolynomials F K) K c]
  set Δ := reciprocalDerivation F K D with hΔdef
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  -- `Δ` 在常数（`F`）上为零
  have hF : ∀ c : F, Δ (algebraMap F K c) = 0 :=
    fun c => reciprocalDerivation_C F K D hD hDmap c
  -- `Δ` 的 `F`-线性
  have hD_smul : ∀ (c : F) (x : K), Δ (c • x) = c • Δ x := by
    intro c x
    rw [Algebra.smul_def, hΔ.map_mul, hF c, zero_mul, zero_add, Algebra.smul_def]
  -- 由 `Δ` 构造 `Derivation F O_{K,∞} K`，`d b = Δ b`
  let d : Derivation F (InfinityIntegers F K) K :=
    Derivation.mk'
      { toFun := fun b => Δ (b : K)
        map_add' := fun a b => by
          change Δ (algebraMap (InfinityIntegers F K) K (a + b)) =
            Δ (algebraMap (InfinityIntegers F K) K a) +
              Δ (algebraMap (InfinityIntegers F K) K b)
          rw [map_add, hΔ.map_add]
        map_smul' := fun c b => by
          change Δ (algebraMap (InfinityIntegers F K) K (c • b)) =
            c • Δ (algebraMap (InfinityIntegers F K) K b)
          have h := hD_smul c (algebraMap (InfinityIntegers F K) K b)
          simpa only [Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply F (InfinityIntegers F K) K c] using h }
      (fun a b => by
        change Δ (algebraMap (InfinityIntegers F K) K (a * b)) =
          algebraMap (InfinityIntegers F K) K a * Δ (algebraMap (InfinityIntegers F K) K b) +
            algebraMap (InfinityIntegers F K) K b * Δ (algebraMap (InfinityIntegers F K) K a)
        rw [map_mul, hΔ.map_mul]
        ring)
  intro z b
  -- 对 `δ ∈ 𝔇_∞`，`Δ z · δ` 是整元素
  have hx : ∀ δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K),
      Δ (z : K) * algebraMap (InfinityIntegers F K) K δ ∈
        (1 : FractionalIdeal (InfinityIntegers F K)⁰ K) := by
    intro δ hδ
    have hmemspan : d.liftKaehlerDifferential
          (δ • KaehlerDifferential.D F (InfinityIntegers F K) z) ∈
        Submodule.span (InfinityIntegers F K)
          {d.liftKaehlerDifferential
            (KaehlerDifferential.D F (InfinityIntegers F K)
              (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
                (infinityChartX F K)))} := by
      have h := Submodule.mem_map_of_mem (f := d.liftKaehlerDifferential) (hann δ hδ z)
      rwa [Submodule.map_span, Set.image_singleton] at h
    have hleft : d.liftKaehlerDifferential
          (δ • KaehlerDifferential.D F (InfinityIntegers F K) z) =
        (algebraMap (InfinityIntegers F K) K δ) * Δ (z : K) := by
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D d z, Algebra.smul_def]
      rfl
    have hright : d.liftKaehlerDifferential
          (KaehlerDifferential.D F (InfinityIntegers F K)
            (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartX F K))) = 1 := by
      rw [Derivation.liftKaehlerDifferential_comp_D d
        (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K))]
      change Δ (algebraMap (InfinityIntegers F K) K
        (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K))) = 1
      rw [hΔdef, ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K
          (infinityChartX F K),
        reciprocalDerivation_algebraMap F K D hD hDmap,
        infinityChartDerivative_XInv, map_one]
    have hmem1 : (algebraMap (InfinityIntegers F K) K δ) * Δ (z : K) ∈
        Submodule.span (InfinityIntegers F K) {(1 : K)} := by
      simpa only [hleft, hright] using hmemspan
    rw [FractionalIdeal.mem_one_iff (nonZeroDivisors (InfinityIntegers F K))]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem1
    rw [mul_comm]
    exact ⟨a, by rwa [Algebra.smul_def, mul_one] at ha⟩
  have h := TraceDual.trace_form_integral_of_mem_inv
    (A := ↥(infinityPolynomials F K)) (K := ↥(infinityChartField F K))
    (B := InfinityIntegers F K) (L := K)
    (infinityChart_tower F K)
    (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
    (infinity_differentIdeal_coe_ne_zero F K)
    (x := Δ (z : K)) hx
  have hb1 : (b : K) ∈ (1 : Submodule (InfinityIntegers F K) K) :=
    Submodule.mem_one.mpr ⟨b, rfl⟩
  have htr := h (b : K) hb1
  rwa [Algebra.traceForm_apply] at htr

/-! ## 单原素基例（倒数图）

镜像 `FunctionFieldKaehlerMonogenic.lean`：设 `O_{K,∞} = F[Y][θ]`，
`f = minpoly F[Y] θ`，则 `f'(θ)·dθ ∈ O_{K,∞}·dY`，进而
`𝔇_∞ = (f'(θ))` 零化 `Ω[O_{K,∞}⁄F]` 模去 `O_{K,∞}·dY`。 -/

/-- `S = O_{K,∞} · dY` 作为 `Ω[O_{K,∞}⁄F]` 的子模。 -/
private def infinityKaehlerSpan : Submodule (InfinityIntegers F K)
    (KaehlerDifferential F (InfinityIntegers F K)) :=
  Submodule.span (InfinityIntegers F K)
    {KaehlerDifferential.D F (InfinityIntegers F K)
      (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K))}

/-- 图表等价把 `F[Y]` 的多项式送到 `K` 中的 `aeval Y` 值（用于系数链式法则）。 -/
private theorem infinityPolynomialsAlgEquiv_aeval (q : Polynomial F) :
    algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        ((infinityPolynomialsAlgEquiv F K) q) =
      Polynomial.aeval (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityChartX F K)) q := by
  haveI : IsScalarTower F ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [infinityPolynomialsAlgEquiv, Polynomial.algEquivOfTranscendental_apply,
    Polynomial.aeval_algebraMap_apply]
  congr 1
  rw [infinityChartX, infinityPolynomialsAlgEquiv,
    Polynomial.algEquivOfTranscendental_apply_X]

/-- **系数链式法则（倒数图）**：对 `a ∈ F[Y]`，
`D (algebraMap a) = (algebraMap a') • dY`，其中导数是 `infinityChartDerivative`。 -/
theorem kaehler_D_algebraMap_infinity (a : ↥(infinityPolynomials F K)) :
    KaehlerDifferential.D F (InfinityIntegers F K)
        (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) a) =
      (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityChartDerivative F K a)) •
        KaehlerDifferential.D F (InfinityIntegers F K)
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)) := by
  classical
  obtain ⟨q, rfl⟩ := (infinityPolynomialsAlgEquiv F K).surjective a
  rw [infinityPolynomialsAlgEquiv_aeval]
  rw [Derivation.map_aeval]
  congr 1
  rw [show infinityChartDerivative F K ((infinityPolynomialsAlgEquiv F K) q) =
      (infinityPolynomialsAlgEquiv F K) q.derivative from by
    unfold infinityChartDerivative
    rw [AlgEquiv.symm_apply_apply]]
  exact (infinityPolynomialsAlgEquiv_aeval F K q.derivative).symm

/-- **链式法则（倒数图）**：对 `p ∈ (F[Y])[X]`，
`D (aeval θ p) = (aeval θ p') • dθ + (Σᵢ aᵢ'(θ) θⁱ) • dY`。 -/
theorem kaehler_aeval_chain_infinity (θ : InfinityIntegers F K)
    (p : (↥(infinityPolynomials F K))[X]) :
    KaehlerDifferential.D F (InfinityIntegers F K) (Polynomial.aeval θ p) =
      Polynomial.aeval θ p.derivative •
          KaehlerDifferential.D F (InfinityIntegers F K) θ +
        (p.sum fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
            (infinityChartDerivative F K a) * θ ^ i) •
          KaehlerDifferential.D F (InfinityIntegers F K)
            (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.aeval_add, map_add, ihp, ihq, Polynomial.derivative_add,
        Polynomial.aeval_add]
      have hsum : (p + q).sum
            (fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartDerivative F K a) * θ ^ i) =
          p.sum (fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartDerivative F K a) * θ ^ i) +
            q.sum (fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartDerivative F K a) * θ ^ i) :=
        Polynomial.sum_add_index p q _ (fun i => by
          have h0 : infinityChartDerivative F K (0 : ↥(infinityPolynomials F K)) = 0 :=
            (isDerivation_infinityChartDerivative F K).map_zero
          simp [h0]) fun b b₁ b₂ => by
          rw [(isDerivation_infinityChartDerivative F K).map_add, map_add, add_mul]
      rw [hsum]
      rw [add_smul (Polynomial.aeval θ p.derivative) (Polynomial.aeval θ q.derivative)
        (KaehlerDifferential.D F (InfinityIntegers F K) θ)]
      rw [add_smul
        (p.sum fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a) * θ ^ i)
        (q.sum fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a) * θ ^ i)
        (KaehlerDifferential.D F (InfinityIntegers F K)
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)))]
      abel
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        kaehler_D_algebraMap_infinity]
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Polynomial.sum_monomial_index a _ (by
          have h0 : infinityChartDerivative F K (0 : ↥(infinityPolynomials F K)) = 0 :=
            (isDerivation_infinityChartDerivative F K).map_zero
          simp [h0])]
      rw [← Nat.cast_smul_eq_nsmul (InfinityIntegers F K) n
        (θ ^ (n - 1) • KaehlerDifferential.D F (InfinityIntegers F K) θ)]
      congr 1
      · rw [smul_smul (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) a)
          (n : InfinityIntegers F K)
          (θ ^ (n - 1) • KaehlerDifferential.D F (InfinityIntegers F K) θ)]
        rw [smul_smul (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) a *
            (n : InfinityIntegers F K))
          (θ ^ (n - 1)) (KaehlerDifferential.D F (InfinityIntegers F K) θ)]
        rw [map_mul, map_natCast]
      · rw [smul_smul (θ ^ n) (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a))
          (KaehlerDifferential.D F (InfinityIntegers F K)
            (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)))]
        rw [mul_comm (θ ^ n) (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a))]

/-- **`f'(θ) · dθ ∈ O_{K,∞} · dY`**：由 `f(θ) = 0` 与链式法则得到。 -/
theorem kaehler_minpoly_deriv_smul_Dθ_mem_infinity (θ : InfinityIntegers F K) :
    Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative •
      KaehlerDifferential.D F (InfinityIntegers F K) θ ∈
      infinityKaehlerSpan F K := by
  classical
  have hz : Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ) = 0 :=
    minpoly.aeval ↥(infinityPolynomials F K) θ
  have hzero : KaehlerDifferential.D F (InfinityIntegers F K)
      (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ)) = 0 := by
    rw [hz]; exact map_zero _
  have hchain := kaehler_aeval_chain_infinity F K θ
    (minpoly ↥(infinityPolynomials F K) θ)
  rw [hchain] at hzero
  have hsplit : Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative •
        KaehlerDifferential.D F (InfinityIntegers F K) θ =
      -((((minpoly ↥(infinityPolynomials F K) θ).sum fun i a =>
            algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartDerivative F K a) * θ ^ i) •
        KaehlerDifferential.D F (InfinityIntegers F K)
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)))) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hzero
  rw [hsplit]
  refine (infinityKaehlerSpan F K).neg_mem ?_
  exact (infinityKaehlerSpan F K).smul_mem _
    (Submodule.subset_span (by simp))

/-- **单原素情形（倒数图）：不同理想零化 `Ω[O_{K,∞}⁄F]` 模去 `O_{K,∞} · dY`**。 -/
theorem infinity_kaehler_annihilates_of_monogenic
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    ∀ (δ : InfinityIntegers F K),
      δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) →
      ∀ b : InfinityIntegers F K,
        δ • KaehlerDifferential.D F (InfinityIntegers F K) b ∈
          Submodule.span (InfinityIntegers F K)
            { KaehlerDifferential.D F (InfinityIntegers F K)
                (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
                  (infinityChartX F K)) } := by
  classical
  intro δ hδ b
  -- 由 `hmon` 把 `b` 写成 `aeval θ p`
  have hb : ∃ p : (↥(infinityPolynomials F K))[X], Polynomial.aeval θ p = b := by
    have hz : b ∈ (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) := by
      rw [hmon]; simp
    rw [Algebra.adjoin_singleton_eq_range_aeval ↥(infinityPolynomials F K) θ] at hz
    obtain ⟨p, hp⟩ := hz
    exact ⟨p, hp⟩
  obtain ⟨p, rfl⟩ := hb
  set r : InfinityIntegers F K :=
    Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative with hr
  have hdiff : differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) =
      Ideal.span {r} := by
    rw [hr]
    exact infinityDifferentIdeal_eq_span_minpoly_deriv F K θ hmon hmono
  have hkey : r • KaehlerDifferential.D F (InfinityIntegers F K) θ ∈
      infinityKaehlerSpan F K := by
    rw [hr]
    exact kaehler_minpoly_deriv_smul_Dθ_mem_infinity F K θ
  -- `r • D (aeval θ p) ∈ O_{K,∞} · dY`
  have hbD : r • KaehlerDifferential.D F (InfinityIntegers F K) (Polynomial.aeval θ p) ∈
      infinityKaehlerSpan F K := by
    rw [kaehler_aeval_chain_infinity F K θ p]
    rw [smul_add r
      (Polynomial.aeval θ p.derivative •
        KaehlerDifferential.D F (InfinityIntegers F K) θ)
      ((p.sum fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a) * θ ^ i) •
        KaehlerDifferential.D F (InfinityIntegers F K)
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)))]
    refine (infinityKaehlerSpan F K).add_mem ?_ ?_
    · rw [smul_smul r (Polynomial.aeval θ p.derivative)
        (KaehlerDifferential.D F (InfinityIntegers F K) θ)]
      rw [mul_comm r (Polynomial.aeval θ p.derivative)]
      rw [← smul_smul (Polynomial.aeval θ p.derivative) r
        (KaehlerDifferential.D F (InfinityIntegers F K) θ)]
      exact (infinityKaehlerSpan F K).smul_mem _ hkey
    · rw [smul_smul r
        (p.sum fun i a => algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a) * θ ^ i)
        (KaehlerDifferential.D F (InfinityIntegers F K)
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K)))]
      exact (infinityKaehlerSpan F K).smul_mem _
        (Submodule.subset_span (by simp))
  -- `δ ∈ (r)`，写作 `δ = γ * r`
  have hδ' : δ ∈ Ideal.span {r} := by
    rw [← hdiff]
    exact hδ
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hδ'
  rw [← hγ]
  rw [mul_smul γ r (KaehlerDifferential.D F (InfinityIntegers F K) (Polynomial.aeval θ p))]
  exact (infinityKaehlerSpan F K).smul_mem γ hbD

/-- **经典形式（两图 Kähler 零化版本）**：两张图的 Noether 不同定理条件
（`𝔇` 零化 `Ω` 模去 `dX`、`𝔇_∞` 零化 `Ω` 模去 `dY`）+ 典范次数
⇒ `2 − 2g ≤ minDeg(a,b,c) + #S`。 -/
theorem mason_classical_of_kaehler_annihilates_both
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hann_fin : ∀ (δ : ringOfIntegers F K),
      δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      ∀ b : ringOfIntegers F K,
        δ • KaehlerDifferential.D F (ringOfIntegers F K) b ∈
          Submodule.span (ringOfIntegers F K)
            { KaehlerDifferential.D F (ringOfIntegers F K)
                (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) })
    (hann_inf : ∀ (δ : InfinityIntegers F K),
      δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) →
      ∀ b : InfinityIntegers F K,
        δ • KaehlerDifferential.D F (InfinityIntegers F K) b ∈
          Submodule.span (InfinityIntegers F K)
            { KaehlerDifferential.D F (InfinityIntegers F K)
                (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
                  (infinityChartX F K)) })
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (g : ℤ)
    (hdeg : fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_classical_of_trace_integral_both F K D hD hDmap
    (trace_integral_of_kaehler_annihilates F K D hD hDmap hann_fin)
    (infinity_trace_integral_of_kaehler_annihilates F K D hD hDmap hann_inf)
    ha hb hc hab hW hW0 g hdeg

end

end FormalDerivative
