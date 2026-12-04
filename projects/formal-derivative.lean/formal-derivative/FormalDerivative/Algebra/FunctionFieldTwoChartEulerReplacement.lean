import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# 两图模型中子空间替换的 Euler 特征公式

固定 `B = B0`、`A = B01`。对 `D ≤ A`，令 `H0(D) = B ⊓ D`，并令
`H1(D) = A / (B + D)`（准确地说是除以 `B + D` 在 `A` 中的 comap）。
本文件证明：若 `E ≤ D`，则

`χ(D) - χ(E) = finrank F (D / E)`,

其中 `χ(D) = finrank H0(D) - finrank H1(D)`。证明只要求相关的 `H0`、`H1`
以及 `D/E` 有限维；`B` 和 `A` 本身不需要有限维。

论证分成三步：

1. `D/E → (B+D)/(B+E)` 的自然满射的核为 `((B∩D)+E)/E`，其维数为
   `h0(D) - h0(E)`；
2. 第三同构定理给出 `h1(E) = h1(D) + q`，其中
   `q = finrank ((B+D)/(B+E))`；
3. 合并秩零化公式并转为整数。
-/

namespace FormalDerivative

open Module Submodule
open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

namespace TwoChartEulerReplacement

/-- 固定的有限图整数环 `B = B0`。 -/
abbrev B : Submodule F K := (twoChartB0 F K).toSubmodule

/-- 固定的公共 Laurent 正则环 `A = B01`。 -/
abbrev A : Submodule F K := (twoChartB01 F K).toSubmodule

/-- `H0(D) = B ⊓ D`，这里作为 `K` 的子模。 -/
abbrev h0 (D : Submodule F K) : Submodule F K := B F K ⊓ D

/-- `H1(D)` 的分母：`B+D` 在 `A` 中的 comap。 -/
abbrev h1Den (D : Submodule F K) : Submodule F (A F K) :=
  (B F K ⊔ D).submoduleOf (A F K)

/-- `H1(D) = A/(B+D)`。 -/
abbrev H1 (D : Submodule F K) : Type _ := A F K ⧸ h1Den F K D

/-- 子空间 `D ≤ A` 的 Euler 特征。 -/
noncomputable def chi (D : Submodule F K) : ℤ :=
  (finrank F (h0 F K D) : ℤ) - (finrank F (H1 F K D) : ℤ)

/-- `B ≤ A`，这是把所有 `B+D` 限制到 `A` 内所需的唯一包含关系。 -/
theorem B_le_A : B F K ≤ A F K :=
  twoChartB0_le_B01 F K

/-- 当 `D ≤ A` 时，`B+D ≤ A`。 -/
theorem B_sup_D_le_A {D : Submodule F K} (hDA : D ≤ A F K) :
    B F K ⊔ D ≤ A F K :=
  sup_le (B_le_A F K) hDA

/-- `E ≤ D ≤ A` 时，`B+E ≤ B+D`。 -/
theorem B_sup_mono {D E : Submodule F K} (hED : E ≤ D) :
    B F K ⊔ E ≤ B F K ⊔ D :=
  sup_le_sup_left hED (B F K)

/-- `E ≤ D` 时 `H0(E) ≤ H0(D)`。 -/
theorem h0_mono {D E : Submodule F K} (hED : E ≤ D) :
    h0 F K E ≤ h0 F K D :=
  inf_le_inf_left (B F K) hED

/-- `E ≤ D` 时 `h1Den(E) ≤ h1Den(D)`。 -/
theorem h1Den_mono {D E : Submodule F K} (hED : E ≤ D) :
    h1Den F K E ≤ h1Den F K D :=
  comap_mono (B_sup_mono F K hED)

/-- 第三同构定理中出现的子模 `(B+D)/(B+E)`，实现为 `H1(E)` 的子模。 -/
abbrev h1Image (D E : Submodule F K) : Submodule F (H1 F K E) :=
  (h1Den F K D).map (h1Den F K E).mkQ

/-- 自然映射 `D → H1(E)` 的像限制到 `h1Image(D,E)`。 -/
def replacementMap {D : Submodule F K} (E : Submodule F K) (hDA : D ≤ A F K) :
    D →ₗ[F] h1Image F K D E :=
  ((h1Den F K E).mkQ.comp (Submodule.inclusion hDA)).codRestrict _ (by
    intro d
    apply Submodule.mem_map.mpr
    refine ⟨Submodule.inclusion hDA d, ?_, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.mem_sup_right d.2))

/-- `D → (B+D)/(B+E)` 是满射：`B` 分量在模 `B+E` 后消失。 -/
theorem replacementMap_surjective {D : Submodule F K} (E : Submodule F K)
    (hDA : D ≤ A F K) :
    Function.Surjective (replacementMap (F := F) (K := K) (D := D) E hDA) := by
  classical
  intro q
  obtain ⟨y, hyD, hyq⟩ := Submodule.mem_map.mp q.2
  have hyBD : (y : K) ∈ B F K ⊔ D := Submodule.mem_comap.mp hyD
  rcases Submodule.mem_sup.mp hyBD with ⟨b, hbB, d, hdD, hyd⟩
  let bA : A F K := ⟨b, B_le_A F K hbB⟩
  let dA : A F K := ⟨d, hDA hdD⟩
  have hyA : y = bA + dA := Subtype.ext hyd.symm
  refine ⟨⟨d, hdD⟩, Subtype.ext ?_⟩
  change (h1Den F K E).mkQ dA = q.1
  rw [← hyq, hyA, map_add]
  have hb0 : (h1Den F K E).mkQ bA = 0 := by
    apply (Submodule.Quotient.mk_eq_zero (h1Den F K E)).mpr
    exact Submodule.mem_comap.mpr (Submodule.mem_sup_left hbB)
  rw [hb0, zero_add]

/-- `E` 作为 `D` 的子模。 -/
abbrev eSub (D E : Submodule F K) : Submodule F D := E.submoduleOf D

/-- `H0(D)=B⊓D` 作为 `D` 的子模。 -/
abbrev h0InD (D : Submodule F K) : Submodule F D := (h0 F K D).submoduleOf D

/-- `H0(E)` 作为 `D` 的子模（要求 `E≤D`）。 -/
abbrev h0EInD (D E : Submodule F K) : Submodule F D := (h0 F K E).submoduleOf D

theorem h0_le_D (D : Submodule F K) : h0 F K D ≤ D := inf_le_right

theorem h0E_le_D {D E : Submodule F K} (hED : E ≤ D) : h0 F K E ≤ D :=
  (h0_le_D F K E).trans hED

theorem h0EInD_le_h0InD {D E : Submodule F K} (hED : E ≤ D) :
    h0EInD F K D E ≤ h0InD F K D :=
  comap_mono (h0_mono F K hED)

/-- `H0(E)` 与它在 `D` 中的 comap 有相同维数。 -/
theorem finrank_h0EInD {D E : Submodule F K} (hED : E ≤ D) :
    finrank F (h0EInD F K D E) = finrank F (h0 F K E) :=
  (Submodule.submoduleOfEquivOfLe (h0E_le_D F K hED)).finrank_eq

/-- `H0(D)` 与它在 `D` 中的 comap 有相同维数。 -/
theorem finrank_h0InD (D : Submodule F K) :
    finrank F (h0InD F K D) = finrank F (h0 F K D) :=
  (Submodule.submoduleOfEquivOfLe (h0_le_D F K D)).finrank_eq

/-- 把 `H0(D)` 的有限维性转移到它在 `D` 中的 comap。 -/
instance h0InD_moduleFinite (D : Submodule F K) [Module.Finite F (h0 F K D)] :
    Module.Finite F (h0InD F K D) :=
  Module.Finite.equiv (Submodule.submoduleOfEquivOfLe (h0_le_D F K D)).symm

/-- 替换映射在 `d : D` 上为零，当且仅当 `d ∈ B+E`。 -/
theorem replacementMap_apply_eq_zero {D : Submodule F K} (E : Submodule F K)
    (hDA : D ≤ A F K) (d : D) :
    replacementMap F K E hDA d = 0 ↔ (d : K) ∈ B F K ⊔ E := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change (h1Den F K E).mkQ (Submodule.inclusion hDA d) = 0 at hv
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero (h1Den F K E)] at hv
    exact Submodule.mem_comap.mp hv
  · intro h
    apply Subtype.ext
    change (h1Den F K E).mkQ (Submodule.inclusion hDA d) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero (h1Den F K E)]
    exact Submodule.mem_comap.mpr h

/-- 在模掉 `E` 后，替换映射从 `D/E` 射到 `(B+D)/(B+E)`。 -/
def quotientReplacementMap {D : Submodule F K} (E : Submodule F K)
    (hDA : D ≤ A F K) :
    (D ⧸ eSub F K D E) →ₗ[F] h1Image F K D E :=
  (eSub F K D E).liftQ (replacementMap F K E hDA) (by
    intro x hx
    exact LinearMap.mem_ker.mpr
      ((replacementMap_apply_eq_zero F K E hDA x).mpr (Submodule.mem_sup_right hx)))

theorem quotientReplacementMap_surjective {D : Submodule F K} (E : Submodule F K)
    (hDA : D ≤ A F K) :
    Function.Surjective (quotientReplacementMap F K E hDA) := by
  intro q
  obtain ⟨d, hd⟩ := replacementMap_surjective F K E hDA q
  exact ⟨(eSub F K D E).mkQ d, hd⟩

/-- 模掉 `E` 后的替换映射的核，是 `H0(D)` 在 `D/E` 中的像。 -/
theorem ker_quotientReplacementMap {D E : Submodule F K}
    (hED : E ≤ D) (hDA : D ≤ A F K) :
    LinearMap.ker (quotientReplacementMap F K E hDA) =
      (h0InD F K D).map (eSub F K D E).mkQ := by
  have hmod : (B F K ⊔ E) ⊓ D = h0 F K D ⊔ E := by
    rw [h0, sup_comm (B F K) E, sup_inf_assoc_of_le (B F K) hED, sup_comm E]
  have hker : LinearMap.ker (replacementMap F K E hDA) =
      h0InD F K D ⊔ eSub F K D E := by
    ext d
    rw [LinearMap.mem_ker, replacementMap_apply_eq_zero F K E hDA]
    have hsup : h0InD F K D ⊔ eSub F K D E = (h0 F K D ⊔ E).submoduleOf D :=
      (Submodule.submoduleOf_sup_of_le (h0_le_D F K D) hED).symm
    rw [hsup]
    change (d : K) ∈ B F K ⊔ E ↔ (d : K) ∈ h0 F K D ⊔ E
    rw [← hmod]
    exact ⟨fun h => Submodule.mem_inf.mpr ⟨h, d.2⟩, fun h => (Submodule.mem_inf.mp h).1⟩
  rw [quotientReplacementMap, Submodule.ker_liftQ, hker, Submodule.map_sup,
    Submodule.mkQ_map_self, sup_bot_eq]

/-- `H0(D) → D/E` 的自然映射。 -/
def h0ToQuotientD (D E : Submodule F K) :
    h0InD F K D →ₗ[F] (D ⧸ eSub F K D E) :=
  (eSub F K D E).mkQ.comp (h0InD F K D).subtype

theorem range_h0ToQuotientD (D E : Submodule F K) :
    LinearMap.range (h0ToQuotientD F K D E) =
      (h0InD F K D).map (eSub F K D E).mkQ := by
  rw [h0ToQuotientD, LinearMap.range_comp, Submodule.range_subtype]

/-- `H0(D) → D/E` 的核是 `H0(E)`。 -/
theorem ker_h0ToQuotientD (D E : Submodule F K) :
    LinearMap.ker (h0ToQuotientD F K D E) =
      (h0EInD F K D E).submoduleOf (h0InD F K D) := by
  ext x
  simp only [LinearMap.mem_ker, h0ToQuotientD, LinearMap.comp_apply,
    Submodule.subtype_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    h0EInD]
  constructor
  · intro hxE
    exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp x.2).1, hxE⟩
  · intro hxE
    exact (Submodule.mem_inf.mp hxE).2

/-- 上述核与 `H0(E)` 有相同维数。 -/
theorem finrank_ker_h0ToQuotientD {D E : Submodule F K} (hED : E ≤ D) :
    finrank F (LinearMap.ker (h0ToQuotientD F K D E)) = finrank F (h0 F K E) := by
  rw [ker_h0ToQuotientD F K D E]
  exact (Submodule.submoduleOfEquivOfLe (h0EInD_le_h0InD F K hED)).finrank_eq.trans
    (finrank_h0EInD F K hED)

/-- `H0(D)` 在 `D/E` 中的像的维数 `m` 满足 `m+h0(E)=h0(D)`。 -/
theorem finrank_h0Image_add_h0E {D E : Submodule F K} (hED : E ≤ D)
    [Module.Finite F (h0 F K D)] :
    finrank F ((h0InD F K D).map (eSub F K D E).mkQ) +
        finrank F (h0 F K E) = finrank F (h0 F K D) := by
  let e : h0InD F K D ≃ₗ[F] h0 F K D :=
    Submodule.submoduleOfEquivOfLe (h0_le_D F K D)
  haveI : Module.Finite F (h0InD F K D) := Module.Finite.equiv e.symm
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := F) (V := h0InD F K D)
    (V₂ := D ⧸ eSub F K D E) (h0ToQuotientD F K D E)
  rw [range_h0ToQuotientD F K D E, finrank_ker_h0ToQuotientD F K hED,
    finrank_h0InD F K D] at hrank
  exact hrank

/-- 自然满射 `D/E → (B+D)/(B+E)` 的秩零化公式：`q+m=dim(D/E)`。 -/
theorem finrank_h1Image_add_h0Image {D E : Submodule F K}
    (hED : E ≤ D) (hDA : D ≤ A F K)
    [Module.Finite F (D ⧸ eSub F K D E)] :
    finrank F (h1Image F K D E) +
        finrank F ((h0InD F K D).map (eSub F K D E).mkQ) =
      finrank F (D ⧸ eSub F K D E) := by
  let f := quotientReplacementMap F K E hDA
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (quotientReplacementMap_surjective F K E hDA)
  rw [hrange, finrank_top, ker_quotientReplacementMap F K hED hDA] at hrank
  exact hrank

/-- 第三同构定理给出 `(A/N_E)/((B+D)/N_E) ≃ A/N_D`。 -/
noncomputable def h1QuotientEquiv (D E : Submodule F K) (hED : E ≤ D) :
    (H1 F K E ⧸ h1Image F K D E) ≃ₗ[F] H1 F K D :=
  Submodule.quotientQuotientEquivQuotient (h1Den F K E) (h1Den F K D)
    (h1Den_mono F K hED)

/-- `h1(D)` 的商维数等式：`finrank H1(D)+q=finrank H1(E)`。 -/
theorem finrank_h1D_add_h1Image {D E : Submodule F K} (hED : E ≤ D)
    [Module.Finite F (H1 F K E)] :
    finrank F (H1 F K D) + finrank F (h1Image F K D E) = finrank F (H1 F K E) := by
  rw [← (h1QuotientEquiv F K D E hED).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (h1Image F K D E)

end TwoChartEulerReplacement

end

end FormalDerivative
