import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication

import FormalDerivativeSchanuel.Positive.OmegaSquare

/-!
# 半整数 Hahn 扩域 `C∞` 片段（25 号 · 卡点 (i)，q = 2）

`k∞ = F₂((u))` 非完全：`u` 无平方根，故 Frobenius 扭转 `Ω^{(-1)}` 不在 `k∞` 内。
把值群从 `ℤ` 扩到 `ℚ`，得

`H = HahnSeries ℚ F₂ = F₂((u^{1/2}))`（半整数指数 Laurent 级数）。

`F₂` 完全，故“系数取平方根”是恒等；值群折半 `γ ↦ γ/2` 诱导环同态
`frobInv : H →+* H`，即 `q = 2` 下的系数逆 Frobenius。本块交付：

* `embedHalf : k∞ →+* H`（值群 `ℤ ↪ ℚ`）；
* `uHalf = u^{1/2}`、`frobInv`；
* 基本系数公式：`frobInv x` 的第 `γ` 个系数是 `x` 的第 `2γ` 个系数。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries

/-- 半整数 Hahn 扩域片段 `H = F₂((u^{1/2}))`。 -/
abbrev KHalf : Type := HahnSeries ℚ (ZMod 2)

/-- 值群折半 `γ ↦ γ/2`（加性）。 -/
def halfHom : ℚ →+ ℚ where
  toFun x := x / 2
  map_zero' := by norm_num
  map_add' x y := by ring

/-- 值群加倍 `γ ↦ 2γ`（加性）。 -/
def doubleHom : ℚ →+ ℚ where
  toFun x := 2 * x
  map_zero' := by norm_num
  map_add' x y := by ring

/-- `ℤ → ℚ` 的加性同态。 -/
def intToRatHom : ℤ →+ ℚ where
  toFun n := (n : ℚ)
  map_zero' := by norm_num
  map_add' x y := by push_cast; ring

theorem halfHom_injective : Function.Injective halfHom := by
  intro x y h
  simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  linarith

theorem halfHom_le_iff (g g' : ℚ) : halfHom g ≤ halfHom g' ↔ g ≤ g' := by
  simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor <;> intro h <;> linarith

theorem doubleHom_injective : Function.Injective doubleHom := by
  intro x y h
  simp only [doubleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  linarith

theorem doubleHom_le_iff (g g' : ℚ) : doubleHom g ≤ doubleHom g' ↔ g ≤ g' := by
  simp only [doubleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor <;> intro h <;> linarith

theorem intToRatHom_injective : Function.Injective intToRatHom := by
  intro x y h
  simp only [intToRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  exact_mod_cast h

theorem intToRatHom_le_iff (g g' : ℤ) : intToRatHom g ≤ intToRatHom g' ↔ g ≤ g' := by
  simp only [intToRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast Iff.rfl

/-- 系数层嵌入 `k∞ = F₂((u)) → H = F₂((u^{1/2}))`。 -/
noncomputable def embedHalf : KInf →+* KHalf :=
  HahnSeries.embDomainRingHom intToRatHom intToRatHom_injective intToRatHom_le_iff

/-- `u^{1/2}`。 -/
noncomputable def uHalf : KHalf := HahnSeries.single (1 / 2 : ℚ) 1

/-- 系数逆 Frobenius：值群折半、系数不动。 -/
noncomputable def frobInv : KHalf →+* KHalf :=
  HahnSeries.embDomainRingHom halfHom halfHom_injective halfHom_le_iff

/-- `embedHalf u = u`（值群从 `ℤ` 到 `ℚ`）。 -/
theorem embedHalf_uInf : embedHalf uInf = HahnSeries.single (1 : ℚ) 1 := by
  rw [uInf]
  simp [embedHalf, HahnSeries.embDomainRingHom, HahnSeries.embDomain_single, intToRatHom]

/-- `uHalf² = u`（在 `H` 中）。 -/
theorem uHalf_sq : uHalf ^ 2 = embedHalf uInf := by
  rw [embedHalf_uInf, uHalf, pow_two, HahnSeries.single_mul_single]
  norm_num

/-- `frobInv uHalf = u^{1/4}`。 -/
theorem frobInv_uHalf : frobInv uHalf = HahnSeries.single (1 / 4 : ℚ) 1 := by
  rw [uHalf]
  simp [frobInv, halfHom, HahnSeries.embDomainRingHom, HahnSeries.embDomain_single]
  congr 1
  norm_num

/-- **逆 Frobenius 作用在 `u` 上**：`frobInv u = u^{1/2}`。 -/
theorem frobInv_uInf : frobInv (embedHalf uInf) = uHalf := by
  rw [embedHalf_uInf, uHalf]
  simp [frobInv, halfHom, HahnSeries.embDomainRingHom, HahnSeries.embDomain_single]

/-- **逆 Frobenius 的系数公式**：`(frobInv x).coeff γ = x.coeff (2γ)`（值群可除）。 -/
theorem frobInv_coeff (x : KHalf) (γ : ℚ) :
    (frobInv x).coeff γ = x.coeff (2 * γ) := by
  have h : halfHom (2 * γ) = γ := by
    simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  conv_lhs => rw [← h]
  exact HahnSeries.embDomain_coeff

/-- **`embedHalf` 的系数公式**：`(embedHalf x).coeff γ = x.coeff γ`（`γ ∈ ℤ`）。 -/
theorem embedHalf_coeff (x : KInf) (n : ℤ) :
    (embedHalf x).coeff (intToRatHom n) = x.coeff n :=
  HahnSeries.embDomain_coeff

end Omega
end Positive
end FormalDerivativeSchanuel
